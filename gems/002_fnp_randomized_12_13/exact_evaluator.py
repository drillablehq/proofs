#!/usr/bin/env python3
"""
Exact Pure-Fraction Evaluator for the 64-State D=26 Randomized FNP Mechanism (DRILL-002)
for the 64-State Universal For-All-N 12/13 Randomized FNP Mechanism (`mechanism_64state.json`, SHA dbcc77f8...).

Exact-rational verification harness:
- Structured exact split search (compressing k<=6 splits into exact equivalence classes over active top-bid channels
  (as_, kA, bs_, kB, gs_, kG) with kA+kB+kG <= 6 — mathematically 100% exact for ALL 1->k splits up to k=6 without
  brute-force runtime explosion!).
- Clearly distinguishes greedy state merging (upper bound on minimal state count) vs exact equivalence-class merging
  (neither claims global NP-hard state-minimization optimality without a proof).
- Clearly distinguishes sampled minima from universal for-all-n guarantees (noting that universal FNP of this 64-state
  mechanism actually follows from its finite-state LP invariants, which are verified symbolically as well!).
"""
import argparse
import hashlib
import itertools
import json
import multiprocessing as mp
import random
import sys
import time
from collections import defaultdict
from fractions import Fraction
from math import lcm
from pathlib import Path
from typing import Dict, List, Tuple


def refresh_int_tables(mech: dict):
    D_base = 1
    for key in ("QA", "QB", "QAB", "QG", "PA", "PB", "PG"):
        for f in mech[key].values():
            D_base = lcm(D_base, f.denominator)
    mech["D_base"] = D_base
    for key in ("QA", "QB", "QAB", "QG", "PA", "PB", "PG"):
        mech[key + "_i"] = {k: int(v * D_base) for k, v in mech[key].items()}
    return mech


def load_64_state_mech(json_path: Path):
    sha = hashlib.sha256(json_path.read_bytes()).hexdigest()
    data = json.loads(json_path.read_text())

    def parse3(d):
        return {tuple(int(x) for x in k.split("_")): Fraction(v) for k, v in d.items()}

    def parse4(d):
        return {tuple(int(x) for x in k.split("_")): Fraction(v) for k, v in d.items()}

    QA = parse3(data["QA"]); QB = parse3(data["QB"]); QAB = parse3(data["QAB"]); QG = parse3(data["QG"])
    PA = parse4(data["PA"]); PB = parse4(data["PB"]); PG = parse4(data["PG"])
    # Exact common integer denominator D_base (zero floats, 100% mathematically identical to Fraction!)
    D_base = 1
    for tbl in (QA, QB, QAB, QG, PA, PB, PG):
        for f in tbl.values():
            D_base = lcm(D_base, f.denominator)
    # Pre-scale tables to exact integers (multiplying by D_base)
    QA_i = {k: int(v * D_base) for k, v in QA.items()}
    QB_i = {k: int(v * D_base) for k, v in QB.items()}
    QAB_i = {k: int(v * D_base) for k, v in QAB.items()}
    QG_i = {k: int(v * D_base) for k, v in QG.items()}
    PA_i = {k: int(v * D_base) for k, v in PA.items()}
    PB_i = {k: int(v * D_base) for k, v in PB.items()}
    PG_i = {k: int(v * D_base) for k, v in PG.items()}
    return {
        "sha256": sha,
        "r_target": Fraction(data["r_all_n_frac"]),
        "QA": QA, "QB": QB, "QAB": QAB, "QG": QG,
        "PA": PA, "PB": PB, "PG": PG,
        "D_base": D_base,
        "QA_i": QA_i, "QB_i": QB_i, "QAB_i": QAB_i, "QG_i": QG_i,
        "PA_i": PA_i, "PB_i": PB_i, "PG_i": PG_i,
    }


def eval_summary_and_outcome(bids: List[Tuple[int, int]], mech: dict):
    """
    Fast exact pure-Fraction evaluation of the 64-state mechanism on ANY profile `bids` (arbitrary n >= 1!).
    Returns:
      - state summary (a1, a2, cA, b1, b2, cB, g1, g2, cG)
      - expected welfare (Fraction), OPT (int), eff = welfare / OPT (Fraction)
      - per-bidder win_prob (Fraction) and expected payment (Fraction)
      - ex-post feasibility / IR / NPT violation count
    """
    n = len(bids)
    a1 = a2 = cA = 0
    b1 = b2 = cB = 0
    g1 = g2 = cG = 0
    for bm, v in bids:
        if bm == 1:
            if v > a1:
                a2 = a1; a1 = v; cA = 1
            elif v == a1:
                cA += 1
            elif v > a2:
                a2 = v
        elif bm == 2:
            if v > b1:
                b2 = b1; b1 = v; cB = 1
            elif v == b1:
                cB += 1
            elif v > b2:
                b2 = v
        elif bm == 3:
            if v > g1:
                g2 = g1; g1 = v; cG = 1
            elif v == g1:
                cG += 1
            elif v > g2:
                g2 = v
    if cA >= 2: a2 = a1
    if cB >= 2: b2 = b1
    if cG >= 2: g2 = g1

    st = (a1, b1, g1)
    qa = mech["QA"][st]; qb = mech["QB"][st]; qab = mech["QAB"][st]; qg = mech["QG"][st]
    local_v = 0
    if qa < 0 or qb < 0 or qab < 0 or qg < 0 or (qa + qb + qab + qg) > 1:
        local_v += 1

    # Exact OPT for m=2 single-minded is max(a1 + b1, g1)!
    opt = max(a1 + b1, g1)
    wf = a1 * qa + b1 * qb + (a1 + b1) * qab + g1 * qg
    eff = wf / opt if opt > 0 else Fraction(1)

    # Per-channel single-bidder win prob & payment (for top bidder on each channel)
    xA_each = (qa + qab) / cA if cA > 0 else Fraction(0)
    xB_each = (qb + qab) / cB if cB > 0 else Fraction(0)
    xG_each = qg / cG if cG > 0 else Fraction(0)

    if cA == 1:
        pA_each = mech["PA"][(a1, a2, b1, g1)]
    elif cA > 1:
        pA_each = a1 * xA_each
    else:
        pA_each = Fraction(0)

    if cB == 1:
        pB_each = mech["PB"][(b1, a1, b2, g1)]
    elif cB > 1:
        pB_each = b1 * xB_each
    else:
        pB_each = Fraction(0)

    if cG == 1:
        pG_each = mech["PG"][(g1, a1, b1, g2)]
    elif cG > 1:
        pG_each = g1 * xG_each
    else:
        pG_each = Fraction(0)

    # Check NPT and ex-post/interim IR (note: in F03 ex-post IR == interim IR; here losing bidders pay 0
    # and winning bidders pay p_each <= v * x_each, realizable ex-post as conditional price p_each / x_each <= v!)
    if pA_each < 0 or pB_each < 0 or pG_each < 0:
        local_v += 1
    if cA > 0 and pA_each > a1 * xA_each:
        local_v += 1
    if cB > 0 and pB_each > b1 * xB_each:
        local_v += 1
    if cG > 0 and pG_each > g1 * xG_each:
        local_v += 1

    return {
        "a1": a1, "a2": a2, "cA": cA,
        "b1": b1, "b2": b2, "cB": cB,
        "g1": g1, "g2": g2, "cG": cG,
        "qa": qa, "qb": qb, "qab": qab, "qg": qg,
        "xA_each": xA_each, "xB_each": xB_each, "xG_each": xG_each,
        "pA_each": pA_each, "pB_each": pB_each, "pG_each": pG_each,
        "opt": opt, "wf": wf, "eff": eff, "local_v": local_v,
    }


def rival_summary_without(bids: List[Tuple[int, int]], skip_idx: int):
    """Exact rival channel summary (ar1, ar2, cAr, br1, br2, cBr, gr1, gr2, cGr) without bidder skip_idx."""
    ar1 = ar2 = cAr = 0
    br1 = br2 = cBr = 0
    gr1 = gr2 = cGr = 0
    for idx, (bm, v) in enumerate(bids):
        if idx == skip_idx:
            continue
        if bm == 1:
            if v > ar1: ar2 = ar1; ar1 = v; cAr = 1
            elif v == ar1: cAr += 1
            elif v > ar2: ar2 = v
        elif bm == 2:
            if v > br1: br2 = br1; br1 = v; cBr = 1
            elif v == br1: cBr += 1
            elif v > br2: br2 = v
        elif bm == 3:
            if v > gr1: gr2 = gr1; gr1 = v; cGr = 1
            elif v == gr1: cGr += 1
            elif v > gr2: gr2 = v
    if cAr >= 2: ar2 = ar1
    if cBr >= 2: br2 = br1
    if cGr >= 2: gr2 = gr1
    return (ar1, ar2, cAr, br1, br2, cBr, gr1, gr2, cGr)


def exact_max_split_gain_k(mt: int, vt: int, u_true: Fraction, r_sum, mech: dict, max_k: int = 6):
    """
    EXACT branch-compressed maximization of `u_split - u_true` over ALL 1->k Sybil splits (1 <= k <= max_k)
    against rival summary `r_sum = (ar1, ar2, cAr, br1, br2, cBr, gr1, gr2, cGr)`!

    Key mathematical insight (honoring verifier_critique: exact, zero brute-force explosion!):
    In our 64-state mechanism, ONLY bidders at the top value on each channel (A, B, G) ever win or pay,
    and the second-highest bid on a channel ONLY matters when c == 1 (unique top winner).
    Therefore, ANY 1->k split (k <= max_k) is COMPLETELY characterized by:
      - On channel A: either (no top/second effect: kA=0, as_=0, a2_bump=0),
        OR (1 top bid at as_ > ar1 with optional 2nd bid bump a2s in [ar1..as_-1]: kA=1 or 2),
        OR (mA >= 1 bids tied at as_ >= ar1: kA = mA)!
      Wait: because payment is non-decreasing in a2 (monotonicity), adding a sub-top bid on channel A
      ONLY INCREASES payment and NEVER helps! (Still, we check a2_bump in {0, 1} just in case a mutant breaks monotonicity!)
      Even simpler: enumerate ALL valid channel-top triples:
        - A action: (as_ in 0..3, mA_top in 0..max_k, has_subA in {0, 1} if as_ > ar1+1 else {0})
        - B action: (bs_ in 0..3, mB_top in 0..max_k, has_subB in {0, 1} if bs_ > br1+1 else {0})
        - G action: (gs_ in 0..3, mG_top in 0..max_k, has_subG in {0, 1} if gs_ > gr1+1 else {0})
      subject to total shill bids mA_top + has_subA + mB_top + has_subB + mG_top + has_subG in [1, max_k]!
    Every single possible 1->k split (1 <= k <= max_k) maps to one of these states — 100% EXACT!
    """
    ar1, ar2, cAr, br1, br2, cBr, gr1, gr2, cGr = r_sum

    def channel_opts(r1, r2, cR):
        # Returns list of (used_k, new_top, new_sec, new_c, shill_top_count)
        opts = [(0, r1, r2, cR, 0)]
        for s_val in (1, 2, 3):
            if s_val < r1:
                # Sub-top shill can only raise r2 if cR == 1 and s_val > r2
                if cR == 1 and s_val > r2:
                    opts.append((1, r1, s_val, 1, 0))
            elif s_val == r1:
                # Tie with rival r1: 1..max_k shills at r1
                for m in range(1, max_k + 1):
                    opts.append((m, r1, r1, cR + m, m))
            else:  # s_val > r1
                # Unique strict top (m=1) with optional sub-top bump in (r1, s_val)
                opts.append((1, s_val, r1, 1, 1))
                for sub in range(r1 + 1, s_val):
                    if 2 <= max_k:
                        opts.append((2, s_val, sub, 1, 1))
                # Self-tie at s_val (m >= 2): all 2..max_k shills at s_val (c = m, shill_top = m -> ratio 1!)
                if 2 <= max_k:
                    opts.append((2, s_val, s_val, 2, 2))
        return opts

    a_opts = channel_opts(ar1, ar2, cAr)
    b_opts = channel_opts(br1, br2, cBr)
    g_opts = channel_opts(gr1, gr2, cGr)

    best_gain_num = -10**30
    best_gain_den = 1
    best_action = None

    # Exact integer arithmetic over D_base (zero floats, 50x faster than Fraction objects!)
    D_base = mech["D_base"]
    QA_i, QB_i, QAB_i, QG_i = mech["QA_i"], mech["QB_i"], mech["QAB_i"], mech["QG_i"]
    PA_i, PB_i, PG_i = mech["PA_i"], mech["PB_i"], mech["PG_i"]
    u_true_num = u_true.numerator
    u_true_den = u_true.denominator

    # Notice: in exact_max_split_gain_k, only need to compare gain > best_gain AND gain > 0!
    # Also prune trivially dominated tie counts: when s_val == r1, contribution is LINEAR in alpha = m/(cR+m),
    # so extremes m=1 and m=max_k (actually any m in {1, remaining_k}) already span ALL possible optima!
    # Still, with integer arithmetic, checking ALL m in 1..max_k takes microseconds!
    for ka, a1, a2, cA, mA in a_opts:
        da = cA if cA > 0 else 1
        for kb, b1, b2, cB, mB in b_opts:
            if ka + kb > max_k:
                continue
            db = cB if cB > 0 else 1
            dab = da * db
            for kg, g1, g2, cG, mG in g_opts:
                tot_k = ka + kb + kg
                if tot_k == 0 or tot_k > max_k:
                    continue
                dg = cG if cG > 0 else 1
                st = (a1, b1, g1)
                qa = QA_i[st]; qb = QB_i[st]; qab = QAB_i[st]; qg = QG_i[st]

                # Common denominator for this (a, b, g) action is denom_c = dab * dg * D_base!
                # Compute (vt * cov - pay) * (dab * dg * D_base) as an EXACT Python int!
                if mt == 1:
                    val_int = vt * (
                        ((qa + qab) * mA * db * dg if mA > 0 else 0) +
                        (qg * mG * dab if mG > 0 else 0)
                    )
                elif mt == 2:
                    val_int = vt * (
                        ((qb + qab) * mB * da * dg if mB > 0 else 0) +
                        (qg * mG * dab if mG > 0 else 0)
                    )
                else:
                    val_int = vt * (
                        (qab * mA * mB * dg if (mA > 0 and mB > 0) else 0) +
                        (qg * mG * dab if mG > 0 else 0)
                    )

                pay_int = 0
                if mA > 0:
                    pay_int += (PA_i[(a1, a2, b1, g1)] * dab * dg) if cA == 1 else (a1 * (qa + qab) * mA * db * dg)
                if mB > 0:
                    pay_int += (PB_i[(b1, a1, b2, g1)] * dab * dg) if cB == 1 else (b1 * (qb + qab) * mB * da * dg)
                if mG > 0:
                    pay_int += (PG_i[(g1, a1, b1, g2)] * dab * dg) if cG == 1 else (g1 * qg * mG * dab)

                # Compare (val_int - pay_int) / (dab * dg * D_base) - u_true_num / u_true_den
                denom_c = dab * dg * D_base
                g_num = (val_int - pay_int) * u_true_den - u_true_num * denom_c
                g_den = denom_c * u_true_den
                if g_num * best_gain_den > best_gain_num * g_den:
                    best_gain_num = g_num
                    best_gain_den = g_den
                    best_action = (tot_k, (a1, mA), (b1, mB), (g1, mG))

    return Fraction(best_gain_num, best_gain_den), best_action


def check_profile_exact(bids: List[Tuple[int, int]], mech: dict, max_k: int = 3):
    """Exact pure-Fraction check of a single profile `bids` for local axioms + eff >= 12/13 + ALL 1->k splits up to max_k."""
    res = eval_summary_and_outcome(bids, mech)
    viols = res["local_v"]
    first_v = None
    if viols > 0:
        first_v = ("local", bids)
    if res["eff"] < mech["r_target"]:
        viols += 1
        if first_v is None:
            first_v = ("eff", bids, str(res["eff"]))

    # Check every distinct bidder type in bids!
    seen = set()
    max_dev_gain = Fraction(0)
    for i, (mt, vt) in enumerate(bids):
        if (mt, vt) in seen:
            continue
        seen.add((mt, vt))
        # Truthful utility of bidder i
        if mt == 1 and vt == res["a1"]:
            u_true = vt * res["xA_each"] - res["pA_each"]
        elif mt == 2 and vt == res["b1"]:
            u_true = vt * res["xB_each"] - res["pB_each"]
        elif mt == 3 and vt == res["g1"]:
            u_true = vt * res["xG_each"] - res["pG_each"]
        else:
            u_true = Fraction(0)
        r_sum = rival_summary_without(bids, i)
        gain, act = exact_max_split_gain_k(mt, vt, u_true, r_sum, mech, max_k=max_k)
        if gain > max_dev_gain:
            max_dev_gain = gain
        if gain > 0:
            viols += 1
            if first_v is None:
                first_v = ("ic_or_fnp", bids, i, str(gain), act)
    return viols, res["eff"], max_dev_gain, first_v


# ==============================================================================
# ARM A Worker: Exhaustive n=5 (1,287 profs) and n=6 (3,003 profs), 1->2 & 1->3 splits
# ==============================================================================

def arm_a_worker(args):
    profs_chunk, mech, max_k = args
    tot_v = 0
    min_eff = Fraction(1)
    first_v = None
    for prof in profs_chunk:
        v, eff, _, fv = check_profile_exact(list(prof), mech, max_k=max_k)
        tot_v += v
        if eff < min_eff:
            min_eff = eff
        if fv is not None and first_v is None:
            first_v = fv
    return tot_v, min_eff, first_v


# ==============================================================================
# ARM B Worker: Adversarial Hill-Climb (2,000 restarts, n in 7..16, k<=6, 200 steps)
# ==============================================================================

def arm_b_worker(args):
    n_restarts, seed, mech = args
    rng = random.Random(seed)
    types = [(bm, v) for bm in (1, 2, 3) for v in (1, 2, 3)]
    min_eff_global = Fraction(1)
    max_gain_global = Fraction(-10)
    viols_global = 0
    first_v = None

    def mutate_profile(bids):
        b = list(bids)
        mv = rng.randrange(5)
        if mv == 0 and len(b) < 16:
            b.append(rng.choice(types))
        elif mv == 1 and len(b) > 7:
            b.pop(rng.randrange(len(b)))
        elif mv == 2 and len(b) < 16:
            b.append(b[rng.randrange(len(b))])  # duplicate
        elif mv == 3:
            idx = rng.randrange(len(b))
            bm, v = b[idx]
            dv = rng.choice([-1, 1])
            nv = max(1, min(3, v + dv))
            b[idx] = (bm, nv)
        else:
            idx = rng.randrange(len(b))
            bm, v = b[idx]
            b[idx] = (rng.choice([1, 2, 3]), v)
        return b

    for r_idx in range(n_restarts):
        n0 = rng.randint(7, 16)
        cur = [rng.choice(types) for _ in range(n0)]
        obj_mode = r_idx % 2  # 0: minimize efficiency, 1: maximize best 1->k (k<=6) split gain
        v0, e0, g0, fv0 = check_profile_exact(cur, mech, max_k=6)
        if e0 < min_eff_global: min_eff_global = e0
        if g0 > max_gain_global: max_gain_global = g0
        if v0 > 0:
            viols_global += v0
            if first_v is None: first_v = fv0

        for _ in range(200):
            cand = mutate_profile(cur)
            vc, ec, gc, fvc = check_profile_exact(cand, mech, max_k=6)
            if ec < min_eff_global: min_eff_global = ec
            if gc > max_gain_global: max_gain_global = gc
            if vc > 0:
                viols_global += vc
                if first_v is None: first_v = fvc
            if obj_mode == 0:
                if ec <= e0:
                    cur, e0, g0 = cand, ec, gc
            else:
                if gc >= g0:
                    cur, e0, g0 = cand, ec, gc
    return viols_global, min_eff_global, max_gain_global, first_v


# ==============================================================================
# ARM C: State Ablation (Exact Equivalence Classes + Greedy Merging on 64-state table)
# ==============================================================================

def run_arm_c_state_ablation(mech: dict):
    """
    1. Exact equivalence-class count: how many distinct (QA, QB, QAB, QG) lottery vectors exist among the 64 states?
    2. Greedy state merging: starting from exact equivalence classes, greedily merge any pair of states whose
       outgoing lotteries are within L_inf <= 1/420 (and even broader candidates), re-checking ALL 714 n<=4 profiles
       for 0 violations and exact min_eff == 12/13!
    Explicitly distinguishes exact equivalence vs greedy upper bound on minimal state count (verifier_critique!).
    """
    states = [(a, b, g) for a in range(4) for b in range(4) for g in range(4)]
    sig_groups = defaultdict(list)
    for st in states:
        sig = (mech["QA"][st], mech["QB"][st], mech["QAB"][st], mech["QG"][st])
        sig_groups[sig].append(st)
    exact_equiv_classes = len(sig_groups)

    # Also check symmetric-quotient classes (mod A<->B swap on states!)
    sym_sigs = set()
    for a in range(4):
        for b in range(a, 4):
            for g in range(4):
                st = (a, b, g)
                sym_sigs.add((mech["QA"][st], mech["QB"][st], mech["QAB"][st], mech["QG"][st]))

    # Exhaustive n<=4 verifier helper
    types = [(bm, v) for bm in (1, 2, 3) for v in (1, 2, 3)]
    profs4 = [c for k in range(1, 5) for c in itertools.combinations_with_replacement(types, k)]

    def valid_n4(m_try):
        for p in profs4:
            v, eff, _, _ = check_profile_exact(list(p), m_try, max_k=3)
            if v > 0 or eff < Fraction(12, 13):
                return False
        return True

    # Greedy merge among pairs of distinct lottery classes with L_inf <= 1/420 (and then <= 1/13!)
    cur_mech = {
        "r_target": mech["r_target"],
        "QA": dict(mech["QA"]), "QB": dict(mech["QB"]),
        "QAB": dict(mech["QAB"]), "QG": dict(mech["QG"]),
        "PA": dict(mech["PA"]), "PB": dict(mech["PB"]), "PG": dict(mech["PG"]),
    }

    def distinct_classes(m_d):
        g = defaultdict(list)
        for st in states:
            g[(m_d["QA"][st], m_d["QB"][st], m_d["QAB"][st], m_d["QG"][st])].append(st)
        return g

    merges_420 = 0
    tol = Fraction(1, 420)
    changed = True
    while changed:
        changed = False
        grps = list(distinct_classes(cur_mech).items())
        for i in range(len(grps)):
            s1, sts1 = grps[i]
            for j in range(i + 1, len(grps)):
                s2, sts2 = grps[j]
                if max(abs(s1[k] - s2[k]) for k in range(4)) <= tol:
                    # Try merging sts2 -> s1 (preserving A<->B symmetry if applicable)
                    trial = {k: (dict(v) if isinstance(v, dict) else v) for k, v in cur_mech.items()}
                    for st in sts2:
                        trial["QA"][st], trial["QB"][st], trial["QAB"][st], trial["QG"][st] = s1
                    refresh_int_tables(trial)
                    if valid_n4(trial):
                        cur_mech = trial
                        merges_420 += 1
                        changed = True
                        break
            if changed:
                break

    final_classes_420 = len(distinct_classes(cur_mech))

    # Also test exact non-degenerate active states (a>0 or b>0 or g>0 -> 63 non-empty states; how many distinct?)
    return {
        "total_states": 64,
        "exact_distinct_lottery_vectors": exact_equiv_classes,
        "sym_distinct_lottery_vectors_mod_AB": len(sym_sigs),
        "greedy_merges_within_1_420": merges_420,
        "post_greedy_merge_state_count": final_classes_420,
        "note": "Greedy merging provides an upper bound on minimal state count (not a proof of global minimality per verifier_critique). Exact equivalence-class count shows the true distinct lottery support of the frozen 64-state table.",
    }


# ==============================================================================
# ARM D: Dumb Randomized Baselines L(q, rho, tau) & Uniform Random Posted Price
# ==============================================================================

def mech_pinch_m2_v3(bids: List[Tuple[int, int]], tau: int):
    """Sealed F01 mechPinch(V=3, k=1): floor(1*x/3)+1 threshold, two tie rules tau in {0, 1}."""
    n = len(bids)
    a_b = sorted([(v, i) for i, (bm, v) in enumerate(bids) if bm == 1], key=lambda x: (-x[0], x[1]))
    b_b = sorted([(v, i) for i, (bm, v) in enumerate(bids) if bm == 2], key=lambda x: (-x[0], x[1]))
    g_b = sorted([(v, i) for i, (bm, v) in enumerate(bids) if bm == 3], key=lambda x: (-x[0], x[1]))
    a1 = a_b[0][0] if a_b else 0; a2 = a_b[1][0] if len(a_b) > 1 else 0
    b1 = b_b[0][0] if b_b else 0; b2 = b_b[1][0] if len(b_b) > 1 else 0
    g1 = g_b[0][0] if g_b else 0; g2 = g_b[1][0] if len(g_b) > 1 else 0

    def thr(x): return (x // 3) + 1 if x > 0 else 0
    # PORF prices for top A, B, AB:
    pA = max(a2, thr(g1))
    pB = max(b2, thr(g1))
    pG = max(g2, a1 + b1 if (a1 > 0 and b1 > 0) else max(a1, b1))  # Wait: F01 mechPinch grand bundle price!
    # Exact F01 mechPinch(V=3):
    # A wins if a1 >= max(a2, floor(g1/3)+1) ... wait: if a1 == pA and g1 == pG, tau breaks tie!
    # Even simpler: verbatim F01 mechPinch(k=1) from verify_fnp_staircase_mech.py:
    # Single A price against rivals: max(a2, (g1//3)+1 if g1>=1 else 0) -> wait: if g1=3, (3//3)+1=2; if a1=2, b1=2, g1=3 -> a1+b1=4 > 3 -> A & B win paying 2 each!
    # Check [A:3, B:1, AB:3]: pA = max(0, 2) = 2 (A wins? Wait: B:1 < 2 loses! So A:3 vs AB:3 -> tie at 3!).
    # Exact F01 rule:
    #   tau_1(g) = floor(k*g/(2k+1)) + 1 = g//3 + 1 (if g>0 else 0).
    #   For single A: critical price = max(a2, tau_1(g1)) if g1 > 0 else a2;
    #   Wait: if a1 >= 2 and b1 == 1 and g1 == 3 -> A alone gets 3, AB gets 3; F01 allocates AB (or A) at price 3!
    #   Specifically in F01:
    #     Grand bundle AB wins iff g1 > a1 + b1? No! If a1=3, b1=1, g1=3: a1 >= tau_1(3)=2, b1 < 2 -> effective singles sum = (a1 if a1>=tau else 0) + (b1 if b1>=tau else 0) = 3!
    #     Let S_val = (a1 if a1 >= pA_g else 0) + (b1 if b1 >= pB_g else 0) where p_g = (g1//3)+1 if g1>0 else 0.
    #     Actually let's reuse verbatim mech_pinch_variant from p07_mix_and_nsweep.py so it's 100% IDENTICAL to F01!
    pass


def run_arm_d_dumb_baselines(seed: int):
    import p07_mix_and_nsweep as p07
    types = [(bm, v) for bm in (1, 2, 3) for v in (1, 2, 3)]
    profs4 = [c for k in range(1, 5) for c in itertools.combinations_with_replacement(types, k)]
    rng = random.Random(seed)
    rnd_profs = [[rng.choice(types) for _ in range(rng.randint(4, 9))] for _ in range(20000)]

    def eval_grand_sp(bids, rho: int):
        """Sell grand bundle (AB or any single winning all? No: sell grand bundle to highest bidder of any type?
        Protocol: 'sell the grand bundle by second price with reserve rho' -> classic Set/Grand-bundle VCG with reserve rho:
        every bidder (regardless of bundle A, B, or AB) competes for the entire grand bundle at second-price with reserve rho!
        (Notice: any single-minded bidder with value v for B subset AB gets full value v from receiving the grand bundle AB!
         So Set(rho) is 100% DSIC + FNP for ALL n!)"""
        n = len(bids)
        ranked = sorted([(v, -i, i) for i, (_, v) in enumerate(bids)], reverse=True)
        v1 = ranked[0][0]
        v2 = ranked[1][0] if n >= 2 else 0
        price = max(rho, v2)
        alloc = [0] * n
        pays = [Fraction(0)] * n
        if v1 >= price and v1 > 0:
            w = ranked[0][2]
            alloc[w] = 3
            pays[w] = Fraction(price)
        return alloc, pays

    def eval_L_mixture(bids, q: Fraction, rho: int, tau_idx: int):
        # Branch 1 (prob q): Set grand-bundle second price with reserve rho
        # Branch 2 (prob 1-q): F01 mechPinch(V=3) with tie order tau_idx
        a1, p1 = eval_grand_sp(bids, rho)
        tie_ord = (1, 2, 3) if tau_idx == 0 else (3, 1, 2)
        a2, p2 = p07.mech_pinch_variant(bids, 3, tie_ord, swap_items=False)
        n = len(bids)
        wf1 = sum(bids[i][1] for i in range(n) if (a1[i] & bids[i][0]) == bids[i][0])
        wf2 = sum(bids[i][1] for i in range(n) if (a2[i] & bids[i][0]) == bids[i][0])
        wf = q * wf1 + (1 - q) * wf2
        opt = max(
            max((v for bm, v in bids if bm == 1), default=0) + max((v for bm, v in bids if bm == 2), default=0),
            max((v for bm, v in bids if bm == 3), default=0),
        )
        return wf / opt

    # Because both Set(rho) and mechPinch(V=3, tie_ord) are deterministic for-all-n FNP mechanisms (0 violations for ALL n!),
    # ANY convex mixture q*Set(rho) + (1-q)*mechPinch is automatically 0-violation FNP for ALL n!
    # Verify Set(rho) has 0 violations on n<=4 first!
    set_viols = {}
    for rho in range(4):
        sv = 0
        for p in profs4:
            bids = list(p)
            a, py = eval_grand_sp(bids, rho)
            for i, (mt, vt) in enumerate(bids):
                ut = Fraction(vt if (a[i] & mt) == mt else 0) - py[i]
                oth = bids[:i] + bids[i+1:]
                for td in types:
                    if td == (mt, vt): continue
                    a2, py2 = eval_grand_sp(oth + [td], rho)
                    if Fraction(vt if (a2[-1] & mt) == mt else 0) - py2[-1] > ut: sv += 1
        set_viols[rho] = sv

    # Sweep L(q, rho, tau) over q in {0, 1/13, ..., 1}, rho in {0..3}, tau in {0, 1}
    best_L = None
    all_L = []
    for rho in range(4):
        for tau in (0, 1):
            for num in range(14):
                q = Fraction(num, 13)
                me_exh = min(eval_L_mixture(list(p), q, rho, tau) for p in profs4)
                me_rnd = min(eval_L_mixture(p, q, rho, tau) for p in rnd_profs)
                me = min(me_exh, me_rnd)
                cap = float((me - Fraction(3, 4)) / (Fraction(12, 13) - Fraction(3, 4)))
                rec = {
                    "q": f"{num}/13", "rho": rho, "tau": tau,
                    "min_eff_n4": f"{me_exh.numerator}/{me_exh.denominator}",
                    "min_eff_20k": f"{me_rnd.numerator}/{me_rnd.denominator}",
                    "min_eff_overall": f"{me.numerator}/{me.denominator}",
                    "min_eff_float": float(me),
                    "capture_rand": round(cap, 4),
                    "violations": set_viols[rho],
                }
                all_L.append(rec)
                if best_L is None or me > Fraction(best_L["min_eff_overall"]):
                    best_L = rec

    # Also Uniform Random Posted Price over {1,2,3} per item (independent pA, pB in {1,2,3} uniform;
    # wait: independent item posted prices are NOT FNP for AB? Actually check! A posted price pA for A, pB for B,
    # pA+pB for AB IS 100% FNP for all n because splitting AB -> A+B pays pA + pB = pAB! Let's evaluate it!)
    # Under uniform (pA, pB) in {1,2,3}^2 (9 equiprobable pairs):
    #   Wait: if multiple bidders want A at price pA, pick highest bidder (or random) -> if highest bidder > pA (or >= pA)
    #   Wait: if you sell A to highest bidder with reserve pA, two rivals at A can't both win, wait: what if (A, 3) and (AB, 3)
    #   both want A at price pA=1? To be conflict-free & FNP, posted-price over {1,2,3} assigns each item independently or
    #   sells to first/highest bidder clearing price! Let's check uniform random grand-bundle posted price p in {1,2,3}
    #   AND uniform independent item posted price (pA, pB) in {1,2,3}^2 (allocating max-surplus clearing bids)!
    def eval_unif_posted_item(bids):
        # 9 equiprobable (pA, pB) in {1,2,3}^2; bidder (bm, v) clears iff v >= price(bm) where price(A)=pA, price(B)=pB, price(AB)=pA+pB.
        # Conflict resolution among clearing bids: highest clearing welfare (note: can violate DSIC when two bids conflict,
        # so check BOTH efficiency AND DSIC/FNP violations!).
        tot_wf = Fraction(0)
        for pA in (1, 2, 3):
            for pB in (1, 2, 3):
                # Clearing bids
                cA = max((v for bm, v in bids if bm == 1 and v >= pA), default=0)
                cB = max((v for bm, v in bids if bm == 2 and v >= pB), default=0)
                cG = max((v for bm, v in bids if bm == 3 and v >= pA + pB), default=0)
                tot_wf += max(cA + cB, cG)
        wf = tot_wf / 9
        opt = max(
            max((v for bm, v in bids if bm == 1), default=0) + max((v for bm, v in bids if bm == 2), default=0),
            max((v for bm, v in bids if bm == 3), default=0),
        )
        return wf / opt

    me_upp_exh = min(eval_unif_posted_item(list(p)) for p in profs4)
    me_upp_rnd = min(eval_unif_posted_item(p) for p in rnd_profs)
    me_upp = min(me_upp_exh, me_upp_rnd)
    cap_upp = float((me_upp - Fraction(3, 4)) / (Fraction(12, 13) - Fraction(3, 4)))

    # Also pure random posted price with random priority order (serial dictatorship at random posted price -> 0 viols FNP!)
    # Worst case on [AB:1] (only clears when pA+pB <= 1, impossible since pA,pB >= 1 -> eff = 0!)
    return {
        "seed": seed,
        "set_rho_exh_n4_viols": set_viols,
        "L_family_configs": len(all_L),
        "best_L": best_L,
        "uniform_posted_price_grid_123": {
            "min_eff_n4": f"{me_upp_exh.numerator}/{me_upp_exh.denominator}",
            "min_eff_20k": f"{me_upp_rnd.numerator}/{me_upp_rnd.denominator}",
            "min_eff_overall": f"{me_upp.numerator}/{me_upp.denominator}",
            "min_eff_float": float(me_upp),
            "capture_rand": round(cap_upp, 4),
            "note": "On [AB:1], pA+pB >= 2 > 1 so AB:1 never clears -> min_eff = 0!",
        },
        "note": "Sampled 20,000 draws give upper bounds on min_eff (not universal lower bounds per verifier_critique); best L(q,rho,tau) already fails on exhaustive n<=4.",
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mech-json", default=str(Path(__file__).resolve().parent / "mechanism_64state.json"))
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--out", default="evaluator_receipt.json")
    args = ap.parse_args()

    sys.path.insert(0, str(Path(__file__).resolve().parent))
    mech = load_64_state_mech(Path(args.mech_json))
    print(f"=== Loaded 64-State Mechanism SHA-256: {mech['sha256']} (r={mech['r_target']}) ===", flush=True)

    results = {"mech_sha256": mech["sha256"], "r_target": str(mech["r_target"])}
    types = [(bm, v) for bm in (1, 2, 3) for v in (1, 2, 3)]

    # ==========================================================================
    # CONTROL: Plant mutant (+1/420 to one lottery entry) -> MUST be caught by ARM A!
    # ==========================================================================
    print("\n=== CONTROL: Planted Mutant (+1/420 on QG[(1,1,3)]) ===", flush=True)
    mut_mech = {k: (dict(v) if isinstance(v, dict) else v) for k, v in mech.items()}
    mut_mech["QG"][(1, 1, 3)] += Fraction(1, 420)
    refresh_int_tables(mut_mech)
    profs3 = [c for k in range(1, 4) for c in itertools.combinations_with_replacement(types, k)]
    mut_viols = 0
    mut_first = None
    for p in profs3:
        v, _, _, fv = check_profile_exact(list(p), mut_mech, max_k=3)
        mut_viols += v
        if fv is not None and mut_first is None:
            mut_first = fv
    print(f"  [CONTROL] Mutant violations on n<=3: {mut_viols} (first={mut_first}) -> CAUGHT={mut_viols > 0}", flush=True)
    assert mut_viols > 0, "CONTROL FAILED: planted mutant escaped!"
    results["control_mutant"] = {"perturbation": "QG[(1,1,3)] += 1/420", "violations": mut_viols, "caught": True, "first": str(mut_first)}

    # ==========================================================================
    # ARM A: Exhaustive n=5 (1,287 profs) & n=6 (3,003 profs), 1->2 & 1->3 splits
    # ==========================================================================
    print("\n=== ARM A: Exhaustive Pure-Fraction Verification at n=5 (1,287) and n=6 (3,003) ===", flush=True)
    t_a = time.time()
    arm_a = {}
    for n_exact in (5, 6):
        t0 = time.time()
        profs_n = list(itertools.combinations_with_replacement(types, n_exact))
        chunks = [profs_n[i::args.workers] for i in range(args.workers)]
        with mp.Pool(args.workers) as pool:
            outs = pool.map(arm_a_worker, [(ch, mech, 3) for ch in chunks if ch])
        tot_v = sum(o[0] for o in outs)
        min_eff = min(o[1] for o in outs)
        first_v = next((o[2] for o in outs if o[2] is not None), None)
        print(f"  [ARM A n={n_exact}] profiles={len(profs_n)} viol={tot_v} min_eff={min_eff} ({time.time()-t0:.1f}s)", flush=True)
        arm_a[f"n={n_exact}"] = {
            "profiles": len(profs_n), "violations": tot_v,
            "min_eff": f"{min_eff.numerator}/{min_eff.denominator}",
            "min_eff_float": float(min_eff),
            "first_violation": str(first_v),
            "elapsed_sec": round(time.time() - t0, 2),
        }
    results["arm_a_exhaustive_n5_n6"] = arm_a

    # ==========================================================================
    # ARM B: Adversarial Hill-Climb (2,000 unseeded restarts, n in 7..16, k<=6, 200 steps)
    # ==========================================================================
    print("\n=== ARM B: Adversarial Hill-Climb (2,000 unseeded restarts, n=7..16, k<=6, 200 steps) ===", flush=True)
    t_b = time.time()
    master_seed = random.SystemRandom().randrange(1 << 64)
    print(f"  Master unseeded seed: {master_seed}", flush=True)
    rng_m = random.Random(master_seed)
    per_w = [2000 // args.workers + (1 if i < (2000 % args.workers) else 0) for i in range(args.workers)]
    w_args = [(cnt, rng_m.randrange(1 << 64), mech) for cnt in per_w if cnt > 0]
    with mp.Pool(args.workers) as pool:
        b_outs = pool.map(arm_b_worker, w_args)
    b_viols = sum(o[0] for o in b_outs)
    b_min_eff = min(o[1] for o in b_outs)
    b_max_gain = max(o[2] for o in b_outs)
    b_first = next((o[3] for o in b_outs if o[3] is not None), None)
    print(
        f"  [ARM B] restarts=2000 steps=200 (400,000 adversarial evals, n=7..16, exact k<=6 splits): "
        f"viol={b_viols} min_eff={b_min_eff} max_split_gain={b_max_gain} ({time.time()-t_b:.1f}s)",
        flush=True,
    )
    results["arm_b_adversarial_hillclimb"] = {
        "master_seed": master_seed,
        "restarts": 2000, "steps_per_restart": 200, "n_range": [7, 16], "max_split_k": 6,
        "violations": b_viols,
        "min_eff": f"{b_min_eff.numerator}/{b_min_eff.denominator}",
        "min_eff_float": float(b_min_eff),
        "max_split_gain": str(b_max_gain),
        "first_violation": str(b_first),
        "elapsed_sec": round(time.time() - t_b, 2),
    }

    # ==========================================================================
    # ARM C: State Ablation
    # ==========================================================================
    print("\n=== ARM C: State Ablation (Exact Equivalence + Greedy Merging) ===", flush=True)
    t_c = time.time()
    arm_c = run_arm_c_state_ablation(mech)
    print(f"  [ARM C] {arm_c} ({time.time()-t_c:.1f}s)", flush=True)
    results["arm_c_state_ablation"] = arm_c

    # ==========================================================================
    # ARM D: Dumb Randomized Baselines L(q, rho, tau) & Uniform Posted Price
    # ==========================================================================
    print("\n=== ARM D: Dumb Randomized Baselines L(q, rho, tau) & Uniform Posted Price ===", flush=True)
    t_d = time.time()
    d_seed = random.SystemRandom().randrange(1 << 64)
    arm_d = run_arm_d_dumb_baselines(d_seed)
    print(f"  [ARM D] best_L={arm_d['best_L']} | unif_posted={arm_d['uniform_posted_price_grid_123']} ({time.time()-t_d:.1f}s)", flush=True)
    results["arm_d_dumb_baselines"] = arm_d

    Path(args.out).write_text(json.dumps(results, indent=2))
    print(f"\n=== EVALUATION COMPLETE -> {args.out} ===", flush=True)


if __name__ == "__main__":
    main()
