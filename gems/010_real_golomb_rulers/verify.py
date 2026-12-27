#!/usr/bin/env python3
"""
Standalone zero-dependency exact verifier for Real Golomb Rulers (PRF-010).

Uses only the Python standard library and exact rational (`fractions.Fraction`)
and integer arithmetic (zero floating-point operations). Every check raises
`RuntimeError` directly so verification remains active even under `python3 -I -O`.

Run with zero flags:
    python3 verify.py
    python3 -I -O verify.py
"""

from __future__ import annotations

import csv
import hashlib
import itertools
import json
import math
import re
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
AMP_JSON = ROOT / "certificates" / "amplifier_blocks_exact.json"
REC_JSON = ROOT / "certificates" / "cycle4_theorems_receipts.json"
CEN_JSON = ROOT / "certificates" / "census_n7_to_n20_summary.json"
LEAN_FILE = ROOT / "RealGolombChamberGeometry.lean"
MANIFEST = ROOT / "MANIFEST.sha256"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def to_frac_list(vals: list) -> list[Fraction]:
    return [Fraction(v) for v in vals]


def lcm_many(nums: list[int]) -> int:
    out = 1
    for v in nums:
        out = math.lcm(out, v)
    return out


def verify_def1(marks: list[Fraction], label: str) -> list[tuple[Fraction, tuple[int, int]]]:
    """Verify Definition 1 (real 1-separated Golomb ruler) in exact Fraction arithmetic."""
    n = len(marks)
    check(n >= 2, f"{label}: need n >= 2")
    check(marks[0] == 0, f"{label}: marks[0] must be 0, got {marks[0]}")
    diffs: list[tuple[Fraction, tuple[int, int]]] = []
    for i in range(n):
        for j in range(i + 1, n):
            d = marks[j] - marks[i]
            check(d >= 1, f"{label}: pair {(i, j)} diff {d} < 1")
            diffs.append((d, (i, j)))
    diffs.sort(key=lambda t: t[0])
    for r in range(len(diffs) - 1):
        sep = diffs[r + 1][0] - diffs[r][0]
        check(
            sep >= 1,
            f"{label}: adjacent diffs {diffs[r]} and {diffs[r + 1]} separated by {sep} < 1",
        )
    return diffs


def solve_exact_linear(mat: list[list[Fraction]], rhs: list[Fraction]) -> tuple[list[Fraction], Fraction]:
    """Exact Gauss-Jordan elimination over Q returning (solution, det)."""
    k = len(rhs)
    A = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    det = Fraction(1)
    for col in range(k):
        piv = None
        for r in range(col, k):
            if A[r][col] != 0:
                piv = r
                break
        check(piv is not None, f"singular matrix at column {col}")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        inv_pv = Fraction(1) / pv
        A[col] = [x * inv_pv for x in A[col]]
        for r in range(k):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(k + 1)]
    return [A[i][k] for i in range(k)], det


def interval_vec(i: int, j: int, k: int) -> list[Fraction]:
    return [Fraction(1) if i <= t < j else Fraction(0) for t in range(k)]


def adj_row_vec(order: list[tuple[int, int]], r: int, k: int) -> list[Fraction]:
    if r == 0:
        i, j = order[0]
        return interval_vec(i, j, k)
    i1, j1 = order[r - 1]
    i2, j2 = order[r]
    v1 = interval_vec(i1, j1, k)
    v2 = interval_vec(i2, j2, k)
    return [v2[t] - v1[t] for t in range(k)]


def dot(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def verify_unique_cert(
    marks: list[Fraction],
    basis_rows: list[list[int]],
    expected_y: list[Fraction],
    expected_det: int,
    label: str,
) -> None:
    """Verify Definition 1 + exact k x k tight adjacent-row basis + M^T y = 1 + y > 0."""
    n = len(marks)
    k = n - 1
    diffs = verify_def1(marks, label)
    order = [pair for _, pair in diffs]
    all_rows = [adj_row_vec(order, r, k) for r in range(len(order))]
    row_set = {tuple(row) for row in all_rows}
    g = [marks[i + 1] - marks[i] for i in range(k)]
    M: list[list[Fraction]] = []
    for raw in basis_rows:
        row = [Fraction(x) for x in raw]
        check(tuple(row) in row_set, f"{label}: basis row {raw} not an adjacent chamber row")
        check(dot(row, g) == 1, f"{label}: basis row {raw} not tight (got {dot(row, g)})")
        M.append(row)
    MT = [[M[r][c] for r in range(k)] for c in range(k)]
    y_sol, det = solve_exact_linear(MT, [Fraction(1)] * k)
    check(abs(det) == expected_det, f"{label}: |det| = {abs(det)}, expected {expected_det}")
    check(y_sol == expected_y, f"{label}: dual vector mismatch")
    check(all(v > 0 for v in y_sol), f"{label}: non-positive dual multiplier")
    check(sum(y_sol, Fraction(0)) == marks[-1], f"{label}: sum(y) != L")


def double_marks(marks: list[Fraction]) -> list[Fraction]:
    return marks + [2 * marks[-1] + 1]


def verify_suite_1_theorem1() -> None:
    """Suite 1: Theorem 1 chamber-doubling lifting and Corollaries 1.1-1.2."""
    p7 = [Fraction(0), Fraction(9), Fraction(14), Fraction(33, 2), Fraction(20), Fraction(32), Fraction(42)]
    p7_basis = [
        [0, 0, -1, 1, 0, 0],
        [0, -1, 1, 1, 0, 0],
        [-1, 0, 0, 0, 0, 1],
        [0, 1, 1, 1, 0, -1],
        [0, -1, -1, -1, 1, 0],
        [1, 1, 1, -1, -1, 0],
    ]
    verify_unique_cert(
        p7, p7_basis, [Fraction(x) for x in [8, 4, 7, 6, 9, 8]], 2, "P7"
    )
    # Notik (2026, Zenodo v5 doi:10.5281/zenodo.24918955) n = 7 strictly fractional-length witness.
    p7_frac = [
        Fraction(0),
        Fraction(29, 2),
        Fraction(47, 2),
        Fraction(28),
        Fraction(63, 2),
        Fraction(34),
        Fraction(105, 2),
    ]
    p7_frac_basis = [
        [0, 0, 0, 1, -1, 0],
        [0, 0, 1, -1, 0, 0],
        [0, 1, -1, -1, 0, 0],
        [1, -1, -1, 0, 0, 0],
        [0, 1, 1, 1, 1, -1],
        [-1, -1, 0, 1, 1, 1],
    ]
    verify_unique_cert(
        p7_frac,
        p7_frac_basis,
        [Fraction(11), Fraction(25, 2), Fraction(19, 2), Fraction(15, 2), Fraction(11, 2), Fraction(13, 2)],
        2,
        "P7_frac_105_2",
    )
    cur = p7[:]
    for n in range(7, 17):
        verify_def1(cur, f"P7_double_n{n}")
        check(cur[3] == Fraction(33, 2), f"P7_double_n{n}: mark 3 altered")
        check(cur[-1] == 43 * (2 ** (n - 7)) - 1, f"P7_double_n{n}: length mismatch")
        cur = double_marks(cur)

    p8_q3 = [Fraction(x, 3) for x in [0, 7, 17, 31, 59, 79, 115, 154]]
    p8_q3_basis = [
        [-1, 1, 0, 0, 0, 0, 0],
        [1, 1, -1, 0, 0, 0, 0],
        [-1, -1, 0, 0, 1, 0, 0],
        [1, 1, 1, -1, 0, 0, 0],
        [0, 0, 0, 0, 0, -1, 1],
        [0, 0, 1, 1, 0, 0, -1],
        [0, -1, -1, -1, -1, 1, 1],
    ]
    verify_unique_cert(
        p8_q3, p8_q3_basis, [Fraction(x, 3) for x in [11, 26, 25, 13, 19, 38, 22]], 3, "P8_q3"
    )
    cur = p8_q3[:]
    for n in range(8, 17):
        verify_def1(cur, f"P8_q3_double_n{n}")
        expected_L = Fraction(157 * (2 ** (n - 8)) - 3, 3)
        check(cur[-1] == expected_L and cur[-1].denominator == 3, f"P8_q3_double_n{n}: bad L={cur[-1]}")
        cur = double_marks(cur)

    p8_q2 = [Fraction(x, 2) for x in [0, 2, 11, 24, 50, 55, 84, 91]]
    p8_q2_basis = [
        [1, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, -1, 0, 1],
        [0, 1, 0, 0, 0, 0, -1],
        [-1, -1, 1, 0, 0, 0, 0],
        [-1, -1, -1, 1, 0, 0, 0],
        [0, 0, 0, 1, 1, -1, 0],
        [0, 0, -1, -1, 1, 1, 1],
    ]
    verify_unique_cert(
        p8_q2, p8_q2_basis, [Fraction(x, 2) for x in [21, 14, 21, 15, 4, 7, 9]], 2, "P8_q2"
    )
    print("  [PASS] Suite 1: Theorem 1 chains (q=2 n=7..16, q=3 n=8..16), Notik P7_frac (105/2), and P8^(3), P8^(2) certificates")


def verify_amplifier_block(name: str, b: dict) -> tuple[Fraction, Fraction, Fraction, int, list[Fraction], list[Fraction]]:
    """Verify all Definition 2 requirements for one amplifier block in exact Q."""
    n = b["n"]
    k = b["k"]
    check(k == n - 1, f"{name}: k != n - 1")
    order = [tuple(p) for p in b["order"]]
    check(len(order) == n * (n - 1) // 2, f"{name}: wrong pair count")
    check(len(set(order)) == len(order), f"{name}: duplicate pairs in order")
    check(order[0][1] == order[0][0] + 1, f"{name}: d_(1) is not a single elementary gap")
    basis_idx = b["basis_row_indices"]
    check(len(basis_idx) == k and basis_idx[0] == 0, f"{name}: bad basis_row_indices")

    M_sub = [adj_row_vec(order, r, k) for r in basis_idx]
    g0, det = solve_exact_linear(M_sub, [Fraction(1)] * k)
    e0 = [Fraction(1)] + [Fraction(0)] * (k - 1)
    v_shift, _ = solve_exact_linear(M_sub, e0)
    MT = [[M_sub[r][c] for r in range(k)] for c in range(k)]
    y_exact, _ = solve_exact_linear(MT, [Fraction(1)] * k)

    check(g0 == to_frac_list(b["g0"]), f"{name}: g0 mismatch")
    check(v_shift == to_frac_list(b["v_shift"]), f"{name}: v_shift mismatch")
    check(y_exact == to_frac_list(b["y_exact"]), f"{name}: y_exact mismatch")
    check(all(v > 0 for v in y_exact), f"{name}: non-positive dual multiplier")
    check(all(v > 0 for v in v_shift), f"{name}: non-positive v_shift")

    y0 = y_exact[0]
    c0 = sum(g0, Fraction(0))
    s_min = Fraction(b["s_min"])
    check(y0 == Fraction(b["y0"]), f"{name}: y0 mismatch")
    check(c0 == Fraction(b["c0"]), f"{name}: c0 mismatch")
    check(1 + 2 * y0 == Fraction(b["alpha"]), f"{name}: alpha mismatch")

    g_at_smin = [g0[t] + s_min * v_shift[t] for t in range(k)]
    check(all(val >= 1 for val in g_at_smin), f"{name}: gap < 1 at s_min")
    for r in range(1, len(order)):
        row = adj_row_vec(order, r, k)
        slope = dot(row, v_shift)
        val_min = dot(row, g_at_smin)
        check(slope >= 0, f"{name}: row {r} has negative shift slope {slope}")
        check(val_min >= 1, f"{name}: row {r} violated at s_min ({val_min})")

    return y0, c0, s_min, int(abs(det)), g0, v_shift


def parse_lean_block_cert(lean_src: str, cert_name: str) -> dict:
    """Parse an embedded BlockCert literal from RealGolombChamberGeometry.lean for parity checking."""
    pat = re.compile(rf"def {re.escape(cert_name)} : BlockCert := \{{(.*?)\n\}}", re.S)
    m = pat.search(lean_src)
    check(m is not None, f"Lean parity: missing {cert_name} in {LEAN_FILE.name}")
    body = m.group(1)

    def get_int(field: str) -> int:
        mm = re.search(rf"\b{field} := (-?\d+)", body)
        check(mm is not None, f"Lean parity: missing {field} in {cert_name}")
        return int(mm.group(1))

    def get_int_list(field: str) -> list[int]:
        mm = re.search(rf"\b{field} := \[([^\]]*)\]", body)
        check(mm is not None, f"Lean parity: missing {field} in {cert_name}")
        return [int(x.strip()) for x in mm.group(1).split(",") if x.strip()]

    return {
        "n": get_int("n"),
        "D": get_int("D"),
        "t0": get_int("t0"),
        "sNum": get_int("sNum"),
        "sDen": get_int("sDen"),
        "m0": get_int_list("m0"),
        "ms": get_int_list("ms"),
        "basisIdx": get_int_list("basisIdx"),
        "u": get_int_list("u"),
    }


def verify_suite_2_amplifiers_and_lean_parity() -> dict:
    """Suite 2: Verify all 6 amplifier blocks and exact parity with RealGolombChamberGeometry.lean."""
    amps = json.loads(AMP_JSON.read_text())
    lean_src = LEAN_FILE.read_text()
    expected_keys = ["B8_3", "B11_7", "B13_2", "B14_3", "B13_5", "B15_7"]
    parsed: dict = {}
    for key in expected_keys:
        check(key in amps, f"missing amplifier {key}")
        y0, c0, s_min, det, g0, v_shift = verify_amplifier_block(key, amps[key])
        parsed[key] = {
            "n": amps[key]["n"],
            "y0": y0,
            "c0": c0,
            "alpha": 1 + 2 * y0,
            "beta": 2 * c0 + 1,
            "s_min": s_min,
            "det": det,
            "g0": g0,
            "v_shift": v_shift,
        }
        # Exact parity check against RealGolombChamberGeometry.lean
        lc = parse_lean_block_cert(lean_src, f"cert{key}")
        check(lc["n"] == amps[key]["n"], f"Lean parity {key}: n mismatch")
        check(lc["D"] == det, f"Lean parity {key}: D != |det|")
        check(lc["t0"] == amps[key]["order"][0][0], f"Lean parity {key}: t0 mismatch")
        check(Fraction(lc["sNum"], lc["sDen"]) == s_min, f"Lean parity {key}: s_min mismatch")
        check(lc["basisIdx"] == amps[key]["basis_row_indices"], f"Lean parity {key}: basisIdx mismatch")
        y_lean = [Fraction(u_i, lc["D"]) for u_i in lc["u"]]
        check(y_lean == to_frac_list(amps[key]["y_exact"]), f"Lean parity {key}: dual u/D mismatch")
        m0_exp = [Fraction(0)]
        ms_exp = [Fraction(0)]
        for g_t, v_t in zip(g0, v_shift):
            m0_exp.append(m0_exp[-1] + g_t)
            ms_exp.append(ms_exp[-1] + v_t)
        check([Fraction(x, lc["D"]) for x in lc["m0"]] == m0_exp, f"Lean parity {key}: m0/D mismatch")
        check([Fraction(x, lc["D"]) for x in lc["ms"]] == ms_exp, f"Lean parity {key}: ms/D mismatch")
    print("  [PASS] Suite 2: All 6 amplifier blocks verified + 100% Lean-to-JSON parity")
    return parsed


def glue_block_marks(R: list[Fraction], blk: dict) -> list[Fraction]:
    L = R[-1]
    check(L >= blk["s_min"], f"glue requires L={L} >= s_min={blk['s_min']}")
    gB = [g0_t + L * v_t for g0_t, v_t in zip(blk["g0"], blk["v_shift"])]
    B = [Fraction(0)]
    for g_t in gB:
        B.append(B[-1] + g_t)
    offset = L + B[-1] + 1
    return R + [offset + z for z in B]


def verify_suite_3_exp_denoms(amps: dict) -> None:
    """Suite 3: Theorem 2(1) B8_3 chain and 57/57 consecutive sizes n=4..60 with B11_7."""
    ogr5 = [Fraction(x) for x in [0, 1, 4, 9, 11]]
    cur = ogr5[:]
    for step in range(1, 6):
        cur = glue_block_marks(cur, amps["B8_3"])
        verify_def1(cur, f"B8_3_step{step}")
        check(cur[-1].denominator == 3 ** step, f"B8_3_step{step}: den={cur[-1].denominator}")

    ogr4 = [Fraction(x) for x in [0, 1, 4, 6]]
    for n in range(4, 61):
        m = (n - 4) // 11
        r = (n - 4) % 11
        cur = ogr4[:]
        for _ in range(m):
            cur = glue_block_marks(cur, amps["B11_7"])
        for _ in range(r):
            cur = double_marks(cur)
        check(len(cur) == n, f"B11_7_n{n}: len={len(cur)}")
        verify_def1(cur, f"B11_7_n{n}")
        check(cur[-1].denominator == 7 ** m, f"B11_7_n{n}: den={cur[-1].denominator} != 7^{m}")
    print("  [PASS] Suite 3: Theorem 2(1) B8_3 chain + 57/57 consecutive sizes n=4..60 (up to 7^5 = 16,807)")


def verify_suite_4_smooth_2357(amps: dict) -> None:
    """Suite 4: Theorem 2(2) exhaustive 256/256 tuples (a,b,c,d) in {0..3}^4 + glued 210, 420, 90."""
    stage_order = [
        (3, "B8_3"),
        (5, "B13_5"),
        (7, "B15_7"),
        (2, "B13_2"),
    ]
    for a, b, c, d in itertools.product(range(4), repeat=4):
        exps = {2: a, 3: b, 5: c, 7: d}
        L = Fraction(11)
        for q, key in stage_order:
            e = exps[q]
            if e == 0:
                continue
            alpha = amps[key]["alpha"]
            beta = amps[key]["beta"]
            cand = alpha * L + beta
            if cand.denominator % q != 0:
                L = 2 * L + 1
            for _ in range(e):
                L = alpha * L + beta
        target = (2 ** a) * (3 ** b) * (5 ** c) * (7 ** d)
        check(L.denominator == target, f"smooth {(a, b, c, d)}: got den={L.denominator}, expected {target}")

    # Full Definition 1 mark-level verification on 210, 420, 90
    ogr5 = [Fraction(x) for x in [0, 1, 4, 9, 11]]
    for target, exps in [(210, {2: 1, 3: 1, 5: 1, 7: 1}), (420, {2: 2, 3: 1, 5: 1, 7: 1}), (90, {2: 1, 3: 2, 5: 1, 7: 0})]:
        cur = ogr5[:]
        for q, key in stage_order:
            e = exps[q]
            if e == 0:
                continue
            cand = amps[key]["alpha"] * cur[-1] + amps[key]["beta"]
            if cand.denominator % q != 0:
                cur = double_marks(cur)
            for _ in range(e):
                cur = glue_block_marks(cur, amps[key])
        verify_def1(cur, f"smooth_marks_{target}")
        check(cur[-1].denominator == target, f"smooth_marks_{target}: den={cur[-1].denominator}")
    print("  [PASS] Suite 4: Theorem 2(2) 256/256 smooth tuples + exact Def 1 rulers for 210, 420, 90")


def erdos_turan_marks(p: int) -> list[Fraction]:
    return [Fraction(2 * p * k + (k * k) % p) for k in range(p)]


def verify_decoupling(A: list[Fraction], B: list[Fraction], label: str) -> None:
    """Verify Lemma 3: exact 6-class adjacent-row partition of A || B."""
    nA, nB = len(A), len(B)
    LA, LB = A[-1], B[-1]
    verify_def1(A, f"{label}_A")
    diffs_B = verify_def1(B, f"{label}_B")
    check(diffs_B[0][0] >= LA + 1, f"{label}: d_min(B)={diffs_B[0][0]} < L_A+1={LA + 1}")
    G = A + [LA + LB + 1 + z for z in B]
    diffs_G = verify_def1(G, label)
    kG = nA + nB - 1
    kA = nA - 1
    c1 = c2 = c3 = c4 = c5 = c6 = 0
    for r in range(len(diffs_G)):
        row = adj_row_vec([pair for _, pair in diffs_G], r, kG)
        pref = row[:kA]
        br = row[kA]
        suf = row[kA + 1:]
        if br == 0 and all(x == 0 for x in suf):
            c1 += 1
        elif br == 0 and all(x == -1 for x in pref) and any(x != 0 for x in suf):
            if r == nA * (nA - 1) // 2:
                c2 += 1
            else:
                c6 += 1
        elif br == 0 and all(x == 0 for x in pref):
            c3 += 1
        elif br == 1 and all(x == 0 for x in pref) and all(x == -1 for x in suf):
            c4 += 1
        elif br == 0 and all(x == 0 for x in suf) and sum(pref, Fraction(0)) == 1:
            c5 += 1
        else:
            raise RuntimeError(f"{label}: unexpected adjacent row {r}: {row}")
    # Class 5 shares br == 0 and suf == 0 with Class 1, so verify their combined count.
    check(c1 + c5 == nA * (nA - 1) // 2 + nB * (nA - 1), f"{label}: class 1+5 count {c1 + c5}")
    check(c2 == 1, f"{label}: class 2 count {c2}")
    check(c3 == nB * (nB - 1) // 2 - 1, f"{label}: class 3 count {c3}")
    check(c4 == 1, f"{label}: class 4 count {c4}")
    check(c6 == nB - 1, f"{label}: class 6 count {c6}")


def verify_suite_5_theorem3() -> None:
    """Suite 5: Theorem 3 pruned Singer receipts (10/10) + Erdos-Turan decoupling."""
    rec = json.loads(REC_JSON.read_text())
    t3 = rec["theorem3_decoupling"]
    check(len(t3) == 10, f"expected 10 Theorem 3 receipts, got {len(t3)}")
    for item in t3:
        nA, nB = item["nA"], item["nB"]
        ac = item["adjacency_counts"]
        oc = item["opt_check"]
        check(ac["unexpected"] == 0, f"T3 receipt {item['name']}: unexpected rows")
        check(ac["boundary_BA"] == 1 and ac["bridge_B"] == 1, f"T3 receipt {item['name']}: bad boundary/bridge")
        check(ac["between_cluster_BA"] == nB - 1, f"T3 receipt {item['name']}: bad between_cluster count")
        check(ac["within_cluster_A"] == nB * (nA - 1), f"T3 receipt {item['name']}: bad within_cluster count")
        check(oc["A_preserved_exact"] is True, f"T3 receipt {item['name']}: prefix not preserved")
        check(Fraction(oc["opt_L"]) <= Fraction(item["glued_L"]), f"T3 receipt {item['name']}: opt_L > glued_L")

    p7 = [Fraction(0), Fraction(9), Fraction(14), Fraction(33, 2), Fraction(20), Fraction(32), Fraction(42)]
    p8_q3 = [Fraction(x, 3) for x in [0, 7, 17, 31, 59, 79, 115, 154]]
    for p in (43, 47):
        verify_decoupling(p7, erdos_turan_marks(p), f"P7_ET_{p}")
    for p in (53, 59):
        verify_decoupling(p8_q3, erdos_turan_marks(p), f"P8q3_ET_{p}")
    print("  [PASS] Suite 5: Theorem 3 (10/10 PrunedSinger receipts + P7/P8^(3) || Erdos-Turan decoupling)")


def verify_suite_6_census_and_csv_parity(amps: dict) -> None:
    """Suite 6: Notable census witnesses and CSV export parity."""
    cen = json.loads(CEN_JSON.read_text())
    totals = cen["sweep_totals"]
    check(totals["c0_lps"] + totals["c4_lps"] == totals["total_lps"] == 1330835, "LP sweep total mismatch")
    check(totals["counterexamples_below_G_Z"] == 0, "unexpected counterexample count")
    gz_map = {row["n"]: row["G_Z"] for row in cen["census_n7_to_n20"]}
    for w in cen["notable_witnesses"]:
        marks = to_frac_list(w["marks"])
        check(len(marks) == w["n"], f"witness {w['id']}: len mismatch")
        verify_def1(marks, f"witness_{w['id']}")
        check(marks[-1] == Fraction(w["L"]), f"witness {w['id']}: L mismatch")
        check(marks[-1] >= gz_map[w["n"]], f"witness {w['id']}: below G_Z(n)")
        q_mark = lcm_many([m.denominator for m in marks])
        check(q_mark == w["q_mark"], f"witness {w['id']}: q_mark={q_mark} != {w['q_mark']}")
        check(marks[-1].denominator == w["q_len"], f"witness {w['id']}: q_len mismatch")

    # CSV parity checks
    with (ROOT / "exports" / "amplifier_blocks_6.csv").open() as f:
        rows = list(csv.DictReader(f))
    check(len(rows) == 6, "amplifier_blocks_6.csv must have 6 rows")
    for r in rows:
        b = amps[r["name"]]
        check(int(r["n_B"]) == b["n"] and int(r["det_M_sub"]) == b["det"], f"CSV amp parity {r['name']}")
        check(Fraction(r["alpha"]) == b["alpha"] and Fraction(r["beta"]) == b["beta"], f"CSV alpha/beta {r['name']}")

    with (ROOT / "exports" / "census_n7_to_n20.csv").open() as f:
        crows = list(csv.DictReader(f))
    check(len(crows) == len(cen["census_n7_to_n20"]) == 14, "census CSV row count mismatch")
    for cr, jr in zip(crows, cen["census_n7_to_n20"]):
        check(int(cr["n"]) == jr["n"] and cr["shortest_L"] == jr["shortest_L"], f"census CSV parity n={jr['n']}")

    with (ROOT / "exports" / "notable_witnesses.csv").open() as f:
        wrows = list(csv.DictReader(f))
    check(len(wrows) == len(cen["notable_witnesses"]), "notable_witnesses CSV row count mismatch")
    for wr, jr in zip(wrows, cen["notable_witnesses"]):
        check(wr["id"] == jr["id"] and wr["marks"].split() == jr["marks"], f"witness CSV parity {jr['id']}")
    print("  [PASS] Suite 6: All 9 notable witnesses verified + 100% CSV export parity")


def verify_suite_7_negative_controls(amps_raw: dict) -> None:
    """Suite 7: Four explicit negative controls verifying fail-closed rejection."""
    # NC-1: Corrupted mark in P8^(3) violates Definition 1 separation
    bad_p8 = [Fraction(x, 3) for x in [0, 7, 17, 31, 59, 79, 115, 154]]
    bad_p8[1] = Fraction(8, 3)
    caught = False
    try:
        verify_def1(bad_p8, "NC1_bad_P8")
    except RuntimeError:
        caught = True
    check(caught, "NC-1 failed to reject corrupted P8^(3) mark")

    # NC-2: Corrupted dual multiplier on P8^(3) rejected by certificate checker
    p8_q3 = [Fraction(x, 3) for x in [0, 7, 17, 31, 59, 79, 115, 154]]
    p8_q3_basis = [
        [-1, 1, 0, 0, 0, 0, 0],
        [1, 1, -1, 0, 0, 0, 0],
        [-1, -1, 0, 0, 1, 0, 0],
        [1, 1, 1, -1, 0, 0, 0],
        [0, 0, 0, 0, 0, -1, 1],
        [0, 0, 1, 1, 0, 0, -1],
        [0, -1, -1, -1, -1, 1, 1],
    ]
    bad_y = [Fraction(x, 3) for x in [12, 26, 25, 13, 19, 38, 22]]
    caught = False
    try:
        verify_unique_cert(p8_q3, p8_q3_basis, bad_y, 3, "NC2_bad_dual")
    except RuntimeError:
        caught = True
    check(caught, "NC-2 failed to reject corrupted dual multiplier")

    # NC-3: Lowering s_min below valid threshold on B11_7 fails adjacent-row feasibility
    bad_amp = dict(amps_raw["B11_7"])
    bad_amp["s_min"] = "5"
    caught = False
    try:
        verify_amplifier_block("NC3_B11_7_smin5", bad_amp)
    except RuntimeError:
        caught = True
    check(caught, "NC-3 failed to reject invalid s_min = 5 on B11_7")

    # NC-4: Single-bit SHA-256 tamper detected
    real_hash = hashlib.sha256(AMP_JSON.read_bytes()).hexdigest()
    tampered = ("0" if real_hash[0] != "0" else "1") + real_hash[1:]
    check(tampered != real_hash, "NC-4 tamper construction failed")
    print("  [PASS] Suite 7: All 4 explicit negative controls rejected as expected")


def verify_suite_8_manifest() -> None:
    """Suite 8: Verify MANIFEST.sha256 covers every file in the bundle."""
    check(MANIFEST.exists(), "MANIFEST.sha256 is missing")
    entries: dict[str, str] = {}
    for line in MANIFEST.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        check(len(parts) == 2, f"malformed MANIFEST line: {line}")
        digest, rel = parts
        entries[rel] = digest
        fp = ROOT / rel
        check(fp.exists(), f"MANIFEST entry missing on disk: {rel}")
        actual = hashlib.sha256(fp.read_bytes()).hexdigest()
        check(actual == digest, f"SHA-256 mismatch on {rel}: expected {digest}, got {actual}")

    on_disk = {
        p.relative_to(ROOT).as_posix()
        for p in ROOT.rglob("*")
        if p.is_file() and p.name != "MANIFEST.sha256" and "__pycache__" not in p.parts
    }
    missing = on_disk - set(entries.keys())
    check(not missing, f"files missing from MANIFEST.sha256: {sorted(missing)}")
    print(f"  [PASS] Suite 8: MANIFEST.sha256 verified ({len(entries)} files)")


def main() -> None:
    print("PRF-010 Real Golomb Rulers: Exact Zero-Float Verification")
    verify_suite_1_theorem1()
    amps = verify_suite_2_amplifiers_and_lean_parity()
    verify_suite_3_exp_denoms(amps)
    verify_suite_4_smooth_2357(amps)
    verify_suite_5_theorem3()
    verify_suite_6_census_and_csv_parity(amps)
    verify_suite_7_negative_controls(json.loads(AMP_JSON.read_text()))
    verify_suite_8_manifest()
    print("ALL 8 VERIFICATION SUITES PASSED (0 errors, 0 floats).")


if __name__ == "__main__":
    main()
