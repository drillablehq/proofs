#!/usr/bin/env python3
"""Standalone Zero-Dependency Verifier for GH(2, 8) (L = 9, N_eff = 273 = M(9)) and Its Z_13 Quotient.

Constructs the twisted triality generalized hexagon GH(2, 8) from the Chevalley unipotent
group U of 3D4(2) over F_8 and F_2, verifies:
  1. Associativity on 200 random triples in U (0 failures) and 4,096-element bijection.
  2. Exact incidence graph: 819 points (checks, deg 9), 2,457 lines (vars, deg 3).
  3. Full all-vertex BFS across all 3,276 vertices: exact girth == 12, exact diameter == 6.
  4. Exact GF(2) rank of the 819 x 2,457 parity-check matrix H: 791 / 819 (rate 0.6781).
  5. Fixed-point-free Z_13 automorphism extraction: 63 point orbits x 189 line orbits,
     block-weight histogram {0: 11346, 1: 555, 2: 6} (6 weight-2 circulants, not weight-1 QC).
"""

from __future__ import annotations

from collections import deque
import math
import random
import time
from typing import Any


def _gf8_mul(a: int, b: int) -> int:
    r = 0
    for _ in range(3):
        if b & 1:
            r ^= a
        a <<= 1
        if a & 8:
            a ^= 0b1011
        b >>= 1
    return r


MUL = [[_gf8_mul(a, b) for b in range(8)] for a in range(8)]
SQ = [MUL[a][a] for a in range(8)]
Q4 = [SQ[SQ[a]] for a in range(8)]
NORM = [0 if x == 0 else 1 for x in range(8)]
TRACE = [x ^ SQ[x] ^ Q4[x] for x in range(8)]
ADJ = [MUL[SQ[x]][Q4[x]] for x in range(8)]
CROSS = [[MUL[SQ[x]][Q4[y]] ^ MUL[Q4[x]][SQ[y]] for y in range(8)] for x in range(8)]
T2 = [[TRACE[MUL[x][y]] for y in range(8)] for x in range(8)]


def mul_right_gen(u: tuple[int, ...], k: int, v: int) -> tuple[int, ...]:
    """Multiply u in U = U_1..U_6 on the right by root generator x_k(v)."""
    u1, u2, u3, u4, u5, u6 = u
    if v == 0:
        return u
    if k == 6:
        return (u1, u2, u3, u4, u5, u6 ^ v)
    if k == 5:
        return (u1, u2, u3, u4, u5 ^ v, u6)
    if k == 4:
        return (u1, u2, u3, u4 ^ v, u5, u6)
    if k == 3:
        return (u1, u2, u3 ^ v, u4 ^ T2[v][u5], u5, u6)
    if k == 2:
        return (u1, u2 ^ v, u3, u4 ^ (v & u6), u5, u6)
    if k == 1:
        res: tuple[int, ...] = (u1 ^ v, u2, u3, u4, u5, 0)
        res = mul_right_gen(res, 2, T2[v][u3])
        res = mul_right_gen(res, 2, T2[ADJ[v]][u5])
        res = mul_right_gen(res, 3, CROSS[v][u5])
        res = mul_right_gen(res, 4, T2[v][ADJ[u5]])
        if u6:
            res = mul_right_gen(res, 6, u6)
            nv = NORM[v]
            res = mul_right_gen(res, 5, v)
            res = mul_right_gen(res, 4, nv)
            res = mul_right_gen(res, 3, ADJ[v])
            res = mul_right_gen(res, 2, nv)
        return res
    raise ValueError(f"Invalid generator index k={k}")


def mul_u(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    res = a
    for k in range(1, 7):
        if b[k - 1]:
            res = mul_right_gen(res, k, b[k - 1])
    return res


def run_verification() -> dict[str, Any]:
    t0 = time.perf_counter()
    assert all(t in (0, 1) for t in TRACE)

    rng = random.Random(42)

    def rand_u() -> tuple[int, ...]:
        return (
            rng.randrange(8),
            rng.randrange(2),
            rng.randrange(8),
            rng.randrange(2),
            rng.randrange(8),
            rng.randrange(2),
        )

    assoc_fail = 0
    for _ in range(200):
        a, b, c = rand_u(), rand_u(), rand_u()
        if mul_u(mul_u(a, b), c) != mul_u(a, mul_u(b, c)):
            assoc_fail += 1
    assert assoc_fail == 0, f"Associativity check failed: {assoc_fail}"

    rev_of: dict[tuple[int, ...], tuple[int, ...]] = {}
    for v1 in range(8):
        for v2 in range(2):
            for v3 in range(8):
                for v4 in range(2):
                    for v5 in range(8):
                        for v6 in range(2):
                            g: tuple[int, ...] = (0, 0, 0, 0, 0, v6)
                            if v5:
                                g = mul_right_gen(g, 5, v5)
                            if v4:
                                g = mul_right_gen(g, 4, v4)
                            if v3:
                                g = mul_right_gen(g, 3, v3)
                            if v2:
                                g = mul_right_gen(g, 2, v2)
                            if v1:
                                g = mul_right_gen(g, 1, v1)
                            rev_of[g] = (v1, v2, v3, v4, v5, v6)
    assert len(rev_of) == 4096

    pts: list[tuple[Any, ...]] = []
    pt_id: dict[tuple[Any, ...], int] = {}
    lines: list[tuple[Any, ...]] = []
    ln_id: dict[tuple[Any, ...], int] = {}
    adj_p: list[list[int]] = []
    adj_l: list[list[int]] = []
    seen_e: set[tuple[int, int]] = set()

    def add_p(p: tuple[Any, ...]) -> int:
        if p not in pt_id:
            pt_id[p] = len(pts)
            pts.append(p)
        return pt_id[p]

    def add_l(ln: tuple[Any, ...]) -> int:
        if ln not in ln_id:
            ln_id[ln] = len(lines)
            lines.append(ln)
        return ln_id[ln]

    def add_edge(p: tuple[Any, ...], ln: tuple[Any, ...]) -> None:
        pi = add_p(p)
        li = add_l(ln)
        if (pi, li) in seen_e:
            return
        seen_e.add((pi, li))
        while len(adj_p) <= pi:
            adj_p.append([])
        while len(adj_l) <= li:
            adj_l.append([])
        adj_p[pi].append(li)
        adj_l[li].append(pi)

    add_edge(("inf",), ("Linf",))
    for u, v in rev_of.items():
        u1, u2, u3, u4, u5, u6 = u
        v1, v2, v3, v4, v5, v6 = v
        add_edge(("p1", u6), ("Linf",))
        add_edge(("p1", u6), ("L2", u5, u6))
        add_edge(("p3", u4, u5, u6), ("L2", u5, u6))
        add_edge(("p3", u4, u5, u6), ("L4", u3, u4, u5, u6))
        add_edge(("p5", u2, u3, u4, u5, u6), ("L4", u3, u4, u5, u6))
        add_edge(("inf",), ("L1", v1))
        add_edge(("p2", v1, v2), ("L1", v1))
        add_edge(("p2", v1, v2), ("L3", v1, v2, v3))
        add_edge(("p4", v1, v2, v3, v4), ("L3", v1, v2, v3))
        add_edge(("p4", v1, v2, v3, v4), ("L5", v1, v2, v3, v4, v5))
        add_edge(("p5", u2, u3, u4, u5, u6), ("L5", v1, v2, v3, v4, v5))

    np_ = len(pts)
    nl_ = len(lines)
    assert np_ == 819 and nl_ == 2457
    assert {len(a) for a in adj_p} == {9}
    assert {len(a) for a in adj_l} == {3}

    # Exact full-graph girth and diameter BFS across all 3,276 vertices.
    tot = np_ + nl_
    best_g = 999
    max_diam = 0
    for root in range(tot):
        dist = [-1] * tot
        par = [-1] * tot
        dist[root] = 0
        q = deque([root])
        while q:
            u = q.popleft()
            du = dist[u]
            if du > max_diam:
                max_diam = du
            nbrs = adj_p[u] if u < np_ else adj_l[u - np_]
            off = np_ if u < np_ else 0
            for x in nbrs:
                v = off + x
                if v == par[u]:
                    continue
                if dist[v] != -1:
                    c_len = du + dist[v] + 1
                    if c_len < best_g:
                        best_g = c_len
                else:
                    dist[v] = du + 1
                    par[v] = u
                    q.append(v)
    assert best_g == 12 and max_diam == 6

    # Exact GF(2) rank of the 819 x 2,457 parity-check matrix.
    pivots: dict[int, int] = {}
    for pi in range(np_):
        row_mask = 0
        for li in adj_p[pi]:
            row_mask |= 1 << li
        r = row_mask
        while r:
            msb = r.bit_length() - 1
            if msb in pivots:
                r ^= pivots[msb]
            else:
                pivots[msb] = r
                break
    gf2_rank = len(pivots)
    assert gf2_rank == 791

    # Extract fixed-point-free Z_13 automorphism and 63 x 189 quotient block-weight histogram.
    line_of_pair: dict[tuple[int, int], int] = {}
    collinear: list[set[int]] = [set() for _ in range(np_)]
    for li in range(nl_):
        a, b, c = adj_l[li]
        for x, y in ((a, b), (b, a), (a, c), (c, a), (b, c), (c, b)):
            line_of_pair[(x, y)] = li
            collinear[x].add(y)

    mid_pt: dict[tuple[int, int], int] = {}
    for c in range(np_):
        nbrs = list(collinear[c])
        for i in range(len(nbrs)):
            a = nbrs[i]
            for j in range(i + 1, len(nbrs)):
                b = nbrs[j]
                if b not in collinear[a]:
                    mid_pt[(a, b)] = c
                    mid_pt[(b, a)] = c

    def extend_aut(mp_p: dict[int, int], mp_l: dict[int, int]) -> tuple[list[int], list[int]] | None:
        inv_p = {v: k for k, v in mp_p.items()}
        inv_l = {v: k for k, v in mp_l.items()}
        known_pts = list(mp_p.keys())

        def add_pm(u: int, v: int) -> bool:
            if u in mp_p:
                return mp_p[u] == v
            if v in inv_p:
                return False
            mp_p[u] = v
            inv_p[v] = u
            known_pts.append(u)
            return True

        def add_lm(u: int, v: int) -> bool:
            if u in mp_l:
                return mp_l[u] == v
            if v in inv_l:
                return False
            mp_l[u] = v
            inv_l[v] = u
            return True

        def propagate() -> bool:
            p_idx = 0
            changed = True
            while changed or p_idx < len(known_pts):
                changed = False
                while p_idx < len(known_pts):
                    u = known_pts[p_idx]
                    vu = mp_p[u]
                    for i in range(p_idx):
                        w = known_pts[i]
                        vw = mp_p[w]
                        c1 = w in collinear[u]
                        c2 = vw in collinear[vu]
                        if c1 != c2:
                            return False
                        if c1:
                            if not add_lm(line_of_pair[(u, w)], line_of_pair[(vu, vw)]):
                                return False
                            changed = True
                        else:
                            m1 = mid_pt.get((u, w), -1)
                            m2 = mid_pt.get((vu, vw), -1)
                            if (m1 == -1) != (m2 == -1):
                                return False
                            if m1 != -1:
                                if not add_pm(m1, m2):
                                    return False
                                changed = True
                    p_idx += 1
                for li, img_l in list(mp_l.items()):
                    pts_l = adj_l[li]
                    unm = [x for x in pts_l if x not in mp_p]
                    mapped_imgs = [mp_p[x] for x in pts_l if x in mp_p]
                    for y in mapped_imgs:
                        if y not in adj_l[img_l]:
                            return False
                    if len(unm) == 1:
                        rem = [y for y in adj_l[img_l] if y not in mapped_imgs]
                        if len(rem) != 1 or not add_pm(unm[0], rem[0]):
                            return False
                        changed = True
                for pi, img_p in list(mp_p.items()):
                    lns_p = adj_p[pi]
                    unm = [x for x in lns_p if x not in mp_l]
                    mapped_imgs = [mp_l[x] for x in lns_p if x in mp_l]
                    for y in mapped_imgs:
                        if y not in adj_p[img_p]:
                            return False
                    if len(unm) == 1:
                        rem = [y for y in adj_p[img_p] if y not in mapped_imgs]
                        if len(rem) != 1 or not add_lm(unm[0], rem[0]):
                            return False
                        changed = True
            return True

        if not propagate():
            return None
        if len(mp_p) == np_ and len(mp_l) == nl_:
            return [mp_p[i] for i in range(np_)], [mp_l[i] for i in range(nl_)]

        best_kind = ""
        best_u = -1
        best_cands: list[int] | None = None
        for li, img_l in mp_l.items():
            unm = [x for x in adj_l[li] if x not in mp_p]
            if unm:
                cands = [y for y in adj_l[img_l] if y not in inv_p]
                if best_cands is None or len(cands) < len(best_cands):
                    best_kind, best_u, best_cands = "p", unm[0], cands
                    if len(cands) <= 2:
                        break
        if best_cands is None:
            for pi, img_p in mp_p.items():
                unm = [x for x in adj_p[pi] if x not in mp_l]
                if unm:
                    cands = [y for y in adj_p[img_p] if y not in inv_l]
                    if best_cands is None or len(cands) < len(best_cands):
                        best_kind, best_u, best_cands = "l", unm[0], cands
                        break
        assert best_cands is not None
        for cand in best_cands:
            mp_p2 = dict(mp_p)
            mp_l2 = dict(mp_l)
            if best_kind == "p":
                mp_p2[best_u] = cand
            else:
                mp_l2[best_u] = cand
            res = extend_aut(mp_p2, mp_l2)
            if res is not None:
                return res
        return None

    def act_u(g: tuple[int, ...]) -> tuple[list[int], list[int]]:
        perm_p = [-1] * np_
        perm_l = [-1] * nl_
        perm_p[pt_id[("inf",)]] = pt_id[("inf",)]
        perm_l[ln_id[("Linf",)]] = ln_id[("Linf",)]
        for u, v in rev_of.items():
            ug = mul_u(u, g)
            vg = rev_of[ug]
            _, u2, u3, u4, u5, u6 = u
            _, g2, g3, g4, g5, g6 = ug
            v1, v2, v3, v4, v5, _ = v
            w1, w2, w3, w4, w5, _ = vg
            perm_p[pt_id[("p5", u2, u3, u4, u5, u6)]] = pt_id[("p5", g2, g3, g4, g5, g6)]
            perm_p[pt_id[("p3", u4, u5, u6)]] = pt_id[("p3", g4, g5, g6)]
            perm_p[pt_id[("p1", u6)]] = pt_id[("p1", g6)]
            perm_l[ln_id[("L4", u3, u4, u5, u6)]] = ln_id[("L4", g3, g4, g5, g6)]
            perm_l[ln_id[("L2", u5, u6)]] = ln_id[("L2", g5, g6)]
            perm_l[ln_id[("L5", v1, v2, v3, v4, v5)]] = ln_id[("L5", w1, w2, w3, w4, w5)]
            perm_p[pt_id[("p4", v1, v2, v3, v4)]] = pt_id[("p4", w1, w2, w3, w4)]
            perm_l[ln_id[("L3", v1, v2, v3)]] = ln_id[("L3", w1, w2, w3)]
            perm_p[pt_id[("p2", v1, v2)]] = pt_id[("p2", w1, w2)]
            perm_l[ln_id[("L1", v1)]] = ln_id[("L1", w1)]
        return perm_p, perm_l

    def compose(a: tuple[list[int], list[int]], b: tuple[list[int], list[int]]) -> tuple[list[int], list[int]]:
        ap, al = a
        bp, bl = b
        return [ap[bp[i]] for i in range(np_)], [al[bl[i]] for i in range(nl_)]

    def perm_order(p: list[int]) -> int:
        vis = [False] * len(p)
        ord_ = 1
        for i in range(len(p)):
            if not vis[i]:
                c = 0
                cur = i
                while not vis[cur]:
                    vis[cur] = True
                    cur = p[cur]
                    c += 1
                ord_ = math.lcm(ord_, c)
        return ord_

    def perm_pow(a: tuple[list[int], list[int]], e: int) -> tuple[list[int], list[int]]:
        rp, rl = list(range(np_)), list(range(nl_))
        bp, bl = a
        while e > 0:
            if e & 1:
                rp, rl = compose((rp, rl), (bp, bl))
            bp, bl = compose((bp, bl), (bp, bl))
            e >>= 1
        return rp, rl

    p_inf = pt_id[("inf",)]
    l_inf = ln_id[("Linf",)]
    p_opp = pt_id[("p5", 0, 0, 0, 0, 0)]
    l_opp = ln_id[("L5", 0, 0, 0, 0, 0)]
    w_aut = extend_aut(
        {
            p_inf: p_opp,
            p_opp: p_inf,
            pt_id[("p1", 0)]: pt_id[("p4", 0, 0, 0, 0)],
            pt_id[("p4", 0, 0, 0, 0)]: pt_id[("p1", 0)],
            pt_id[("p3", 0, 0, 0)]: pt_id[("p2", 0, 0)],
            pt_id[("p2", 0, 0)]: pt_id[("p3", 0, 0, 0)],
        },
        {
            l_inf: l_opp,
            l_opp: l_inf,
            ln_id[("L2", 0, 0)]: ln_id[("L3", 0, 0, 0)],
            ln_id[("L3", 0, 0, 0)]: ln_id[("L2", 0, 0)],
            ln_id[("L4", 0, 0, 0, 0)]: ln_id[("L1", 0)],
            ln_id[("L1", 0)]: ln_id[("L4", 0, 0, 0, 0)],
        },
    )
    assert w_aut is not None
    wp, wl = w_aut
    for pi in range(np_):
        assert {wl[li] for li in adj_p[pi]} == set(adj_p[wp[pi]])

    rng_aut = random.Random(2026)
    u_gens = [
        act_u(
            (
                rng_aut.randrange(8),
                rng_aut.randrange(2),
                rng_aut.randrange(8),
                rng_aut.randrange(2),
                rng_aut.randrange(8),
                rng_aut.randrange(2),
            )
        )
        for _ in range(12)
    ]
    tau13: tuple[list[int], list[int]] | None = None
    cur = w_aut
    for step in range(400):
        cur = compose(cur, u_gens[rng_aut.randrange(len(u_gens))])
        if step % 2 == 0:
            cur = compose(cur, w_aut)
        o = perm_order(cur[0])
        if o % 13 == 0:
            tau13 = perm_pow(cur, o // 13)
            break
    assert tau13 is not None and perm_order(tau13[0]) == 13

    def get_orbits(perm: list[int]) -> tuple[list[list[int]], dict[int, tuple[int, int]]]:
        vis = [False] * len(perm)
        orbs: list[list[int]] = []
        pos: dict[int, tuple[int, int]] = {}
        for i in range(len(perm)):
            if not vis[i]:
                orb: list[int] = []
                cur_v = i
                while not vis[cur_v]:
                    vis[cur_v] = True
                    pos[cur_v] = (len(orbs), len(orb))
                    orb.append(cur_v)
                    cur_v = perm[cur_v]
                orbs.append(orb)
        return orbs, pos

    p_orbs, _ = get_orbits(tau13[0])
    _, l_pos = get_orbits(tau13[1])
    assert len(p_orbs) == 63 and all(len(o) == 13 for o in p_orbs)
    assert len({c for c, _ in l_pos.values()}) == 189

    counts = [[0] * 189 for _ in range(63)]
    for r in range(63):
        rep_p = p_orbs[r][0]
        for li in adj_p[rep_p]:
            c, _ = l_pos[li]
            counts[r][c] += 1
    hist: dict[int, int] = {}
    for r in range(63):
        for c in range(189):
            w = counts[r][c]
            hist[w] = hist.get(w, 0) + 1
    assert hist == {0: 11346, 1: 555, 2: 6}, f"Unexpected Z_13 histogram: {hist}"

    elapsed = round(time.perf_counter() - t0, 2)
    print(
        f"  [GH(2,8)] VERIFIED: 819x2457 (deg 9,3) | full-BFS girth={best_g}, diam={max_diam} | "
        f"GF(2) rank={gf2_rank}/819 (rate={(nl_ - gf2_rank) / nl_:.4f}) | "
        f"Z_13 63x189 hist={hist} | {elapsed:.2f}s"
    )
    return {
        "checks": np_,
        "variables": nl_,
        "check_degree": 9,
        "variable_degree": 3,
        "girth": best_g,
        "diameter": max_diam,
        "gf2_rank": gf2_rank,
        "gf2_rate": round((nl_ - gf2_rank) / nl_, 4),
        "effective_N": np_ // 3,
        "z13_point_orbits": 63,
        "z13_line_orbits": 189,
        "z13_block_weight_histogram": {str(k): v for k, v in sorted(hist.items())},
        "weight_2_circulants": hist.get(2, 0),
        "elapsed_s": elapsed,
    }


def main() -> int:
    run_verification()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
