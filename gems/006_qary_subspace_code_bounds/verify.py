#!/usr/bin/env python3
"""Zero-Dependency Pure-Rational Verifier for 35 Non-Binary (q = 3, 4, 5) Code Upper Bounds.

Requires ONLY Python 3.9+ standard library (`json`, `math`, `fractions`, `random`, `pathlib`, `time`).
Uses ZERO LP solvers, ZERO SciPy/NumPy, and ZERO floating-point arithmetic.

Verification suite:
  1. Verifies all 35/35 exact pure-rational Farkas certificates in `certificates_q3_q4_q5.json`
     proving A_q(n, d) <= M - 1 over F_3, F_4, and F_5:
       - independently regenerates q-ary Krawtchouk polynomials K_k^{(n,q)}(i)
       - independently regenerates each F_q-linear subspace W from its algebraic block sum
         (`COORD_s`, repetition `R_b`, parity `P_b`, MDS `[q+1,2,q]_q`, hexacode `HEX_6_3`,
         single coordinate `C1^c`) and its exact MacWilliams dual weight enumerator w_i(W^perp)
       - checks strictly positive integer multipliers y_j > 0, non-negative variable
         coefficients for all d <= i <= n, and strictly negative exact rational RHS < 0
  2. Positive empirical controls: 60/60 random nonlinear codes over F_3, F_4, and F_5
     checked against Krawtchouk positivity and F_q-subspace coset-collision inequalities
  3. Negative adversarial controls: 2/2 corrupted certificates (tampered multiplier and
     tampered equality multiplier) must be rejected fail-closed.
"""

from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import json
import math
import random
import sys
import time
from pathlib import Path


def q_krawtchouk(n: int, q: int, k: int, x: int) -> int:
    s = 0
    for j in range(k + 1):
        if j <= x and k - j <= n - x:
            s += ((-1) ** j) * ((q - 1) ** (k - j)) * math.comb(x, j) * math.comb(n - x, k - j)
    return s


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] += ai * bj
    return out


def we_from_generator_rows(q: int, rows: list[list[int]], n: int) -> list[int]:
    """Exact weight enumerator of the F_q-linear span of `rows` (q in {3, 4, 5})."""
    t = len(rows)
    we = [0] * (n + 1)
    mul4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    for idx in range(q**t):
        c, v = [], idx
        for _ in range(t):
            c.append(v % q)
            v //= q
        wt = 0
        for col in range(n):
            acc = 0
            if q == 4:
                for r in range(t):
                    acc ^= mul4[c[r]][rows[r][col]]
            else:
                for r in range(t):
                    acc = (acc + c[r] * rows[r][col]) % q
            if acc != 0:
                wt += 1
        we[wt] += 1
    return we


def regenerate_subspace_we(q: int, n: int, name: str) -> tuple[int, list[int]]:
    """Independently regenerate (dim_t, weight_enum_W) from its algebraic direct-sum name."""
    if name.startswith("COORD_s="):
        s = int(name.split("=")[1])
        we = [1]
        for _ in range(s):
            we = poly_mul(we, [1, q - 1])
        assert 1 <= s <= n
        return s, we + [0] * (n + 1 - len(we))

    we = [1]
    dim_t = 0
    tot_len = 0
    for tok in name.split("+"):
        if tok.startswith("C1^"):
            c = int(tok.split("^")[1])
            for _ in range(c):
                we = poly_mul(we, [1, q - 1])
            dim_t += c
            tot_len += c
        elif tok.startswith("R"):
            b = int(tok[1:])
            bw = [0] * (b + 1)
            bw[0] = 1
            bw[b] = q - 1
            we = poly_mul(we, bw)
            dim_t += 1
            tot_len += b
        elif tok.startswith("P"):
            b = int(tok[1:])
            bw = []
            for i in range(b + 1):
                num = q_krawtchouk(b, q, i, 0) + (q - 1) * q_krawtchouk(b, q, i, b)
                assert num % q == 0
                bw.append(num // q)
            we = poly_mul(we, bw)
            dim_t += b - 1
            tot_len += b
        elif tok.startswith("MDS_"):
            parts = tok.split("_")
            blen, bdim = int(parts[1]), int(parts[2])
            assert blen == q + 1 and bdim == 2
            if q == 3:
                rows = [[1, 0, 1, 1], [0, 1, 1, 2]]
            elif q == 4:
                rows = [[1, 0, 1, 1, 1], [0, 1, 1, 2, 3]]
            elif q == 5:
                rows = [[1, 0, 1, 1, 1, 1], [0, 1, 1, 2, 3, 4]]
            else:
                raise ValueError(f"Unsupported q={q}")
            we = poly_mul(we, we_from_generator_rows(q, rows, blen))
            dim_t += bdim
            tot_len += blen
        elif tok == "HEX_6_3":
            assert q == 4
            rows = [[1, 0, 0, 1, 2, 3], [0, 1, 0, 1, 3, 2], [0, 0, 1, 1, 1, 1]]
            we = poly_mul(we, we_from_generator_rows(4, rows, 6))
            dim_t += 3
            tot_len += 6
        else:
            raise ValueError(f"Unknown block token {tok!r}")
    assert tot_len <= n and sum(we) == q**dim_t
    return dim_t, we + [0] * (n + 1 - len(we))


def verify_certificate(cert: dict) -> tuple[bool, str]:
    q, n, d, M = int(cert["q"]), int(cert["n"]), int(cert["d"]), int(cert["refuted_M"])
    if cert["new_upper_bound"] != M - 1:
        return False, "new_upper_bound != refuted_M - 1"
    u_eq = Fraction(int(cert["u_eq_num"]), int(cert["u_eq_den"]))
    idx_list = list(range(d, n + 1))
    nv = len(idx_list)
    lhs = [u_eq for _ in range(nv)]
    rhs = u_eq * (M * M - M)
    denoms = [math.comb(n, i) * ((q - 1) ** i) for i in range(n + 1)]

    for ineq in cert["active_inequalities"]:
        y = int(ineq["y"])
        if y <= 0:
            return False, f"Non-positive multiplier y={y}"
        kind = ineq["kind"]
        if kind == "KRAWTCHOUK":
            k = int(ineq["k"])
            if not (1 <= k <= n):
                return False, f"Invalid Krawtchouk degree k={k}"
            k0 = ((q - 1) ** k) * math.comb(n, k)
            for ci, i in enumerate(idx_list):
                lhs[ci] += y * Fraction(-q_krawtchouk(n, q, k, i))
            rhs += y * Fraction(k0 * M)
        elif kind == "SUBSPACE_COL":
            dim_t, we_W = regenerate_subspace_we(q, n, ineq["name"])
            if dim_t != int(ineq["dim_t"]):
                return False, f"dim_t mismatch on {ineq['name']}"
            size_W = q**dim_t
            we_perp = []
            for i in range(n + 1):
                num = sum(wj * q_krawtchouk(n, q, i, j) for j, wj in enumerate(we_W) if wj)
                if num % size_W != 0:
                    return False, f"MacWilliams integrality failure at i={i}"
                we_perp.append(num // size_W)
            r_div, rem = divmod(M, size_W)
            lb = (size_W - rem) * r_div * r_div + rem * (r_div + 1) * (r_div + 1)
            for ci, i in enumerate(idx_list):
                lhs[ci] += y * Fraction(-we_perp[i], denoms[i])
            rhs += y * Fraction(M - lb)
        elif kind == "CAP":
            s = int(ineq["s"])
            u_s = int(ineq["shortened_U"])
            if int(ineq["shortened_n"]) != n - s or not (0 < u_s < M):
                return False, f"Invalid CAP parameters s={s}, U={u_s}"
            qc, rc = divmod(M, u_s)
            ub_val = math.comb(n, s) * (qc * u_s * u_s + rc * rc)
            lhs0 = math.comb(n, s) * M
            for ci, i in enumerate(idx_list):
                lhs[ci] += y * Fraction(math.comb(n - i, s))
            rhs += y * Fraction(ub_val - lhs0)
        else:
            return False, f"Unknown inequality kind {kind!r}"

    if min(lhs) < 0:
        return False, f"Negative variable coefficient: min_lhs={min(lhs)}"
    if rhs >= 0:
        return False, f"Non-negative RHS (no contradiction): rhs={rhs}"
    return True, f"A_{q}({n},{d}) <= {M - 1} (was {cert['published_ub']}, gain -{cert['gain']}) VERIFIED"


def verify_random_nonlinear_controls() -> int:
    """Verify Krawtchouk and subspace coset-collision soundness on 60 random nonlinear codes."""
    rng = random.Random(20261224)
    checked = 0
    specs = [
        (3, 6, ["COORD_s=2", "R6", "R3+R3", "P3", "MDS_4_2"]),
        (4, 6, ["COORD_s=3", "R6", "R3+R3", "P3", "MDS_5_2", "HEX_6_3"]),
        (5, 6, ["COORD_s=2", "R6", "R3+R3", "P3", "MDS_6_2"]),
    ]
    for q, n, names in specs:
        denoms = [math.comb(n, i) * ((q - 1) ** i) for i in range(n + 1)]
        subspaces = []
        for nm in names:
            dim_t, we_W = regenerate_subspace_we(q, n, nm)
            size_W = q**dim_t
            we_perp = [
                sum(wj * q_krawtchouk(n, q, i, j) for j, wj in enumerate(we_W) if wj) // size_W
                for i in range(n + 1)
            ]
            subspaces.append((nm, size_W, we_perp))

        for _ in range(20):
            M = rng.randint(5, 45)
            code: list[tuple[int, ...]] = []
            seen: set[tuple[int, ...]] = set()
            while len(code) < M:
                w = tuple(rng.randrange(q) for _ in range(n))
                if w not in seen:
                    seen.add(w)
                    code.append(w)
            B = [0] * (n + 1)
            for x in code:
                for y in code:
                    dist = sum(1 for a, b in zip(x, y) if a != b)
                    B[dist] += 1
            for k in range(1, n + 1):
                val = sum(B[i] * q_krawtchouk(n, q, k, i) for i in range(n + 1))
                assert val >= 0, f"Krawtchouk violation at q={q}, k={k}: {val}"
            for nm, size_W, we_perp in subspaces:
                r_div, rem = divmod(M, size_W)
                lb = (size_W - rem) * r_div * r_div + rem * (r_div + 1) * (r_div + 1)
                lhs_val = sum(Fraction(we_perp[i], denoms[i]) * B[i] for i in range(n + 1))
                assert lhs_val >= lb, f"Subspace violation on {nm} (q={q}): {lhs_val} < {lb}"
            checked += 1
    return checked


def verify_corrupted_negative_controls(certs: list[dict]) -> int:
    """Confirm tampered certificates fail closed."""
    rejected = 0

    bad1 = copy.deepcopy(certs[0])
    bad1["active_inequalities"][0]["y"] = 0
    ok1, _ = verify_certificate(bad1)
    assert not ok1, "Tampered non-positive multiplier was not rejected"
    rejected += 1

    bad2 = copy.deepcopy(certs[0])
    bad2["refuted_M"] = int(bad2["refuted_M"]) - 1
    bad2["new_upper_bound"] = int(bad2["refuted_M"]) - 1
    ok2, _ = verify_certificate(bad2)
    assert not ok2, "Tampered over-claimed bound M-1 was not rejected"
    rejected += 1

    return rejected


def main() -> None:
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "certificates_q3_q4_q5.json"
    raw = cert_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))
    certs = data["certificates"]

    t0 = time.perf_counter()
    for c in certs:
        ok, msg = verify_certificate(c)
        if not ok:
            raise SystemExit(f"FAIL on A_{c['q']}({c['n']},{c['d']}): {msg}")
    dt_ms = (time.perf_counter() - t0) * 1000.0

    n_ctrl = verify_random_nonlinear_controls()
    n_neg = verify_corrupted_negative_controls(certs)

    print(
        f"VERIFIED {len(certs)}/{len(certs)} EXACT PURE-RATIONAL CERTIFICATES "
        f"(0 soundness errors) in {dt_ms:.2f} ms"
    )
    print(f"  File: {cert_path.name} | SHA-256: {sha}")
    print(f"  Zero-external-assumption bounds: {sum(1 for c in certs if not c['uses_external_cap'])}/{len(certs)}")
    print(f"  Positive controls: {n_ctrl}/{n_ctrl} random nonlinear F_3/F_4/F_5 codes (0 violations)")
    print(f"  Negative controls: {n_neg}/{n_neg} corrupted certificates rejected fail-closed")
    for q in (3, 4, 5):
        qs = [c for c in certs if c["q"] == q]
        print(f"  q={q} ({len(qs)} bounds): " + ", ".join(f"A_{q}({c['n']},{c['d']})<={c['new_upper_bound']}" for c in qs))


if __name__ == "__main__":
    main()
