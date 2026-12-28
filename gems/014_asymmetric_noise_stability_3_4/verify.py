"""Zero-trust exact rational + rigorous interval verifier for Unconditional Asymmetric alpha = 3/4 Noise Stability.

Verifies `certificates.json` and `AlphaStability34.lean` from scratch with zero flags (`python3 -I -O` safe):
  1. Exact `Fraction` stitching of all 25 rational tiles covering 100% of [0, 1].
  2. Regime 1 (exact `Fraction` degree-12 Bernstein + `mpmath.iv` dps=30):
       - 2A: Local RHC (delta = 27/100) on (0, 93/200] via exact D''([0, 1/200]) > 0 + adaptive mean-value enclosure.
       - 2B: Very-low nonlocal AM-GM on (0, 2/25] via exact (s-1)^4-factored degree-12 Bernstein + `mpmath.iv`.
       - 2C: All 4 LP rows covering [2/25, 93/200] via exact degree-12 Bernstein + `mpmath.iv` Delta(rho) > 0.
  3. All 19 Proposition 1 bands:
       - 3A & 3B: Exact `Fraction` Gate + Chebyshev profile normalization B(0)=1, B(+-1)=0.
       - 3C: Rigorous continuous-p exhaustive (h-1)-bit monotone base verification (20 / 168 / 7,581 functions)
             across 100% of [p_lo, p_hi] via outward-rounded IEEE-754 interval arithmetic (`G_quad`, `G_mid`, `G_asym`)
             and p^(3/4)-factored `mpmath.iv` on (0, 1/250] (`R3b_1`).
       - 3D: Rigorous 2D outward-rounded IEEE-754 interval proof of closure (B/(1-m^2) > 0, 1 - k*C > 0, Q_clos > 0)
             across 100% of [-1, 1] x [0, b_h(m)] at both coupled endpoints via Chebyshev truncated-series Taylor shifts.
       - 3E: Rigorous domain-wide outward-rounded IEEE-754 interval proof of the pointwise pair inequality across
             100% of 0 <= u < v <= 1 and [p_lo, p_hi] (3-chart divided-difference D3 centered-form enclosure with exact
             dyadic overlaps b <= 25/32, l,a <= 5/8 on all 18 F_{1/2} bands; exact analytic concavity in b = (1-u)^(1/4)
             plus 2-chart cancellation-free enclosure on (0, 1/250] for R3b_1) + interval k(p) & coupled sqrt(kappa(p)) chord.
       - 3F: Rigorous 2D adaptive (p, z) outward-rounded IEEE-754 interval proof of DC(3/4) (theta1 > 0, theta2 > 0,
             E'' > 0 on both double-contact neighborhoods, E > 0 on smooth exterior regions t, u=sqrt(t), w=(1-t)^(1/4))
             across 100% of [p_lo, p_hi] x [0, 1] on all 18 transfer bands.
  4. Negative-control self-test, `AlphaStability34.lean` SHA-256 parity & hygiene, and `MANIFEST.sha256` digests.
"""
from __future__ import annotations

import hashlib
import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath as mp
import numpy as np

CERT_DIR = Path(__file__).resolve().parent
CERT_PATH = CERT_DIR / "certificates.json"
ALPHA = 0.75
ALPHA_F = Fraction(3, 4)

COMB = [[math.comb(n, k) for k in range(n + 1)] for n in range(22)]


def require(cond: bool, msg: str) -> None:
    """Fail-closed check retained under `python3 -I -O`."""
    if not cond:
        raise RuntimeError(msg)


def parse_frac(s: str) -> Fraction:
    return Fraction(str(s).strip())


def frac_mp_iv(f: Fraction):
    return mp.iv.mpf(f.numerator) / mp.iv.mpf(f.denominator)


# ---------------------------------------------------------------------------
# RIGOROUS VECTORIZED IEEE-754 OUTWARD-ROUNDED INTERVAL ARITHMETIC (float64)
# Only uses IEEE-754 correctly-rounded operations {+, -, *, /, sqrt} (<= 0.5 ULP),
# padded outward by 1 ULP via np.nextafter so every finite output strictly encloses
# the true real result.
# ---------------------------------------------------------------------------
def _dn(x: np.ndarray) -> np.ndarray:
    return np.nextafter(x, -np.inf)


def _up(x: np.ndarray) -> np.ndarray:
    return np.nextafter(x, np.inf)


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Any, hi: Any = None):
        self.lo = np.asarray(lo, dtype=np.float64)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=np.float64)

    @staticmethod
    def from_frac(f: Fraction) -> "IV":
        v = float(f)
        if Fraction(v) == f:
            return IV(np.float64(v), np.float64(v))
        lo = math.nextafter(v, -math.inf) if Fraction(v) > f else v
        hi = math.nextafter(v, math.inf) if Fraction(v) < f else v
        return IV(np.float64(lo), np.float64(hi))

    def __add__(self, o: Any) -> "IV":
        if not isinstance(o, IV):
            if not isinstance(o, (int, float, np.number, np.ndarray)):
                return NotImplemented
            o = IV(o)
        return IV(_dn(self.lo + o.lo), _up(self.hi + o.hi))

    def __radd__(self, o: Any) -> "IV":
        return IV(o) + self

    def __sub__(self, o: Any) -> "IV":
        if not isinstance(o, IV):
            if not isinstance(o, (int, float, np.number, np.ndarray)):
                return NotImplemented
            o = IV(o)
        return IV(_dn(self.lo - o.hi), _up(self.hi - o.lo))

    def __rsub__(self, o: Any) -> "IV":
        return IV(o) - self

    def __neg__(self) -> "IV":
        return IV(-self.hi, -self.lo)

    def __mul__(self, o: Any) -> "IV":
        if not isinstance(o, IV):
            if not isinstance(o, (int, float, np.number, np.ndarray)):
                return NotImplemented
            o = IV(o)
        p1, p2, p3, p4 = self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return IV(_dn(lo), _up(hi))

    def __rmul__(self, o: Any) -> "IV":
        return IV(o) * self

    def __truediv__(self, o: Any) -> "IV":
        if not isinstance(o, IV):
            if not isinstance(o, (int, float, np.number, np.ndarray)):
                return NotImplemented
            o = IV(o)
        require(not bool(np.any((o.lo <= 0.0) & (o.hi >= 0.0))), "Interval division straddling zero")
        inv = IV(_dn(1.0 / o.hi), _up(1.0 / o.lo))
        return self * inv

    def sq(self) -> "IV":
        p1, p2 = self.lo * self.lo, self.hi * self.hi
        lo = np.where((self.lo <= 0.0) & (self.hi >= 0.0), 0.0, _dn(np.minimum(p1, p2)))
        return IV(lo, _up(np.maximum(p1, p2)))

    def sqrt(self) -> "IV":
        require(not bool(np.any(self.lo < 0.0)), "Interval sqrt of negative operand")
        lo = np.where(self.lo == 0.0, 0.0, _dn(np.sqrt(self.lo)))
        hi = np.where(self.hi == 0.0, 0.0, _up(np.sqrt(self.hi)))
        return IV(lo, hi)

    def pow34(self) -> "IV":
        q = self.sqrt().sqrt()
        return q.sq() * q

    def pow_m14(self) -> "IV":
        return IV(1.0) / self.sqrt().sqrt()

    def pow_m54(self) -> "IV":
        return IV(1.0) / (self * self.sqrt().sqrt())

    def pow_int(self, n: int) -> "IV":
        if n == 0:
            return IV(np.ones_like(self.lo), np.ones_like(self.hi))
        res = self
        for _ in range(n - 1):
            res = res * self
        return res

    def scale_int(self, k: int) -> "IV":
        if k >= 0:
            return IV(_dn(self.lo * k), _up(self.hi * k))
        return IV(_dn(self.hi * k), _up(self.lo * k))

    def abs_hi(self) -> np.ndarray:
        return np.maximum(np.abs(self.lo), np.abs(self.hi))


# Exact rational kernel constants as outward-rounded IV
C_131_100 = IV.from_frac(Fraction(131, 100))
C_M7_20 = IV.from_frac(Fraction(-7, 20))
C_31_50 = IV.from_frac(Fraction(31, 50))
C_259_200 = IV.from_frac(Fraction(259, 200))
C_M3_20 = IV.from_frac(Fraction(-3, 20))
C_3_2 = IV.from_frac(Fraction(3, 2))
C_M4_5 = IV.from_frac(Fraction(-4, 5))
C_3_5 = IV.from_frac(Fraction(3, 5))
C_1_2 = IV(0.5)
C_3_4 = IV(0.75)


# ---------------------------------------------------------------------------
# EXACT POLYNOMIAL / BERNSTEIN ARITHMETIC (PURE PYTHON FRACTION - ZERO FLOATS)
# ---------------------------------------------------------------------------
def poly_regime1_s12(a: Fraction, b: Fraction, nu: Fraction, e2: Fraction, C_eps: Fraction, eps: int) -> list[Fraction]:
    lin = nu - b * eps - ALPHA_F
    c = [Fraction(0)] * 13
    c[0] = e2
    c[4] = a - lin - e2 + C_eps - 1
    c[7] = Fraction(1)
    c[8] = -2 * a + lin
    c[12] = a
    return c


def bernstein_coeffs_exact(coeffs: list[Fraction], x0: Fraction, x1: Fraction) -> list[Fraction]:
    d = len(coeffs) - 1
    L = x1 - x0
    q = [Fraction(0)] * (d + 1)
    for k, ck in enumerate(coeffs):
        if ck == 0:
            continue
        for j in range(k + 1):
            q[j] += ck * math.comb(k, j) * (x0 ** (k - j)) * (L ** j)
    bern = [Fraction(0)] * (d + 1)
    for i in range(d + 1):
        s = Fraction(0)
        for j in range(i + 1):
            s += q[j] * Fraction(math.comb(i, j), math.comb(d, j))
        bern[i] = s
    return bern


def eval_cheb_poly_exact(m: Fraction, numerators: list[int], denom: int) -> Fraction:
    deg = len(numerators)
    T = [Fraction(1), m]
    T0 = [Fraction(1), Fraction(0)]
    for k in range(2, deg + 1):
        T.append(2 * m * T[-1] - T[-2])
        T0.append(-T0[-2])
    inner = Fraction(1)
    for k in range(1, deg + 1):
        inner += Fraction(numerators[k - 1], denom) * (T[k] - T0[k])
    return (1 - m * m) * inner


# ---------------------------------------------------------------------------
# KERNEL EVALUATORS (FLOAT64 FOR PAIR GRID + RIGOROUS IV FOR BASE/DC)
# ---------------------------------------------------------------------------
def F_half(t: np.ndarray) -> np.ndarray:
    t = np.clip(np.asarray(t, dtype=np.float64), 0.0, 1.0)
    return np.where(
        t <= 0.5,
        np.sqrt(t) - t / (1.0 + np.sqrt(1.0 - t)),
        np.sqrt(1.0 - t) - (1.0 - t) / (1.0 + np.sqrt(t)),
    )


def get_kernel_fn(name: str):
    if name == "G_quad":
        def fn(t):
            t = np.clip(np.asarray(t, dtype=np.float64), 0.0, 1.0)
            F = F_half(t)
            L = 1.31 - 0.35 * F + 0.62 * F * F
            return F * (2.0 * t + F * L) / (1.0 + F * L)
        return fn
    if name == "G_mid":
        def fn(t):
            t = np.clip(np.asarray(t, dtype=np.float64), 0.0, 1.0)
            F = F_half(t)
            L = 1.295 - 0.15 * F
            return F * (2.0 * t + F * L) / (1.0 + F * L)
        return fn
    if name == "G_asym":
        def fn(t):
            t = np.clip(np.asarray(t, dtype=np.float64), 0.0, 1.0)
            F = F_half(t)
            L = 1.5 - 0.8 * F + 0.6 * F * F
            return F * (2.0 * t + 0.5 * t * (1.0 - t) + F * L) / (1.0 + F * L)
        return fn
    if name == "G_bare75":
        def fn(t):
            t = np.clip(np.asarray(t, dtype=np.float64), 0.0, 1.0)
            t_safe = np.minimum(t, 0.5)
            return np.where(t < 1e-3, np.expm1(ALPHA * np.log1p(-t_safe)) + t_safe, (1.0 - t) ** ALPHA - (1.0 - t))
        return fn
    raise ValueError(f"Unknown kernel: {name}")


def F_half_iv(t: IV) -> IV:
    """Outward-rounded IV enclosure of F_half(t) = sqrt(t) + sqrt(1-t) - 1 on [0, 1]."""
    one_m_t = IV(np.maximum(0.0, (IV(1.0) - t).lo), np.minimum(1.0, (IV(1.0) - t).hi))
    t_c = IV(np.maximum(0.0, t.lo), np.minimum(1.0, t.hi))
    F = t_c.sqrt() + one_m_t.sqrt() - IV(1.0)
    return IV(np.maximum(0.0, F.lo), F.hi)


def G_val_iv(kname: str, t: IV) -> IV:
    """Outward-rounded IV enclosure of G(t) for F_half kernels (pure {+,-,*,/,sqrt})."""
    F = F_half_iv(t)
    if kname == "G_quad":
        L = C_131_100 + C_M7_20 * F + C_31_50 * F.sq()
        FL = F * L
        return F * (IV(2.0) * t + FL) / (IV(1.0) + FL)
    if kname == "G_mid":
        L = C_259_200 + C_M3_20 * F
        FL = F * L
        return F * (IV(2.0) * t + FL) / (IV(1.0) + FL)
    if kname == "G_asym":
        L = C_3_2 + C_M4_5 * F + C_3_5 * F.sq()
        FL = F * L
        return F * (IV(2.0) * t + C_1_2 * t * (IV(1.0) - t) + FL) / (IV(1.0) + FL)
    raise ValueError(f"G_val_iv unsupported for {kname}")


def gen_monotone_masks(n: int) -> list[int]:
    if n == 0:
        return [0, 1]
    prev = gen_monotone_masks(n - 1)
    shift = 1 << (n - 1)
    return [m0 | (m1 << shift) for m0 in prev for m1 in prev if (m0 & m1) == m0]


def bh_segments_exact(h: int) -> list[tuple[Fraction, Fraction, Fraction, Fraction]]:
    xs, ys = [Fraction(-1)], [Fraction(0)]
    cx, cy = 0, 0
    scale = Fraction(1, 1 << (h - 1))
    for j in range(h + 1):
        c = math.comb(h, j)
        cx += c
        cy += c * (h - 2 * j)
        xs.append(Fraction(-1) + scale * cx)
        ys.append(scale * cy / h)
    return [(xs[i], xs[i + 1], ys[i], ys[i + 1]) for i in range(len(xs) - 1)]


# ---------------------------------------------------------------------------
# 1. VERIFY EXACT STITCHING OF [0, 1]
# ---------------------------------------------------------------------------
def verify_stitching(cert: dict[str, Any]) -> None:
    print("[1/4] Exact rational stitching of [0, 1]...")
    tiles: list[tuple[str, Fraction, Fraction, bool, bool]] = []
    vl = cert["regime1_very_low"]
    tiles.append(("R1_very_low", parse_frac(vl["rho_lo"]), parse_frac(vl["rho_hi"]), True, True))
    for i, r in enumerate(cert["regime1_lp_rows"]):
        tiles.append((f"R1_LP_{i+1}", parse_frac(r["rho_lo"]), parse_frac(r["rho_hi"]), True, True))
    for b in cert["prop1_bands"]:
        hi = parse_frac(b["rho_hi"])
        tiles.append((b["band_id"], parse_frac(b["rho_lo"]), hi, True, hi < 1))
    tiles.append(("Endpoint_rho1", Fraction(1), Fraction(1), True, True))

    tiles.sort(key=lambda t: (t[1], -t[2]))
    cur = Fraction(0)
    cur_closed = False
    for name, lo, hi, lc, rc in tiles:
        require(
            not (lo > cur or (lo == cur and not (lc or cur_closed))),
            f"GAP detected before {name}: frontier={cur} (closed={cur_closed}), next={lo} (lc={lc})",
        )
        if hi > cur or (hi == cur and rc and not cur_closed):
            cur = hi
            cur_closed = rc
    require(cur == Fraction(1) and cur_closed, f"Incomplete cover: reached {cur} (closed={cur_closed})")
    print(f"  PASS: {len(tiles)} rational tiles cover 100% of [0, 1] with zero gaps (exact Fraction arithmetic).")


# ---------------------------------------------------------------------------
# 2. VERIFY REGIME 1 (LOCAL RHC + VERY-LOW AM-GM + EXACT DEGREE-12 BERNSTEIN + DELTA)
# ---------------------------------------------------------------------------
def verify_regime1(cert: dict[str, Any]) -> None:
    print("[2/4] Regime 1 exact degree-12 Bernstein + mpmath.iv (dps=30) interval verification...")
    mp.iv.dps = 30
    S_HI = Fraction(119, 100)
    require(S_HI ** 4 > 2, "119/100 must strictly exceed 2^(1/4)")

    d_iv = mp.iv.mpf(27) / 100
    a_iv = mp.iv.mpf(3) / 4
    c1_iv = 1 - 2 * d_iv

    # 2A-i: Rigorous mpmath.iv proof on (0, 1/200] via exact 2nd derivative D''([0, 1/200]) > 0.
    # Since D(r) is even with D(0) = D'(0) = 0, D(r)/r^2 >= (1/2) * inf_{[0, 1/200]} D''(t).
    def D_local_d2_iv(r):
        def ja(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2])
        def jm(x, y): return (x[0] * y[0], x[1] * y[0] + x[0] * y[1], x[2] * y[0] + 2 * x[1] * y[1] + x[0] * y[2])
        def jd(x, y):
            inv0 = 1 / y[0]
            inv1 = -y[1] * (inv0 ** 2)
            inv2 = (2 * (y[1] ** 2) * inv0 - y[2]) * (inv0 ** 2)
            return jm(x, (inv0, inv1, inv2))
        def jlog(x):
            return (mp.iv.log(x[0]), x[1] / x[0], (x[2] * x[0] - x[1] ** 2) / (x[0] ** 2))
        def jexp(x):
            e0 = mp.iv.exp(x[0])
            return (e0, e0 * x[1], e0 * (x[2] + x[1] ** 2))
        def jpow(base, exp_j):
            return jexp(jm(exp_j, jlog(base)))

        z0 = mp.iv.mpf(0)
        j_beta = (1 - (r ** 2) / 4, -r / 2, mp.iv.mpf("-0.5"))
        j_e = jd((a_iv, z0, z0), j_beta)
        j_d = (d_iv, z0, z0)
        j_c1 = (c1_iv, z0, z0)

        def term(sgn: int):
            jq = ((1 + sgn * r) / 2, mp.iv.mpf(sgn) / 2, z0)
            return jpow(ja(j_d, jm(j_c1, jpow(jq, j_beta))), j_e)

        L_d2 = (term(1)[2] + term(-1)[2]) / 2
        pb, p = (1 + r) / 2, (1 - r) / 2
        M_d2 = a_iv * (a_iv - 1) / 8 * (pb ** (a_iv - 2) + p ** (a_iv - 2))
        return L_d2 - M_d2

    min_d2_zero = float("inf")
    for j in range(16):
        r_box = mp.iv.mpf([mp.mpf(j) / 3200, mp.mpf(j + 1) / 3200])
        min_d2_zero = min(min_d2_zero, float(D_local_d2_iv(r_box).a))
    c2_lb = min_d2_zero / 2.0
    require(c2_lb > 0.0019, f"Local RHC near-zero D''([0, 1/200]) lower bound failed: {c2_lb}")

    # 2A-ii: Rigorous mpmath.iv mean-value enclosure on [1/200, 93/200]
    def D_local_iv(r):
        p = (1 - r) / 2
        pb = (1 + r) / 2
        beta = 1 - (r ** 2) / 4
        L_val = ((d_iv + c1_iv * (pb ** beta)) ** (a_iv / beta) + (d_iv + c1_iv * (p ** beta)) ** (a_iv / beta)) / 2
        M_val = (pb ** a_iv + p ** a_iv) / 2
        return L_val - M_val

    def D_local_deriv_iv(r):
        p = (1 - r) / 2
        pb = (1 + r) / 2
        beta = 1 - (r ** 2) / 4
        dbeta = -r / 2
        e = a_iv / beta
        de = -a_iv * dbeta / (beta ** 2)
        out = mp.iv.mpf(0)
        for q, dq in ((pb, mp.iv.mpf("0.5")), (p, mp.iv.mpf("-0.5"))):
            qb = q ** beta
            dqb = qb * (dbeta * mp.iv.log(q) + beta * dq / q)
            B = d_iv + c1_iv * qb
            dB = c1_iv * dqb
            out += (B ** e) * (de * mp.iv.log(B) + e * dB / B) / 2
        dM = (a_iv * (pb ** (a_iv - 1)) * mp.iv.mpf("0.5") + a_iv * (p ** (a_iv - 1)) * mp.iv.mpf("-0.5")) / 2
        return out - dM

    min_local_scaled = float("inf")
    lo_num = Fraction(1, 200)
    hi_num = parse_frac(cert["regime1_local"]["rho_hi"])
    stack: list[tuple[Fraction, Fraction]] = [
        (lo_num + (hi_num - lo_num) * i / 80, lo_num + (hi_num - lo_num) * (i + 1) / 80) for i in range(80)
    ]
    while stack:
        r0, r1 = stack.pop()
        rm = (r0 + r1) / 2
        h_half = (r1 - r0) / 2
        r_iv = mp.iv.mpf([mp.mpf(r0.numerator) / r0.denominator, mp.mpf(r1.numerator) / r1.denominator])
        rm_iv = frac_mp_iv(rm)
        h_iv = frac_mp_iv(h_half)
        D_enc = D_local_iv(rm_iv) + D_local_deriv_iv(r_iv) * mp.iv.mpf([-h_iv.b, h_iv.b])
        diff = D_enc / (r_iv ** 2)
        if float(diff.a) > 0.0:
            min_local_scaled = min(min_local_scaled, float(diff.a))
        else:
            require((r1 - r0) > Fraction(1, 10_000_000), f"Local RHC iv failed on [{r0}, {r1}]: {diff}")
            stack.append((r0, rm))
            stack.append((rm, r1))
    print(
        f"  PASS 2A Local RHC (delta=27/100) on (0, {hi_num}]: "
        f"iv D''(0,1/200)/2 >= +{c2_lb:.6e}, iv min (L-M)/rho^2 on [1/200,{hi_num}] = +{min_local_scaled:.6e}"
    )

    # 2B. Very-low nonlocal (0, 2/25]: exact (s-1)^4-factored degree-12 Bernstein + mpmath.iv
    c0_vl, c1_vl = Fraction(33, 512), Fraction(5, 512)
    p_vl = [Fraction(0)] * 17
    p_vl[0] = c1_vl
    p_vl[8] = c0_vl - 3 * c1_vl - Fraction(1, 4)
    p_vl[11] = Fraction(1)
    p_vl[12] = -2 * c0_vl + 2 * c1_vl - Fraction(3, 4)
    p_vl[16] = c0_vl

    def poly_div_s_minus_1(poly: list[Fraction]) -> list[Fraction]:
        d = len(poly) - 1
        q = [Fraction(0)] * d
        rem = poly[d]
        for k in range(d - 1, -1, -1):
            q[k] = rem
            rem = poly[k] + rem
        require(rem == 0, f"Not divisible by (s-1), rem={rem}")
        return q

    q4 = poly_div_s_minus_1(poly_div_s_minus_1(poly_div_s_minus_1(poly_div_s_minus_1(p_vl))))
    bc_vl = bernstein_coeffs_exact(q4, Fraction(0), S_HI)
    require(min(bc_vl) >= 0, f"Very-low Bernstein failed on [0, {S_HI}]")

    r_vl = mp.iv.mpf(2) / 25
    lhs_vl = (
        mp.iv.mpf(33) / 512 * (mp.iv.mpf(3) / 4 + (r_vl ** 2) / 4)
        + (mp.iv.mpf(5) / 512) * (mp.iv.power(2, 6 * r_vl ** 2 / (1 - 3 * r_vl ** 2)) - 1) / (r_vl ** 2)
    )
    rhs_vl = mp.iv.mpf(3) / 32
    require(float(lhs_vl.b) < float(rhs_vl.a), f"Very-low nonlocal failed: {lhs_vl} vs {rhs_vl}")
    print(
        f"  PASS 2B Very-low nonlocal (0, 2/25]: exact AM-GM (33/512, 5/512) (s-1)^4-factored deg-12 Bernstein (1 split), "
        f"iv max LHS/rho^2={float(lhs_vl.b):.6f} < 3/32={3/32:.6f}"
    )

    # 2C. All 4 LP rows: exact Fraction Bernstein + mpmath.iv Delta(rho) > 0
    for idx, row in enumerate(cert["regime1_lp_rows"], 1):
        lo, hi = parse_frac(row["rho_lo"]), parse_frac(row["rho_hi"])
        a, b, nu = parse_frac(row["a"]), parse_frac(row["b"]), parse_frac(row["nu"])
        e2, Cm, Cp = parse_frac(row["eta_neg1"]), parse_frac(row["C_minus"]), parse_frac(row["C_plus"])
        require(a * hi * hi <= b <= a * lo, f"R1 row {idx}: a*rho^2 <= b <= a*rho failed")

        for eps, C_eps, splits_key in [(-1, Cm, "bernstein_splits_minus"), (+1, Cp, "bernstein_splits_plus")]:
            poly = poly_regime1_s12(a, b, nu, e2, C_eps, eps)
            cur = Fraction(0)
            for s0_str, s1_str in row[splits_key]:
                s0, s1 = parse_frac(s0_str), parse_frac(s1_str)
                require(s0 == cur and s1 > s0, f"R1 row {idx} eps={eps}: non-contiguous Bernstein split")
                bc = bernstein_coeffs_exact(poly, s0, s1)
                require(min(bc) >= 0, f"R1 row {idx} eps={eps}: negative Bernstein coeff on [{s0},{s1}]")
                cur = s1
            require(cur == S_HI, f"R1 row {idx} eps={eps}: splits ended at {cur} != {S_HI}")

        min_d_iv = float("inf")
        n_iv = 160
        a_m, b_m, e2_m = frac_mp_iv(a), frac_mp_iv(b), frac_mp_iv(e2)
        C_avg = frac_mp_iv((Cm + Cp) / 2)
        ln2_iv = mp.iv.log(2)

        def _delta_val(r):
            psi = 1 - ((1 + r) ** a_iv + (1 - r) ** a_iv) / 2
            bet = 1 - 2 * (r ** 2)
            B_n1 = mp.iv.power(2, 1 / bet - 1) - 1
            return psi - (a_iv * (a_m * r * r - b_m * r) + e2_m * B_n1 + C_avg)

        def _delta_deriv(r):
            dpsi = -a_iv * ((1 + r) ** (a_iv - 1) - (1 - r) ** (a_iv - 1)) / 2
            bet = 1 - 2 * (r ** 2)
            dB_n1 = mp.iv.power(2, 1 / bet - 1) * ln2_iv * (4 * r / (bet ** 2))
            return dpsi - (a_iv * (2 * a_m * r - b_m) + e2_m * dB_n1)

        for j in range(n_iv):
            r0 = lo + (hi - lo) * j / n_iv
            r1 = lo + (hi - lo) * (j + 1) / n_iv
            rm, hh = (r0 + r1) / 2, (r1 - r0) / 2
            r_iv = mp.iv.mpf([mp.mpf(r0.numerator) / r0.denominator, mp.mpf(r1.numerator) / r1.denominator])
            hh_iv = frac_mp_iv(hh)
            delta = _delta_val(frac_mp_iv(rm)) + _delta_deriv(r_iv) * mp.iv.mpf([-hh_iv.b, hh_iv.b])
            require(float(delta.a) > 0.0, f"R1 row {idx}: Delta iv <= 0 on [{r0},{r1}]: {delta}")
            min_d_iv = min(min_d_iv, float(delta.a))
        print(f"  PASS 2C R1 LP row {idx} [{lo}, {hi}]: exact deg-12 Bernstein OK, iv min Delta = +{min_d_iv:.6e}")


# ---------------------------------------------------------------------------
# 3C HELPER: RIGOROUS CONTINUOUS-p EXHAUSTIVE MONOTONE BASE VERIFICATION
# ---------------------------------------------------------------------------
def verify_base_continuous_p(
    bid: str,
    kname: str,
    h: int,
    p_lo_f: Fraction,
    p_hi_f: Fraction,
    nums: list[int],
    den: int,
    masks_cache: dict[int, Any],
) -> float:
    nb = h - 1
    masks, N, dist, F_mat, ws = masks_cache[nb]
    # Exact rational B_req for every monotone function mean m = 2*w/N - 1
    B_req_by_w = {w: eval_cheb_poly_exact(Fraction(2 * w - N, N), nums, den) for w in range(N + 1)}
    B_req_hi = np.array([IV.from_frac(B_req_by_w[int(w)]).hi for w in ws], dtype=np.float64)
    # Identify dictator masks (exact 1-coordinate functions: weight N/2 and Hamming-weight-1 coordinate projection)
    dict_masks = set()
    for coord in range(nb):
        m_pos = sum((1 << x) for x in range(N) if (x >> coord) & 1)
        m_neg = sum((1 << x) for x in range(N) if not ((x >> coord) & 1))
        dict_masks.add(m_pos)
        dict_masks.add(m_neg)
    non_triv = np.array([(w > 0) and (w < N) and (m not in dict_masks) for m, w in zip(masks, ws)], dtype=bool)
    require(int(np.sum(non_triv)) == len(masks) - 2 - nb, f"{bid}: unexpected non-trivial monotone count")

    if kname == "G_bare75":
        # Rigorous mpmath.iv verification on ALL p in (0, p_hi] using exact p^(3/4) factoring:
        # For f(x)=1, 1 - T_p f(x) = p * Q_x(p), so G_{3/4}(T_p f(x))/p^(3/4) = Q_x(p)^(3/4) - p^(1/4)*Q_x(p).
        # For f(x)=0, G_{3/4}(T_p f(x)) >= 0.
        # For denominator: c(p)/p^(3/4) <= (1/2)*(1 - (3/4)*p^(1/4)) by concavity (1-p)^(3/4) <= 1 - (3/4)*p.
        # Parameterize by r = p^(1/4) so p = r^4 eliminates the infinite slope of p^(1/4) at p = 0!
        r_hi_f = Fraction(math.ceil((float(p_hi_f) ** 0.25) * 10000), 10000)
        require(r_hi_f ** 4 >= p_hi_f, f"{bid}: r_hi^4 < p_hi")
        mp.iv.dps = 30
        a_iv = mp.iv.mpf(3) / 4
        min_margin = float("inf")
        n_r = 32
        for ir in range(n_r):
            r0 = r_hi_f * ir / n_r
            r1 = r_hi_f * (ir + 1) / n_r
            r_iv = mp.iv.mpf([mp.mpf(r0.numerator) / r0.denominator, mp.mpf(r1.numerator) / r1.denominator])
            p_iv = r_iv ** 4
            c_scaled_ub = (1 - a_iv * r_iv) / 2
            for idx_m, m in enumerate(masks):
                if not non_triv[idx_m]:
                    continue
                total_num = mp.iv.mpf(0)
                for x in range(N):
                    if (m >> x) & 1:
                        Qx = mp.iv.mpf(0)
                        for y in range(N):
                            if not ((m >> y) & 1):
                                dxy = int(dist[x, y])
                                Qx += (p_iv ** (dxy - 1)) * ((1 - p_iv) ** (nb - dxy))
                        total_num += (Qx ** a_iv) - r_iv * Qx
                    else:
                        # For f(x)=0, u = T_p f(x) = p*Rx(p) <= 1/2, and
                        # ((1-u)^(3/4) - (1-u))/p^(3/4) >= r * Rx(p) * (1 - (3/4)*(1-u)^(-1/4))
                        Rx = mp.iv.mpf(0)
                        for y in range(N):
                            if (m >> y) & 1:
                                dxy = int(dist[x, y])
                                Rx += (p_iv ** (dxy - 1)) * ((1 - p_iv) ** (nb - dxy))
                        u_iv = p_iv * Rx
                        total_num += r_iv * Rx * (1 - a_iv * ((1 - u_iv) ** (mp.iv.mpf(-1) / 4)))
                y1_lb = (total_num / N) / c_scaled_ub
                margin = float((y1_lb - frac_mp_iv(B_req_by_w[int(ws[idx_m])])).a)
                require(margin > 0.0, f"{bid}: R3b_1 base iv failed at mask={m} on r=[{r0},{r1}]: margin={margin}")
                min_margin = min(min_margin, margin)
        return min_margin

    # Outward-rounded IEEE-754 interval verification across ALL p in [p_lo, p_hi] with adaptive bisection
    p_lo_e = math.nextafter(float(p_lo_f), -math.inf)
    p_hi_e = math.nextafter(float(p_hi_f), math.inf)
    n_p = max(16, int(math.ceil((p_hi_e - p_lo_e) / 0.0004)))
    p_edges = np.linspace(p_lo_e, p_hi_e, n_p + 1)
    F_nt = F_mat[non_triv]  # (M_nt, N) binary 0/1
    B_nt_hi = B_req_hi[non_triv]
    min_margin = float("inf")

    p_stack = [(float(p_edges[i]), float(p_edges[i + 1])) for i in range(n_p)]
    while p_stack:
        pa, pb = p_stack.pop()
        p_iv = IV(pa, pb)
        q_iv = IV(1.0) - p_iv
        w_lo = np.empty(nb + 1, dtype=np.float64)
        w_hi = np.empty(nb + 1, dtype=np.float64)
        for d in range(nb + 1):
            wd = p_iv.pow_int(d) * q_iv.pow_int(nb - d)
            w_lo[d], w_hi[d] = float(wd.lo), float(wd.hi)
        T_lo = w_lo[dist]
        T_hi = w_hi[dist]
        Tf_lo = np.zeros((F_nt.shape[0], N), dtype=np.float64)
        Tf_hi = np.zeros((F_nt.shape[0], N), dtype=np.float64)
        for y in range(N):
            col = F_nt[:, y : y + 1]
            Tf_lo = _dn(Tf_lo + col * T_lo[:, y][None, :])
            Tf_hi = _up(Tf_hi + col * T_hi[:, y][None, :])
        Tf_iv = IV(np.maximum(0.0, Tf_lo), np.minimum(1.0, Tf_hi))
        G_iv = G_val_iv(kname, Tf_iv)
        s_lo = np.zeros(F_nt.shape[0], dtype=np.float64)
        s_hi = np.zeros(F_nt.shape[0], dtype=np.float64)
        for x in range(N):
            s_lo = _dn(s_lo + G_iv.lo[:, x])
            s_hi = _up(s_hi + G_iv.hi[:, x])
        c_iv = C_1_2 * (G_val_iv(kname, p_iv) + G_val_iv(kname, q_iv))
        y1_iv = IV(s_lo, s_hi) / (IV(float(N)) * c_iv)
        margin_arr = _dn(y1_iv.lo - B_nt_hi)
        m_min = float(np.min(margin_arr))
        if m_min > 0.0 and math.isfinite(m_min):
            min_margin = min(min_margin, m_min)
        else:
            require((pb - pa) > 1e-8, f"{bid}: continuous-p base iv failed on [{pa}, {pb}]: {m_min}")
            pm = 0.5 * (pa + pb)
            p_stack.append((pa, pm))
            p_stack.append((pm, pb))
    return min_margin


# ---------------------------------------------------------------------------
# 3D HELPER: RIGOROUS 2D OUTWARD-ROUNDED IEEE-754 INTERVAL CLOSURE PROVER
# ---------------------------------------------------------------------------
def d2_add(a, b): return (a[0] + b[0], a[1] + b[1], a[2] + b[2])
def d2_sub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def d2_mul(a, b): return (a[0] * b[0], a[1] * b[0] + a[0] * b[1], a[2] * b[0] + a[0] * b[2])
def d2_sq(a): return (a[0].sq(), (a[0] * a[1]).scale_int(2), (a[0] * a[2]).scale_int(2))
def d2_scale(c: IV, a): return (c * a[0], c * a[1], c * a[2])


def cheb_taylor_coeffs_iv(m: IV, nums_iv: list[IV]) -> tuple[list[IV], list[IV]]:
    """Compute B^(j)(m)/j! for j=0..D directly via Chebyshev truncated-series recurrence."""
    deg = len(nums_iv)
    D = deg + 2
    zero = IV(np.zeros_like(m.lo), np.zeros_like(m.hi))
    one = IV(np.ones_like(m.lo), np.ones_like(m.hi))
    t_prev = [zero] * (D + 1); t_prev[0] = one
    t_curr = [zero] * (D + 1); t_curr[0] = m; t_curr[1] = one
    t0_prev, t0_curr = 1, 0

    inner = [zero] * (D + 1)
    inner[0] = one
    for k in range(1, deg + 1):
        ck = nums_iv[k - 1]
        if t0_curr != 0:
            inner[0] = inner[0] + ck * (t_curr[0] - IV(float(t0_curr)))
        else:
            inner[0] = inner[0] + ck * t_curr[0]
        for j in range(1, k + 1):
            inner[j] = inner[j] + ck * t_curr[j]
        if k < deg:
            t_next = [zero] * (D + 1)
            two_m = m.scale_int(2)
            t_next[0] = two_m * t_curr[0] - t_prev[0]
            for j in range(1, k + 2):
                term = two_m * t_curr[j] + t_curr[j - 1].scale_int(2)
                if j <= k - 1:
                    term = term - t_prev[j]
                t_next[j] = term
            t_prev, t_curr = t_curr, t_next
            t0_prev, t0_curr = t0_curr, -t0_prev

    c0 = one - m.sq()
    c1 = -m.scale_int(2)
    B = [zero] * (D + 1)
    for j in range(D + 1):
        val = c0 * inner[j] if j <= deg else zero
        if j >= 1 and j - 1 <= deg:
            val = val + c1 * inner[j - 1]
        if j >= 2 and j - 2 <= deg:
            val = val - inner[j - 2]
        B[j] = val
    return B, inner


def eval_vals_from_amc(a_mc: list[IV], dm: IV) -> list[IV]:
    D = len(a_mc) - 1
    dmp = [IV(np.ones_like(dm.lo), np.ones_like(dm.hi))]
    for _ in range(D):
        dmp.append(dmp[-1] * dm)
    vals = []
    for j in range(D + 1):
        s = a_mc[j]
        for r in range(1, D - j + 1):
            s = s + a_mc[j + r].scale_int(COMB[j + r][j]) * dmp[r]
        vals.append(s)
    return vals


def eval_clos_from_vals(vals: list[IV], v: IV, y_m: IV, slope: IV, two_phi_m1: IV, eta_m1: IV, eps_list: list[tuple[IV, IV]]):
    D = len(vals) - 1
    zero = IV(np.zeros_like(v.lo), np.zeros_like(v.hi))
    one = IV(np.ones_like(v.lo), np.ones_like(v.hi))
    jx = (v * y_m, v * slope, y_m)
    jx2 = d2_sq(jx)
    jB = (vals[0], vals[1], zero)
    jA = (zero, zero, zero)
    for k in reversed(range(2, D + 1, 2)):
        dvk = vals[k + 1].scale_int(k + 1) if k + 1 <= D else zero
        jA = d2_sub(d2_mul(jA, jx2), (vals[k], dvk, zero))
    jC = (zero, zero, zero)
    for k in reversed(range(1, D + 1, 2)):
        dvk = vals[k + 1].scale_int(k + 1) if k + 1 <= D else zero
        jC = d2_add(d2_mul(jC, jx2), (vals[k], dvk, zero))
    inner = d2_add(d2_add(jB, d2_scale(two_phi_m1, d2_mul(jx, jC))), d2_scale(eta_m1, d2_mul(jx2, jA)))
    jlhs = d2_mul(jA, inner)
    out = []
    for ke, kk in eps_list:
        jpos = (one - kk * jC[0], -(kk * jC[1]), -(kk * jC[2]))
        jclos = d2_sub(d2_scale(ke, d2_sq(jpos)), jlhs)
        out.append((jpos, jclos))
    return out


def verify_closure_iv(
    bid: str,
    h: int,
    nums: list[int],
    den: int,
    phi_f: Fraction,
    eta_f: Fraction,
    kap_lo_f: Fraction,
    kmin_f: Fraction,
    kap_hi_f: Fraction,
    kmax_f: Fraction,
) -> tuple[float, float, int]:
    """Certify B(m)/(1-m^2) > 0, 1 - k*C > 0, and closure > 0 on ALL [-1, 1] x [0, b_h(m)]."""
    nums_iv = [IV.from_frac(Fraction(n, den)) for n in nums]
    two_phi_m1 = IV.from_frac(2 * phi_f - 1)
    eta_m1 = IV.from_frac(eta_f - 1)
    eps_list = [
        (IV.from_frac(kap_lo_f), IV.from_frac(kmin_f)),
        (IV.from_frac(kap_hi_f), IV.from_frac(kmax_f)),
    ]
    segs = bh_segments_exact(h)
    min_clos, min_pos = float("inf"), float("inf")
    total_boxes = 0

    for m0, m1, y0, y1 in segs:
        require(Fraction(float(m0)) == m0 and Fraction(float(m1)) == m1, f"{bid}: non-dyadic segment endpoint")
        slope_iv = IV.from_frac((y1 - y0) / (m1 - m0))
        m0_iv, y0_iv = IV.from_frac(m0), IV.from_frac(y0)
        m_edges = np.linspace(float(m0), float(m1), 9)
        v_edges = np.linspace(0.0, 1.0, 5)
        M0, V0 = np.meshgrid(m_edges[:-1], v_edges[:-1], indexing="ij")
        M1, V1 = np.meshgrid(m_edges[1:], v_edges[1:], indexing="ij")
        m_lo, m_hi = M0.ravel(), M1.ravel()
        v_lo, v_hi = V0.ravel(), V1.ravel()

        for depth in range(24):
            if len(m_lo) == 0:
                break
            require(len(m_lo) <= 60_000, f"{bid}: 3D closure box limit exceeded at depth={depth}")
            mc = 0.5 * (m_lo + m_hi)
            vc = 0.5 * (v_lo + v_hi)
            hm = _up(np.maximum(mc - m_lo, m_hi - mc))
            hv = _up(np.maximum(vc - v_lo, v_hi - vc))
            dm, dv = IV(-hm, hm), IV(-hv, hv)
            mc_iv, vc_iv = IV(mc, mc), IV(vc, vc)
            m_box, v_box = IV(m_lo, m_hi), IV(v_lo, v_hi)
            ym_mid = y0_iv + slope_iv * (mc_iv - m0_iv)
            ym_box = y0_iv + slope_iv * (m_box - m0_iv)

            a_mc, inner_mc = cheb_taylor_coeffs_iv(mc_iv, nums_iv)
            vals_box = eval_vals_from_amc(a_mc, dm)
            inner_box = inner_mc[0]
            dm_p = IV(np.ones_like(dm.lo), np.ones_like(dm.hi))
            for j_in in range(1, len(inner_mc) - 2):
                dm_p = dm_p * dm
                inner_box = inner_box + inner_mc[j_in] * dm_p

            mid_res = eval_clos_from_vals(a_mc, vc_iv, ym_mid, slope_iv, two_phi_m1, eta_m1, eps_list)
            box_res = eval_clos_from_vals(vals_box, v_box, ym_box, slope_iv, two_phi_m1, eta_m1, eps_list)

            for mp_pos, mp_clos in mid_res:
                bad = np.where((mp_pos[0].hi <= 0.0) | (mp_clos[0].hi <= 0.0))[0]
                require(
                    len(bad) == 0,
                    f"{bid}: closure counterexample at m={mc[bad[0]]:.6f} v={vc[bad[0]]:.6f} clos={mp_clos[0].lo[bad[0]]:+.6f}"
                    if len(bad) > 0 else "",
                )

            ok = (inner_box.lo > 0.0) & np.isfinite(inner_box.lo)
            loc_c = np.full(len(m_lo), np.inf)
            loc_p = np.full(len(m_lo), np.inf)
            wdm = np.zeros(len(m_lo))
            wdv = np.zeros(len(m_lo))
            for (mp_pos, mp_clos), (bx_pos, bx_clos) in zip(mid_res, box_res):
                pos_lb = np.maximum((mp_pos[0] + bx_pos[1] * dm + bx_pos[2] * dv).lo, bx_pos[0].lo)
                clos_lb = np.maximum((mp_clos[0] + bx_clos[1] * dm + bx_clos[2] * dv).lo, bx_clos[0].lo)
                ok &= (pos_lb > 0.0) & (clos_lb > 0.0) & np.isfinite(clos_lb)
                loc_p = np.minimum(loc_p, pos_lb)
                loc_c = np.minimum(loc_c, clos_lb)
                wdm = np.maximum(wdm, bx_clos[1].abs_hi() * hm)
                wdv = np.maximum(wdv, bx_clos[2].abs_hi() * hv)

            n_ok = int(np.sum(ok))
            if n_ok > 0:
                total_boxes += n_ok
                min_clos = min(min_clos, float(np.min(loc_c[ok])))
                min_pos = min(min_pos, float(np.min(loc_p[ok])))

            rem = ~ok
            if not np.any(rem):
                m_lo = m_hi = v_lo = v_hi = np.array([])
                break
            rm_lo, rm_hi = m_lo[rem], m_hi[rem]
            rv_lo, rv_hi = v_lo[rem], v_hi[rem]
            rmc, rvc = mc[rem], vc[rem]
            split_m = wdm[rem] >= wdv[rem]
            m_lo = np.concatenate([rm_lo[split_m], rmc[split_m], rm_lo[~split_m], rm_lo[~split_m]])
            m_hi = np.concatenate([rmc[split_m], rm_hi[split_m], rm_hi[~split_m], rm_hi[~split_m]])
            v_lo = np.concatenate([rv_lo[split_m], rv_lo[split_m], rv_lo[~split_m], rvc[~split_m]])
            v_hi = np.concatenate([rv_hi[split_m], rv_hi[split_m], rvc[~split_m], rv_hi[~split_m]])
        require(len(m_lo) == 0, f"{bid}: 3D closure unresolved ({len(m_lo)} boxes left)")
    return min_clos, min_pos, total_boxes


# ---------------------------------------------------------------------------
# 3E HELPER: RIGOROUS DOMAIN-WIDE OUTWARD-ROUNDED IEEE-754 PAIR INEQUALITY PROVER
# Covers 100% of {(u, v, p) : 0 <= u < v <= 1, p in [p_lo, p_hi]} with zero grid sampling:
#   - 18 F_{1/2} bands: 3-chart divided-difference normalization (Chen-Watanabe-Yu App B.1-B.2)
#     with exact dyadic chart overlaps b <= 25/32 (625/1024), l,a <= 5/8 (400/1024) + 3-var dual
#     centered-form enclosure D3.
#   - R3b_1 (G_bare75): exact analytic concavity Q''(b) <= 0 in b = (1-u)^(1/4) in [0, 1] reducing
#     to endpoints b in {0, 1}, certified across 100% of (a, tau) via Chart 1 (a = theta*tau) and
#     Chart 2 (tau = lam*a, lam*a <= 2515/10000) with cancellation-free s^(3/4) divided differences.
# ---------------------------------------------------------------------------
class D3:
    """First-order 3-variable dual interval (v, da, db, dp) over IV for exact centered-form enclosures."""
    __slots__ = ("v", "da", "db", "dp")

    def __init__(self, v: IV, da: IV, db: IV, dp: IV):
        self.v, self.da, self.db, self.dp = v, da, db, dp

    @staticmethod
    def const(c: IV, z0: IV) -> "D3":
        return D3(c, z0, z0, z0)

    def __add__(self, o: Any) -> "D3":
        if isinstance(o, D3):
            return D3(self.v + o.v, self.da + o.da, self.db + o.db, self.dp + o.dp)
        return D3(self.v + o, self.da, self.db, self.dp)

    def __radd__(self, o: Any) -> "D3":
        return self + o

    def __sub__(self, o: Any) -> "D3":
        if isinstance(o, D3):
            return D3(self.v - o.v, self.da - o.da, self.db - o.db, self.dp - o.dp)
        return D3(self.v - o, self.da, self.db, self.dp)

    def __rsub__(self, o: Any) -> "D3":
        return D3(o - self.v, -self.da, -self.db, -self.dp)

    def __neg__(self) -> "D3":
        return D3(-self.v, -self.da, -self.db, -self.dp)

    def __mul__(self, o: Any) -> "D3":
        if isinstance(o, D3):
            return D3(
                self.v * o.v,
                self.da * o.v + self.v * o.da,
                self.db * o.v + self.v * o.db,
                self.dp * o.v + self.v * o.dp,
            )
        return D3(self.v * o, self.da * o, self.db * o, self.dp * o)

    def __rmul__(self, o: Any) -> "D3":
        return self * o

    def __truediv__(self, o: Any) -> "D3":
        if isinstance(o, D3):
            inv = IV(1.0) / o.v
            inv2 = inv.sq()
            return D3(
                self.v * inv,
                (self.da * o.v - self.v * o.da) * inv2,
                (self.db * o.v - self.v * o.db) * inv2,
                (self.dp * o.v - self.v * o.dp) * inv2,
            )
        inv = IV(1.0) / o
        return D3(self.v * inv, self.da * inv, self.db * inv, self.dp * inv)

    def __rtruediv__(self, o: Any) -> "D3":
        inv = IV(1.0) / self.v
        f = -(o * inv.sq())
        return D3(o * inv, f * self.da, f * self.db, f * self.dp)

    def sq(self) -> "D3":
        t = IV(2.0) * self.v
        return D3(self.v.sq(), t * self.da, t * self.db, t * self.dp)

    def sqrt(self) -> "D3":
        s = self.v.sqrt()
        inv2s = IV(1.0) / (IV(2.0) * s)
        return D3(s, self.da * inv2s, self.db * inv2s, self.dp * inv2s)


def _e_ratio_iv(a: IV, b: IV) -> IV:
    """Monotone enclosure of E(a, b) = a^2 / (a + b) for a, b >= 0 (with E(0, 0) = 0)."""
    a_lo, a_hi, b_lo, b_hi = a.lo, a.hi, b.lo, b.hi
    lo = np.where(a_lo == 0.0, 0.0, _dn(_dn(a_lo * a_lo) / _up(a_lo + b_hi)))
    hi = np.where(a_hi == 0.0, 0.0, np.where(b_lo == 0.0, a_hi, _up(_up(a_hi * a_hi) / _dn(a_hi + b_lo))))
    return IV(lo, hi)


def _e_ratio_d3(a: D3, b: D3) -> D3:
    val = _e_ratio_iv(a.v, b.v)
    a_lo, a_hi, b_lo, b_hi = a.v.lo, a.v.hi, b.v.lo, b.v.hi
    h_lo = np.where(a_lo == 0.0, 0.0, _dn(a_lo / _up(a_lo + b_hi)))
    h_hi = np.where(a_hi == 0.0, 0.0, np.where(b_lo == 0.0, 1.0, np.minimum(1.0, _up(a_hi / _dn(a_hi + b_lo)))))
    h = IV(h_lo, h_hi)
    c_a = h * (IV(2.0) - h)
    c_b = -(h.sq())
    return D3(val, c_a * a.da + c_b * b.da, c_a * a.db + c_b * b.db, c_a * a.dp + c_b * b.dp)


def _dd3_const(c, z0): return (c, c, c, z0, z0, z0, z0)
def _dd3_var(x0, x1, x2, o1, z0): return (x0, x1, x2, o1, o1, o1, z0)
def _dd3_add(a, b): return tuple(ai + bi for ai, bi in zip(a, b))
def _dd3_sub(a, b): return tuple(ai - bi for ai, bi in zip(a, b))
def _dd3_scale(c, a): return tuple(c * ai for ai in a)
def _dd3_mul(a, b):
    a0, a1, a2, a01, a02, a12, a012 = a
    b0, b1, b2, b01, b02, b12, b012 = b
    return (a0 * b0, a1 * b1, a2 * b2, a0 * b01 + a01 * b1, a0 * b02 + a02 * b2, a1 * b12 + a12 * b2, a0 * b012 + a01 * b12 + a012 * b2)
def _dd3_recip(f):
    f0, f1, f2, f01, f02, f12, f012 = f
    r0, r1, r2 = IV(1.0) / f0, IV(1.0) / f1, IV(1.0) / f2
    r01, r02, r12 = -(f01 * r0 * r1), -(f02 * r0 * r2), -(f12 * r1 * r2)
    return (r0, r1, r2, r01, r02, r12, -(r0 * (f012 * r2 + f01 * r12)))
def _dd3_div(a, b): return _dd3_mul(a, _dd3_recip(b))
def _dd3_sqrt(f):
    f0, f1, f2, f01, f02, f12, f012 = f
    h0, h1, h2 = f0.sqrt(), f1.sqrt(), f2.sqrt()
    h01, h02, h12 = f01 / (h0 + h1), f02 / (h0 + h2), f12 / (h1 + h2)
    return (h0, h1, h2, h01, h02, h12, (f012 - h01 * h12) / (h0 + h2))

def _dd2_const(c, z0): return (c, c, z0)
def _dd2_var(x0, x1, o1): return (x0, x1, o1)
def _dd2_add(a, b): return (a[0] + b[0], a[1] + b[1], a[2] + b[2])
def _dd2_sub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def _dd2_scale(c, a): return (c * a[0], c * a[1], c * a[2])
def _dd2_mul(a, b): return (a[0] * b[0], a[1] * b[1], a[0] * b[2] + a[2] * b[1])
def _dd2_recip(f):
    r0, r1 = IV(1.0) / f[0], IV(1.0) / f[1]
    return (r0, r1, -(f[2] * r0 * r1))
def _dd2_div(a, b): return _dd2_mul(a, _dd2_recip(b))
def _dd2_sqrt(f):
    h0, h1 = f[0].sqrt(), f[1].sqrt()
    return (h0, h1, f[2] / (h0 + h1))


def _eval_MR_dd3(kname: str, r0, r1, r2, b, want: str, o1, z0):
    dd_y = _dd3_scale(b, _dd3_var(r0, r1, r2, o1, z0))
    dd_y2 = _dd3_mul(dd_y, dd_y)
    dd_q2 = _dd3_sub(_dd3_const(o1, z0), dd_y2)
    dd_1pq = _dd3_add(_dd3_const(o1, z0), _dd3_sqrt(dd_q2))
    dd_by = _dd3_sub(_dd3_const(o1, z0), _dd3_div(dd_y, dd_1pq))
    dd_fy = _dd3_mul(dd_y, dd_by)
    if kname == "G_quad":
        d0, dd_L1 = C_131_100, _dd3_add(_dd3_const(C_M7_20, z0), _dd3_scale(C_31_50, dd_fy))
    elif kname == "G_mid":
        d0, dd_L1 = C_259_200, _dd3_const(C_M3_20, z0)
    elif kname == "G_asym":
        d0, dd_L1 = C_3_2, _dd3_add(_dd3_const(C_M4_5, z0), _dd3_scale(C_3_5, dd_fy))
    else:
        raise ValueError(kname)
    dd_ly = _dd3_add(_dd3_const(d0, z0), _dd3_mul(dd_fy, dd_L1))
    dd_fl = _dd3_mul(dd_fy, dd_ly)
    dd_Dy = _dd3_add(_dd3_const(o1, z0), dd_fl)
    if want == "R":
        num_in = _dd3_add(_dd3_scale(IV(2.0), dd_q2), dd_fl)
        if kname == "G_asym":
            num_in = _dd3_add(num_in, _dd3_scale(C_1_2, _dd3_mul(dd_y2, dd_q2)))
        return _dd3_div(_dd3_mul(dd_by, num_in), dd_Dy)
    dd_1pby = _dd3_add(_dd3_const(o1, z0), dd_by)
    dd_by3 = _dd3_mul(_dd3_mul(dd_by, dd_by), dd_by)
    num = _dd3_sub(
        _dd3_sub(
            _dd3_add(_dd3_scale(d0, _dd3_div(dd_1pby, dd_1pq)), _dd3_scale(d0, _dd3_mul(dd_by, dd_ly))),
            _dd3_scale(IV(2.0), dd_by),
        ),
        _dd3_mul(dd_by3, dd_L1),
    )
    if kname == "G_asym":
        num = _dd3_sub(num, _dd3_scale(C_1_2, _dd3_mul(dd_by, dd_q2)))
    return _dd3_div(num, dd_Dy)


def _eval_NR_dd2(kname: str, y0, y1, want: str, o1, z0):
    dd_y = _dd2_var(y0, y1, o1)
    dd_y2 = _dd2_mul(dd_y, dd_y)
    dd_q2 = _dd2_sub(_dd2_const(o1, z0), dd_y2)
    dd_1pq = _dd2_add(_dd2_const(o1, z0), _dd2_sqrt(dd_q2))
    dd_by = _dd2_sub(_dd2_const(o1, z0), _dd2_div(dd_y, dd_1pq))
    dd_fy = _dd2_mul(dd_y, dd_by)
    if kname == "G_quad":
        d0, dd_L1 = C_131_100, _dd2_add(_dd2_const(C_M7_20, z0), _dd2_scale(C_31_50, dd_fy))
    elif kname == "G_mid":
        d0, dd_L1 = C_259_200, _dd2_const(C_M3_20, z0)
    elif kname == "G_asym":
        d0, dd_L1 = C_3_2, _dd2_add(_dd2_const(C_M4_5, z0), _dd2_scale(C_3_5, dd_fy))
    else:
        raise ValueError(kname)
    dd_ly = _dd2_add(_dd2_const(d0, z0), _dd2_mul(dd_fy, dd_L1))
    dd_fl = _dd2_mul(dd_fy, dd_ly)
    dd_Dy = _dd2_add(_dd2_const(o1, z0), dd_fl)
    if want == "R":
        num_in = _dd2_add(_dd2_scale(IV(2.0), dd_q2), dd_fl)
        if kname == "G_asym":
            num_in = _dd2_add(num_in, _dd2_scale(C_1_2, _dd2_mul(dd_y2, dd_q2)))
        return _dd2_div(_dd2_mul(dd_by, num_in), dd_Dy)
    num_in = _dd2_add(_dd2_scale(IV(2.0), dd_y), _dd2_mul(dd_by, dd_ly))
    if kname == "G_asym":
        num_in = _dd2_add(num_in, _dd2_scale(C_1_2, _dd2_mul(dd_y, dd_q2)))
    return _dd2_div(_dd2_mul(dd_by, num_in), dd_Dy)


def _eval_3e_endpoint(kname: str, side: str, a, b, p, d0: IV, phi: IV, eta: IV, mu: IV, is_d3: bool):
    arr = a.v.lo if is_d3 else a.lo
    z_iv = IV(np.zeros_like(arr), np.zeros_like(arr))
    o_iv = IV(np.ones_like(arr), np.ones_like(arr))
    o1 = D3.const(o_iv, z_iv) if is_d3 else o_iv
    z0 = D3.const(z_iv, z_iv) if is_d3 else z_iv
    E_fn = _e_ratio_d3 if is_d3 else _e_ratio_iv

    oma, o_pa = o1 - a, o1 + a
    a2 = a.sq()
    om_a2 = oma * o_pa
    w = (a2 + p * om_a2).sqrt()
    t = (o1 - p * om_a2).sqrt()
    if side == "left":
        m0, _, m2, _, m02, m12w, m012w = _eval_MR_dd3(kname, a, w, o1, b, "M", o1, z0)
        _, _, _, _, _, m12t, m012t = _eval_MR_dd3(kname, a, t, o1, b, "M", o1, z0)
        T = (o1 + a2 / o_pa) * m2 + (a2 * a * m02) / o_pa
        S0 = phi * (d0 - b * m2) + (o1 - phi) * a2 * (d0 - b * a * m0)
        Ew, Et = E_fn(a, w), E_fn(a, t)
        Pw = ((o1 - Ew / o_pa) * m2 + (w + Ew) * m12w + (w + Ew) * a * (m012w - m02 / o_pa)) / (o1 + w)
        Pt = ((o1 - Et / o_pa) * m2 + (t + Et) * m12t + (t + Et) * a * (m012t - m02 / o_pa)) / (o1 + t)
        Z = (Pw + Pt) / IV(8.0)
        val = Z * S0 + IV(4.0) * eta * (p * o_pa) * oma * (o1 - w.sq()) * b * Z.sq() - mu * b * (T / d0).sq()
        return val, Z
    m0, _, m2, _, m02, m12w, m012w = _eval_MR_dd3(kname, a, w, o1, b, "R", o1, z0)
    _, _, _, _, _, m12t, m012t = _eval_MR_dd3(kname, a, t, o1, b, "R", o1, z0)
    T = (m2 + a * m02) / o_pa
    Z = ((T - m12w - a * m012w) / (o1 + w) + ((a + w) / (a + t)) * (T - m12t - a * m012t) / (o1 + t)) / IV(8.0)
    S1 = phi * a * m0 + (o1 - phi) * m2 + eta * IV(4.0) * p * (o1 - p) * om_a2.sq() * Z / (a + w)
    val = Z * S1 - mu * (a + w) * (b + T / d0).sq()
    return val, Z


def _eval_3e_cross(kname: str, l, a, p, d0: IV, phi: IV, eta: IV, mu: IV, is_d3: bool):
    arr = l.v.lo if is_d3 else l.lo
    z_iv = IV(np.zeros_like(arr), np.zeros_like(arr))
    o_iv = IV(np.ones_like(arr), np.ones_like(arr))
    o1 = D3.const(o_iv, z_iv) if is_d3 else o_iv
    z0 = D3.const(z_iv, z_iv) if is_d3 else z_iv
    E_fn = _e_ratio_d3 if is_d3 else _e_ratio_iv

    z = o1 - l.sq() - a.sq()
    bb = p * z
    lp, ap = (l.sq() + bb).sqrt(), (a.sq() + bb).sqrt()
    Nl, Nlp, N01 = _eval_NR_dd2(kname, l, lp, "N", o1, z0)
    Ra, Rap, R01 = _eval_NR_dd2(kname, a, ap, "R", o1, z0)
    P, Q = Nlp + E_fn(l, lp) * N01, Rap + a * R01
    Z = (Q + (a + ap) * P) / (IV(8.0) * (o1 - p) * z)
    D_p = (IV(4.0) * p * (o1 - p) * z.sq() / (a + ap)) * Z
    S_tot = phi * a * Ra + (o1 - phi) * l.sq() * Nl + eta * D_p
    W0 = o1 - (a * Ra - l.sq() * Nl) / (d0 * z)
    return Z * S_tot - mu * (a + ap) * W0.sq(), Z


def _verify_3e_chart_d3(
    tag: str,
    eval_fn,
    x0_lo: float, x0_hi: float, n0: int,
    x1_lo: float, x1_hi: float, n1: int,
    p_lo_f: Fraction, p_hi_f: Fraction,
) -> tuple[float, int]:
    p_lo_v = math.nextafter(float(p_lo_f), -math.inf)
    p_hi_v = math.nextafter(float(p_hi_f), math.inf)
    e0 = np.linspace(x0_lo, x0_hi, n0 + 1)
    e1 = np.linspace(x1_lo, x1_hi, n1 + 1)
    ep = np.linspace(p_lo_v, p_hi_v, 3)
    X0, Y0, P0 = np.meshgrid(e0[:-1], e1[:-1], ep[:-1], indexing="ij")
    X1, Y1, P1 = np.meshgrid(e0[1:], e1[1:], ep[1:], indexing="ij")
    alo, ahi, blo, bhi, plo, phi_p = X0.ravel(), X1.ravel(), Y0.ravel(), Y1.ravel(), P0.ravel(), P1.ravel()
    boxes = 0
    min_v = float("inf")
    for depth in range(22):
        if len(alo) == 0:
            break
        val_d, Z_d = eval_fn(IV(alo, ahi), IV(blo, bhi), IV(plo, phi_p), False)
        ok = (val_d.lo > 0.0) & (Z_d.lo > 0.0) & np.isfinite(val_d.lo)
        if np.any(ok):
            boxes += int(np.sum(ok))
            min_v = min(min_v, float(np.min(val_d.lo[ok])))
        rem = ~ok
        if not np.any(rem):
            alo = np.array([])
            break
        ralo, rahi, rblo, rbhi, rplo, rphi = alo[rem], ahi[rem], blo[rem], bhi[rem], plo[rem], phi_p[rem]
        ac, bc_, pc = 0.5 * (ralo + rahi), 0.5 * (rblo + rbhi), 0.5 * (rplo + rphi)
        ha = _up(np.maximum(ac - ralo, rahi - ac))
        hb = _up(np.maximum(bc_ - rblo, rbhi - bc_))
        hp = _up(np.maximum(pc - rplo, rphi - pc))
        da_iv, db_iv, dp_iv = IV(-ha, ha), IV(-hb, hb), IV(-hp, hp)
        z0_iv, o1_iv = IV(np.zeros_like(ac)), IV(np.ones_like(ac))
        val_m, Z_m = eval_fn(IV(ac), IV(bc_), IV(pc), False)
        require(not bool(np.any((val_m.hi <= 0.0) | (Z_m.hi <= 0.0))), f"{tag}: negative midpoint in 3E chart")
        val_g, Z_g = eval_fn(
            D3(IV(ralo, rahi), o1_iv, z0_iv, z0_iv),
            D3(IV(rblo, rbhi), z0_iv, o1_iv, z0_iv),
            D3(IV(rplo, rphi), z0_iv, z0_iv, o1_iv),
            True,
        )
        val_mv = val_m + val_g.da * da_iv + val_g.db * db_iv + val_g.dp * dp_iv
        Z_mv = Z_m + Z_g.da * da_iv + Z_g.db * db_iv + Z_g.dp * dp_iv
        ok2 = (val_mv.lo > 0.0) & (Z_mv.lo > 0.0) & np.isfinite(val_mv.lo)
        if np.any(ok2):
            boxes += int(np.sum(ok2))
            min_v = min(min_v, float(np.min(val_mv.lo[ok2])))
        rem2 = ~ok2
        if not np.any(rem2):
            alo = np.array([])
            break
        require(len(ralo[rem2]) < 80_000, f"{tag}: 3E box limit exceeded at depth={depth}")
        wa, wb, wp = val_g.da.abs_hi()[rem2] * ha[rem2], val_g.db.abs_hi()[rem2] * hb[rem2], val_g.dp.abs_hi()[rem2] * hp[rem2]
        sa = (wa >= wb) & (wa >= wp)
        sb = (~sa) & (wb >= wp)
        sp = (~sa) & (~sb)
        xalo, xahi, xac = ralo[rem2], rahi[rem2], ac[rem2]
        xblo, xbhi, xbc = rblo[rem2], rbhi[rem2], bc_[rem2]
        xplo, xphi, xpc = rplo[rem2], rphi[rem2], pc[rem2]
        cat = lambda lst: np.concatenate([x for x in lst if len(x) > 0])
        alo = cat([xalo[sa], xac[sa], xalo[sb], xalo[sb], xalo[sp], xalo[sp]])
        ahi = cat([xac[sa], xahi[sa], xahi[sb], xahi[sb], xahi[sp], xahi[sp]])
        blo = cat([xblo[sa], xblo[sa], xblo[sb], xbc[sb], xblo[sp], xblo[sp]])
        bhi = cat([xbhi[sa], xbhi[sa], xbc[sb], xbhi[sb], xbhi[sp], xbhi[sp]])
        plo = cat([xplo[sa], xplo[sa], xplo[sb], xplo[sb], xplo[sp], xpc[sp]])
        phi_p = cat([xphi[sa], xphi[sa], xphi[sb], xphi[sb], xpc[sp], xphi[sp]])
    require(len(alo) == 0, f"{tag}: 3E chart unresolved")
    return min_v, boxes


def verify_pair_fhalf_iv(
    tag: str, kname: str, d0_f: Fraction, phi_f: Fraction, eta_f: Fraction, mu_f: Fraction, p_lo_f: Fraction, p_hi_f: Fraction
) -> tuple[float, int]:
    """Certify D_p > 0 and D_p*(S + eta*D_p) > 4*p*(1-p)*mu*W^2 on ALL 0 <= u < v <= 1, p in [p_lo, p_hi]."""
    d0, phi, eta, mu = IV.from_frac(d0_f), IV.from_frac(phi_f), IV.from_frac(eta_f), IV.from_frac(mu_f)
    # Exact dyadic chart bounds: b <= 25/32 (625/1024), l,a <= 5/8 (400/1024) give strict 1/1024 overlap on all borders.
    vl, bl = _verify_3e_chart_d3(f"{tag}/L", lambda a, b, p, d3: _eval_3e_endpoint(kname, "left", a, b, p, d0, phi, eta, mu, d3), 0.0, 1.0, 8, 0.0, 0.78125, 8, p_lo_f, p_hi_f)
    vr, br = _verify_3e_chart_d3(f"{tag}/R", lambda a, b, p, d3: _eval_3e_endpoint(kname, "right", a, b, p, d0, phi, eta, mu, d3), 0.0, 1.0, 8, 0.0, 0.78125, 8, p_lo_f, p_hi_f)
    vc, bc = _verify_3e_chart_d3(f"{tag}/C", lambda l, a, p, d3: _eval_3e_cross(kname, l, a, p, d0, phi, eta, mu, d3), 0.0, 0.625, 8, 0.0, 0.625, 8, p_lo_f, p_hi_f)
    return min(vl, vr, vc), bl + br + bc


def _c_tilde_iv(tau: IV) -> IV:
    p = tau.sq().sq()
    sq = (IV(1.0) - p).pow34()
    sq2 = sq.sq()
    return C_1_2 * (IV(1.0) - tau * ((IV(3.0) - IV(3.0) * p + p.sq()) / (IV(1.0) + sq + sq2 + sq2 * sq)))


def _phi3_iv(u: IV, v: IV, w: IV) -> IV:
    u2, v2, w2 = u.sq(), v.sq(), w.sq()
    return (u2 * v2 + u2 * v * w + u2 * w2 + u * v2 * w + u * v * w2 + v2 * w2) / ((u + v) * (u + w) * (u2 + v2) * (u2 + w2))


def verify_pair_r3b1_iv(bid: str, phi_f: Fraction, eta_f: Fraction, kap_f: Fraction, p_hi_f: Fraction) -> tuple[float, int]:
    """Certify R3b_1 (G_bare75) pair inequality on ALL 0 <= u < v <= 1, p in (0, p_hi] via concavity in b=(1-u)^(1/4)."""
    phi, eta, kap = IV.from_frac(phi_f), IV.from_frac(eta_f), IV.from_frac(kap_f)
    om_phi = IV(1.0) - phi
    tau_max_f = Fraction(2515, 10000)
    require(tau_max_f ** 4 >= p_hi_f, f"{bid}: tau_max^4 < p_hi")
    tau_max = float(tau_max_f)
    total_boxes = 0
    min_margin = float("inf")

    # Chart 1: a = theta * tau on [0, 1] x [0, tau_max]
    te, re = np.linspace(0.0, 1.0, 17), np.linspace(0.0, tau_max, 17)
    T0, R0 = np.meshgrid(te[:-1], re[:-1], indexing="ij")
    T1, R1 = np.meshgrid(te[1:], re[1:], indexing="ij")
    th_lo, th_hi, ta_lo, ta_hi = T0.ravel(), T1.ravel(), R0.ravel(), R1.ravel()
    for depth in range(20):
        if len(th_lo) == 0:
            break
        th, ta = IV(th_lo, th_hi), IV(ta_lo, ta_hi)
        p = ta.sq().sq()
        a = th * ta
        a2, a3, a4 = a.sq(), a.sq() * a, a.sq().sq()
        th3, th4 = th.sq() * th, th.sq().sq()
        om_a, om_p = IV(1.0) - a, IV(1.0) - p
        delta = p * (IV(1.0) - a4)
        s1 = (IV(1.0) - delta).pow34()
        s1_2 = s1.sq()
        A1 = (IV(1.0) - a4) * (IV(3.0) - IV(3.0) * delta + delta.sq()) / (IV(1.0) + s1 + s1_2 + s1_2 * s1)
        D1_hat = C_1_2 * ((IV(1.0) + om_p * th4).pow34() - th3 - ta * A1)
        ct2, ta3 = _c_tilde_iv(ta).sq(), ta.sq() * ta
        q0 = D1_hat * (om_phi + phi * a3 + eta * ta3 * D1_hat) - IV(16.0) * kap * ta3 * ct2 * om_a.sq() * (IV(1.0) + a + a2).sq()
        q1 = D1_hat * (phi * th3 * om_a + eta * D1_hat) - kap * ct2 * om_a.sq().sq() * (IV(1.0) + IV(2.0) * a + IV(3.0) * a2).sq()
        ok = (D1_hat.lo > 0.0) & (q0.lo > 0.0) & (q1.lo > 0.0) & np.isfinite(q0.lo) & np.isfinite(q1.lo)
        if np.any(ok):
            total_boxes += int(np.sum(ok))
            min_margin = min(min_margin, float(np.min(np.minimum(q0.lo[ok], q1.lo[ok]))))
        rem = ~ok
        if not np.any(rem):
            th_lo = np.array([])
            break
        require(len(th_lo[rem]) < 40_000, f"{bid}: R3b_1 chart 1 box limit depth={depth}")
        st = (th_hi[rem] - th_lo[rem]) >= ((ta_hi[rem] - ta_lo[rem]) / tau_max)
        thm, tam = 0.5 * (th_lo[rem] + th_hi[rem]), 0.5 * (ta_lo[rem] + ta_hi[rem])
        th_lo = np.concatenate([th_lo[rem][st], thm[st], th_lo[rem][~st], th_lo[rem][~st]])
        th_hi = np.concatenate([thm[st], th_hi[rem][st], th_hi[rem][~st], th_hi[rem][~st]])
        ta_lo = np.concatenate([ta_lo[rem][st], ta_lo[rem][st], ta_lo[rem][~st], tam[~st]])
        ta_hi = np.concatenate([ta_hi[rem][st], ta_hi[rem][st], tam[~st], ta_hi[rem][~st]])
    require(len(th_lo) == 0, f"{bid}: R3b_1 chart 1 unresolved")

    # Chart 2: tau = lam * a on [0, 1] x [0, 1] intersected with lam * a <= tau_max
    ae, le = np.linspace(0.0, 1.0, 33), np.linspace(0.0, 1.0, 33)
    A0, L0 = np.meshgrid(ae[:-1], le[:-1], indexing="ij")
    A1, L1 = np.meshgrid(ae[1:], le[1:], indexing="ij")
    alo, ahi, llo, lhi = A0.ravel(), A1.ravel(), L0.ravel(), L1.ravel()
    for depth in range(22):
        if len(alo) == 0:
            break
        keep = ~(_dn(alo * llo) > tau_max)
        alo, ahi, llo, lhi = alo[keep], ahi[keep], llo[keep], lhi[keep]
        if len(alo) == 0:
            break
        a, lam = IV(alo, ahi), IV(llo, lhi)
        tau_raw = lam * a
        tau = IV(tau_raw.lo, np.minimum(tau_raw.hi, tau_max))
        p = tau.sq().sq()
        a2, a3, a4 = a.sq(), a.sq() * a, a.sq().sq()
        lam2, lam4 = lam.sq(), lam.sq().sq()
        om_a, om_a4 = IV(1.0) - a, IV(1.0) - a4
        r1_t = (IV(1.0) + lam4 * om_a4).sqrt().sqrt()
        r1 = a * r1_t
        r2 = (IV(1.0) - p * om_a4).sqrt().sqrt()
        r1_t2, r2_2 = r1_t.sq(), r2.sq()
        a_phi1 = (a2 * r1_t2 + a * r1_t * r2 * (IV(1.0) + r1_t) + r2_2 * (IV(1.0) + r1_t + r1_t2)) / (
            (IV(1.0) + r1_t) * (IV(1.0) + r1_t2) * (a + r2) * (a2 + r2_2)
        )
        c_r21 = ((IV(1.0) - IV(2.0) * p) * (IV(1.0) + a) * (IV(1.0) + a2)) / ((r2 + r1) * (r2_2 + r1.sq()))
        D2_bar = C_1_2 * (IV(1.0) + a) * (IV(1.0) + a2) * (c_r21 * a_phi1 + a * _phi3_iv(r2, a, IV(1.0)))
        ct2 = _c_tilde_iv(tau).sq()
        q0 = D2_bar * (om_phi + phi * a3 + eta * lam4 * a3 * om_a.sq() * D2_bar) - IV(16.0) * kap * tau.sq() * a * ct2 * (IV(1.0) + a + a2).sq()
        q1 = D2_bar * (phi + eta * lam4 * om_a * D2_bar) - kap * lam2 * ct2 * om_a * (IV(1.0) + IV(2.0) * a + IV(3.0) * a2).sq()
        ok = (D2_bar.lo > 0.0) & (q0.lo > 0.0) & (q1.lo > 0.0) & np.isfinite(q0.lo) & np.isfinite(q1.lo)
        if np.any(ok):
            total_boxes += int(np.sum(ok))
            min_margin = min(min_margin, float(np.min(np.minimum(q0.lo[ok], q1.lo[ok]))))
        rem = ~ok
        if not np.any(rem):
            alo = np.array([])
            break
        require(len(alo[rem]) < 60_000, f"{bid}: R3b_1 chart 2 box limit depth={depth}")
        sa = (ahi[rem] - alo[rem]) >= (lhi[rem] - llo[rem])
        am, lm = 0.5 * (alo[rem] + ahi[rem]), 0.5 * (llo[rem] + lhi[rem])
        alo = np.concatenate([alo[rem][sa], am[sa], alo[rem][~sa], alo[rem][~sa]])
        ahi = np.concatenate([am[sa], ahi[rem][sa], ahi[rem][~sa], ahi[rem][~sa]])
        llo = np.concatenate([llo[rem][sa], llo[rem][sa], llo[rem][~sa], lm[~sa]])
        lhi = np.concatenate([lhi[rem][sa], lhi[rem][sa], lm[~sa], lhi[rem][~sa]])
    require(len(alo) == 0, f"{bid}: R3b_1 chart 2 unresolved")
    return min_margin, total_boxes


# ---------------------------------------------------------------------------
# 3F HELPER: RIGOROUS 2D ADAPTIVE (p, z) OUTWARD-ROUNDED IEEE-754 DC(3/4) PROVER
# ---------------------------------------------------------------------------
def j2_add(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2])
def j2_sub(x, y): return (x[0] - y[0], x[1] - y[1], x[2] - y[2])
def j2_mul(x, y): return (x[0] * y[0], x[1] * y[0] + x[0] * y[1], x[2] * y[0] + IV(2.0) * (x[1] * y[1]) + x[0] * y[2])
def j2_scale(c, x): return (c * x[0], c * x[1], c * x[2])
def j2_div(x, y):
    inv0 = IV(1.0) / y[0]
    inv0_sq = inv0.sq()
    inv1 = -(y[1] * inv0_sq)
    inv2 = (IV(2.0) * y[1].sq() * inv0 - y[2]) * inv0_sq
    return j2_mul(x, (inv0, inv1, inv2))
def j2_sqrt(x):
    s0 = x[0].sqrt()
    two_s0 = IV(2.0) * s0
    s1 = x[1] / two_s0
    s2 = (x[2] - IV(2.0) * s1.sq()) / two_s0
    return (s0, s1, s2)

def d1_add(x, y): return (x[0] + y[0], x[1] + y[1])
def d1_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def d1_mul(x, y): return (x[0] * y[0], x[1] * y[0] + x[0] * y[1])
def d1_div(x, y): return (x[0] / y[0], (x[1] * y[0] - x[0] * y[1]) / y[0].sq())
def d1_scale(c, x): return (c * x[0], c * x[1])
def d1_sqrt(x):
    s = x[0].sqrt()
    return (s, x[1] / (IV(2.0) * s))


def G_jet_iv(kname: str, t: IV):
    z0 = IV(np.zeros_like(t.lo), np.zeros_like(t.hi))
    o1 = IV(np.ones_like(t.lo), np.ones_like(t.hi))
    jt = (t, o1, z0)
    j1mt = (o1 - t, -o1, z0)
    jF = j2_sub(j2_add(j2_sqrt(jt), j2_sqrt(j1mt)), (o1, z0, z0))
    jF2 = j2_mul(jF, jF)
    if kname == "G_quad":
        jL = j2_add(j2_add((C_131_100, z0, z0), j2_scale(C_M7_20, jF)), j2_scale(C_31_50, jF2))
        jFL = j2_mul(jF, jL)
        return j2_div(j2_mul(jF, j2_add(j2_scale(IV(2.0), jt), jFL)), j2_add((o1, z0, z0), jFL))
    if kname == "G_mid":
        jL = j2_add((C_259_200, z0, z0), j2_scale(C_M3_20, jF))
        jFL = j2_mul(jF, jL)
        return j2_div(j2_mul(jF, j2_add(j2_scale(IV(2.0), jt), jFL)), j2_add((o1, z0, z0), jFL))
    if kname == "G_asym":
        jL = j2_add(j2_add((C_3_2, z0, z0), j2_scale(C_M4_5, jF)), j2_scale(C_3_5, jF2))
        jFL = j2_mul(jF, jL)
        return j2_div(
            j2_mul(jF, j2_add(j2_add(j2_scale(IV(2.0), jt), j2_scale(C_1_2, j2_mul(jt, j1mt))), jFL)),
            j2_add((o1, z0, z0), jFL),
        )
    raise ValueError(kname)


def G_d1_iv(kname: str, jt, jF):
    z0 = IV(np.zeros_like(jt[0].lo), np.zeros_like(jt[0].hi))
    o1 = IV(np.ones_like(jt[0].lo), np.ones_like(jt[0].hi))
    jF2 = d1_mul(jF, jF)
    if kname == "G_quad":
        jL = d1_add(d1_add((C_131_100, z0), d1_scale(C_M7_20, jF)), d1_scale(C_31_50, jF2))
        jFL = d1_mul(jF, jL)
        return d1_div(d1_mul(jF, d1_add(d1_scale(IV(2.0), jt), jFL)), d1_add((o1, z0), jFL))
    if kname == "G_mid":
        jL = d1_add((C_259_200, z0), d1_scale(C_M3_20, jF))
        jFL = d1_mul(jF, jL)
        return d1_div(d1_mul(jF, d1_add(d1_scale(IV(2.0), jt), jFL)), d1_add((o1, z0), jFL))
    if kname == "G_asym":
        jL = d1_add(d1_add((C_3_2, z0), d1_scale(C_M4_5, jF)), d1_scale(C_3_5, jF2))
        jFL = d1_mul(jF, jL)
        j1mt = (o1 - jt[0], -jt[1])
        return d1_div(
            d1_mul(jF, d1_add(d1_add(d1_scale(IV(2.0), jt), d1_scale(C_1_2, d1_mul(jt, j1mt))), jFL)),
            d1_add((o1, z0), jFL),
        )
    raise ValueError(kname)


def dc_coeffs_jet_iv(kname: str, p: IV):
    q = IV(1.0) - p
    jrho = (IV(1.0) - IV(2.0) * p, IV(-2.0))
    Hp = (IV(4.0) * (q.pow34() - q), IV(4.0) - IV(3.0) * q.pow_m14())
    Hq = (IV(4.0) * (p.pow34() - p), -(IV(4.0) - IV(3.0) * p.pow_m14()))
    Hp_d = (IV(4.0) - IV(3.0) * q.pow_m14(), -(C_3_4 * q.pow_m54()))
    Hq_d = (IV(4.0) - IV(3.0) * p.pow_m14(), C_3_4 * p.pow_m54())
    H_bar_d = d1_scale(C_1_2, d1_add(Hp_d, Hq_d))
    Gp = G_jet_iv(kname, p)
    Gq = G_jet_iv(kname, q)
    jAp = (C_1_2 * (Gp[0] + Gq[0]), C_1_2 * (Gp[1] - Gq[1]))
    jKp = (C_1_2 * (Gp[0] - Gq[0]), C_1_2 * (Gp[1] + Gq[1]))
    jAp_d = (C_1_2 * (Gp[1] - Gq[1]), C_1_2 * (Gp[2] + Gq[2]))
    jKp_d = (C_1_2 * (Gp[1] + Gq[1]), C_1_2 * (Gp[2] - Gq[2]))
    jc = d1_div(d1_sub(Hp_d, Hq_d), d1_scale(IV(2.0), jAp_d))
    jd = d1_div(d1_sub(d1_mul(jrho, H_bar_d), d1_sub(Hq, Hp)), d1_add(d1_scale(IV(2.0), jKp), d1_mul(jrho, jKp_d)))
    jl = d1_sub(H_bar_d, d1_mul(jd, jKp_d))
    je = d1_sub(d1_sub(d1_scale(C_1_2, d1_add(Hp, Hq)), d1_mul(jc, jAp)), d1_scale(C_1_2, jl))
    jth1 = d1_scale(C_1_2, d1_add(jc, jd))
    jth2 = d1_scale(C_1_2, d1_sub(jc, jd))
    return jth1, jth2, jl, je


def _dc_geom_iv(kname: str, mode: str, z: IV):
    z0 = IV(np.zeros_like(z.lo), np.zeros_like(z.hi))
    o1 = IV(np.ones_like(z.lo), np.ones_like(z.hi))
    if mode == "t":
        Gt = G_jet_iv(kname, z)
        G1mt = G_jet_iv(kname, o1 - z)
        omt = o1 - z
        jH = (IV(4.0) * (omt.pow34() - omt), IV(4.0) - IV(3.0) * omt.pow_m14())
        return (z, o1), jH, (Gt[0], Gt[1]), (G1mt[0], -G1mt[1])
    if mode == "u":
        ju = (z, o1)
        jt = (z.sq(), IV(2.0) * z)
        j1mt = (o1 - jt[0], -jt[1])
        jF = d1_sub(ju, d1_div(jt, d1_add((o1, z0), d1_sqrt(j1mt))))
        jH = (IV(4.0) * (j1mt[0].pow34() - j1mt[0]), (IV(3.0) * j1mt[0].pow_m14() - IV(4.0)) * j1mt[1])
        return jt, jH, G_d1_iv(kname, jt, jF), G_d1_iv(kname, j1mt, jF)
    jw = (z, o1)
    jw2 = (z.sq(), IV(2.0) * z)
    js = d1_mul(jw2, jw2)
    jt = (o1 - js[0], -js[1])
    jF = d1_sub(jw2, d1_div(js, d1_add((o1, z0), d1_sqrt(jt))))
    jH = d1_scale(IV(4.0), d1_sub(d1_mul(jw2, jw), js))
    return jt, jH, G_d1_iv(kname, jt, jF), G_d1_iv(kname, js, jF)


def _check_dc_2d_region(kname: str, mode: str, p_lo: float, p_hi: float, z_lo: float, z_hi: float, np0: int, nz0: int) -> tuple[float, int]:
    p_edges = np.linspace(p_lo, p_hi, np0 + 1)
    z_edges = np.linspace(z_lo, z_hi, nz0 + 1)
    P0, Z0 = np.meshgrid(p_edges[:-1], z_edges[:-1], indexing="ij")
    P1, Z1 = np.meshgrid(p_edges[1:], z_edges[1:], indexing="ij")
    plo, phi = P0.ravel(), P1.ravel()
    zlo, zhi = Z0.ravel(), Z1.ravel()
    min_v = float("inf")
    boxes = 0
    for depth in range(24):
        if len(plo) == 0:
            break
        require(len(plo) < 80_000, f"DC(3/4) {kname} mode={mode} box limit exceeded at depth={depth}")
        pm = 0.5 * (plo + phi)
        zm = 0.5 * (zlo + zhi)
        hp = _up(np.maximum(pm - plo, phi - pm))
        hz = _up(np.maximum(zm - zlo, zhi - zm))
        dp, dz = IV(-hp, hp), IV(-hz, hz)
        mid_j = dc_coeffs_jet_iv(kname, IV(pm, pm))
        box_j = dc_coeffs_jet_iv(kname, IV(plo, phi))
        th1_v = mid_j[0][0] + box_j[0][1] * dp
        th2_v = mid_j[1][0] + box_j[1][1] * dp
        l_v = mid_j[2][0] + box_j[2][1] * dp

        jt_m, jH_m, jG1_m, jG2_m = _dc_geom_iv(kname, mode, IV(zm, zm))
        E_mid = jH_m[0] - (mid_j[0][0] * jG1_m[0] + mid_j[1][0] * jG2_m[0] + mid_j[2][0] * jt_m[0] + mid_j[3][0])
        jt_b, jH_b, jG1_b, jG2_b = _dc_geom_iv(kname, mode, IV(zlo, zhi))
        Ez_b = jH_b[1] - (th1_v * jG1_b[1] + th2_v * jG2_b[1] + l_v * jt_b[1])
        Ep_b = -(box_j[0][1] * jG1_b[0] + box_j[1][1] * jG2_b[0] + box_j[2][1] * jt_b[0] + box_j[3][1])
        ev = E_mid + Ez_b * dz + Ep_b * dp
        ok = (ev.lo > 0.0) & np.isfinite(ev.lo)
        if np.any(ok):
            min_v = min(min_v, float(np.min(ev.lo[ok])))
            boxes += int(np.sum(ok))
        rem = ~ok
        if not np.any(rem):
            plo = phi = zlo = zhi = np.array([])
            break
        rplo, rphi = plo[rem], phi[rem]
        rzlo, rzhi = zlo[rem], zhi[rem]
        rpm, rzm = pm[rem], zm[rem]
        wp = Ep_b.abs_hi()[rem] * hp[rem]
        wz = Ez_b.abs_hi()[rem] * hz[rem]
        sp = wp >= wz
        plo = np.concatenate([rplo[sp], rpm[sp], rplo[~sp], rplo[~sp]])
        phi = np.concatenate([rpm[sp], rphi[sp], rphi[~sp], rphi[~sp]])
        zlo = np.concatenate([rzlo[sp], rzlo[sp], rzlo[~sp], rzm[~sp]])
        zhi = np.concatenate([rzhi[sp], rzhi[sp], rzm[~sp], rzhi[~sp]])
    require(len(plo) == 0, f"DC(3/4) {kname} mode={mode} unresolved")
    return min_v, boxes


def verify_dc34_iv(bid: str, kname: str, p_lo_f: Fraction, p_hi_f: Fraction) -> tuple[float, float, float, float, float, int]:
    """Certify theta1 > 0, theta2 > 0, E'' > 0 near p & 1-p, and E > 0 elsewhere for ALL p in [p_lo, p_hi], t in [0, 1]."""
    p_lo_e = math.nextafter(float(p_lo_f), -math.inf)
    p_hi_e = math.nextafter(float(p_hi_f), math.inf)
    n_chunks = max(2, int(math.ceil((p_hi_e - p_lo_e) / max(0.004, p_lo_e * 0.25))))
    p_chunks = np.linspace(p_lo_e, p_hi_e, n_chunks + 1)
    min_th1, min_th2, min_e2_c1, min_e2_c2, min_out = float("inf"), float("inf"), float("inf"), float("inf"), float("inf")
    band_boxes = 0

    for ic in range(n_chunks):
        p0, p1 = float(p_chunks[ic]), float(p_chunks[ic + 1])
        pe = np.linspace(p0, p1, 17)
        pl_a, ph_a = pe[:-1], pe[1:]
        pm_a = 0.5 * (pl_a + ph_a)
        hp_a = _up(np.maximum(pm_a - pl_a, ph_a - pm_a))
        dp_a = IV(-hp_a, hp_a)
        mj = dc_coeffs_jet_iv(kname, IV(pm_a, pm_a))
        bj = dc_coeffs_jet_iv(kname, IV(pl_a, ph_a))
        th1_c = mj[0][0] + bj[0][1] * dp_a
        th2_c = mj[1][0] + bj[1][1] * dp_a
        require(bool(np.all(th1_c.lo > 0.0)) and bool(np.all(th2_c.lo > 0.0)), f"{bid}: DC(3/4) theta1/theta2 <= 0")
        min_th1 = min(min_th1, float(np.min(th1_c.lo)))
        min_th2 = min(min_th2, float(np.min(th2_c.lo)))
        th1_env = IV(float(np.min(th1_c.lo)), float(np.max(th1_c.hi)))
        th2_env = IV(float(np.min(th2_c.lo)), float(np.max(th2_c.hi)))

        eps_c = min(p0 / 3.0, (0.5 - p1) / 3.0, 0.025)
        c1_lo, c1_hi = p0 - eps_c, p1 + eps_c
        c2_lo, c2_hi = 1.0 - p1 - eps_c, 1.0 - p0 + eps_c

        for idx_c, (a0, a1) in enumerate([(c1_lo, c1_hi), (c2_lo, c2_hi)]):
            edges = np.linspace(a0, a1, 33)
            zlo, zhi = edges[:-1], edges[1:]
            for _ in range(16):
                if len(zlo) == 0:
                    break
                t_iv = IV(zlo, zhi)
                H_d2 = -(C_3_4 * (IV(1.0) - t_iv).pow_m54())
                E_d2 = H_d2 - th1_env * G_jet_iv(kname, t_iv)[2] - th2_env * G_jet_iv(kname, IV(1.0) - t_iv)[2]
                ok = E_d2.lo > 0.0
                if np.any(ok):
                    mv = float(np.min(E_d2.lo[ok]))
                    if idx_c == 0:
                        min_e2_c1 = min(min_e2_c1, mv)
                    else:
                        min_e2_c2 = min(min_e2_c2, mv)
                    band_boxes += int(np.sum(ok))
                rem = ~ok
                if not np.any(rem):
                    zlo = zhi = np.array([])
                    break
                zm = 0.5 * (zlo[rem] + zhi[rem])
                zlo = np.concatenate([zlo[rem], zm])
                zhi = np.concatenate([zm, zhi[rem]])
            require(len(zlo) == 0, f"{bid}: DC(3/4) E'' <= 0 on contact {idx_c}")

        mv_m, bx_m = _check_dc_2d_region(kname, "t", p0, p1, c1_hi, c2_lo, 4, 24)
        mv_l, bx_l = _check_dc_2d_region(kname, "u", p0, p1, 0.0, math.nextafter(math.sqrt(c1_lo), math.inf), 4, 16)
        mv_r, bx_r = _check_dc_2d_region(kname, "w", p0, p1, 0.0, math.nextafter((1.0 - c2_hi) ** 0.25, math.inf), 4, 16)
        min_out = min(min_out, mv_m, mv_l, mv_r)
        band_boxes += bx_m + bx_l + bx_r
    return min_th1, min_th2, min_e2_c1, min_e2_c2, min_out, band_boxes


# ---------------------------------------------------------------------------
# 3. VERIFY ALL 19 PROP-1 BANDS: GATE, NORM, CONTINUOUS BASE, IV CLOSURE, PAIR, IV DC(3/4)
# ---------------------------------------------------------------------------
def verify_prop1_bands(cert: dict[str, Any]) -> None:
    n_bands = len(cert["prop1_bands"])
    print(f"[3/4] Verifying all {n_bands} Prop-1 bands (exact Gate/Norm + continuous-p Base + 2D IV Closure + 3D IV Pair + 2D IV DC(3/4))...")
    masks_cache = {}
    for nb in (3, 4, 5):
        ms = gen_monotone_masks(nb)
        N = 1 << nb
        pop = np.array([bin(x).count("1") for x in range(N)], dtype=np.int32)
        dist = np.array([[pop[x ^ y] for y in range(N)] for x in range(N)], dtype=np.int32)
        F_mat = np.array([[(m >> y) & 1 for y in range(N)] for m in ms], dtype=np.float64)
        ws = np.array([bin(m).count("1") for m in ms], dtype=np.int32)
        masks_cache[nb] = (ms, N, dist, F_mat, ws)

    # Pre-group F_{1/2} bands sharing identical (kernel, d_slope, phi, eta, mu) over their exact union [min p_lo, max p_hi]
    pair_groups: dict[tuple[str, str, str, str, str], tuple[list[str], Fraction, Fraction]] = {}
    for b in cert["prop1_bands"]:
        if b["kernel"] == "G_bare75":
            continue
        key = (b["kernel"], b["d_slope"], b["phi"], b["eta"], b["mu"])
        plo_g, phi_g = parse_frac(b["p_lo"]), parse_frac(b["p_hi"])
        if key not in pair_groups:
            pair_groups[key] = ([b["band_id"]], plo_g, phi_g)
        else:
            ids0, lo0, hi0 = pair_groups[key]
            pair_groups[key] = (ids0 + [b["band_id"]], min(lo0, plo_g), max(hi0, phi_g))
    pair_cache: dict[tuple[str, str, str, str, str], tuple[float, int]] = {}

    total_clos_boxes = 0
    total_pair_boxes = 0
    total_dc_boxes = 0

    for b in cert["prop1_bands"]:
        bid = b["band_id"]
        kname = b["kernel"]
        d_f = parse_frac(b["d_slope"])
        p_lo_f, p_hi_f = parse_frac(b["p_lo"]), parse_frac(b["p_hi"])
        phi_f, eta_f = parse_frac(b["phi"]), parse_frac(b["eta"])
        mu_f = parse_frac(b["mu"])
        kap_lo_f, kap_hi_f = parse_frac(b["kappa_lo"]), parse_frac(b["kappa_hi"])
        kmin_f, kmax_f = parse_frac(b["k_min"]), parse_frac(b["k_max"])
        h = int(b["h"])
        nums = list(b["cheb_numerators"])
        den = int(b["cheb_denom"])

        # 3A. Exact rational Gate check
        max_phi = max(phi_f, 1 - phi_f)
        require(1 - max_phi / eta_f > 0, f"{bid}: linear gate part <= 0")
        require((1 - max_phi / eta_f) ** 2 * eta_f > (kmax_f ** 2) * max(kap_lo_f, kap_hi_f), f"{bid}: exact squared gate failed")

        # 3B. Exact rational Profile Normalization B(0)=1, B(-1)=0, B(1)=0
        require(eval_cheb_poly_exact(Fraction(0), nums, den) == Fraction(1), f"{bid}: B(0) != 1")
        require(eval_cheb_poly_exact(Fraction(-1), nums, den) == Fraction(0), f"{bid}: B(-1) != 0")
        require(eval_cheb_poly_exact(Fraction(1), nums, den) == Fraction(0), f"{bid}: B(+1) != 0")

        # 3C. Rigorous continuous-p exhaustive (h-1)-bit monotone base verification
        min_base = verify_base_continuous_p(bid, kname, h, p_lo_f, p_hi_f, nums, den, masks_cache)

        # 3D. Rigorous 2D outward-rounded IEEE-754 interval proof of Closure across ALL [-1, 1] x [0, b_h(m)]
        min_clos, min_pos, clos_boxes = verify_closure_iv(
            bid, h, nums, den, phi_f, eta_f, kap_lo_f, kmin_f, kap_hi_f, kmax_f
        )
        total_clos_boxes += clos_boxes

        # 3E. Rigorous domain-wide interval pair inequality + band k(p) & coupled sqrt(kappa(p)) chord
        p_lo, p_hi = float(p_lo_f), float(p_hi_f)
        if mu_f > 0:
            kmin_iv, kmax_iv = IV.from_frac(kmin_f), IV.from_frac(kmax_f)
            kaplo_iv, kaphi_iv = IV.from_frac(kap_lo_f), IV.from_frac(kap_hi_f)
            sk_lo_iv, sk_hi_iv = kaplo_iv.sqrt(), kaphi_iv.sqrt()
            mu_iv, d_iv = IV.from_frac(mu_f), IV.from_frac(d_f)
            p_edges = np.linspace(math.nextafter(p_lo, -math.inf), math.nextafter(p_hi, math.inf), 513)
            pl_a, ph_a = p_edges[:-1], p_edges[1:]
            for _ in range(18):
                if len(pl_a) == 0:
                    break
                p_sub = IV(pl_a, ph_a)
                c_sub = C_1_2 * (G_val_iv(kname, p_sub) + G_val_iv(kname, IV(1.0) - p_sub))
                k_sub = (IV(2.0) * c_sub) / d_iv
                kap_sub = (mu_iv * IV(4.0) * p_sub * (IV(1.0) - p_sub)) / c_sub.sq()
                t_chord = (k_sub - kmin_iv) / (kmax_iv - kmin_iv)
                sk_chord = sk_lo_iv + t_chord * (sk_hi_iv - sk_lo_iv)
                ok_c = (k_sub.lo >= kmin_iv.lo) & (k_sub.hi <= kmax_iv.hi) & (kap_sub.sqrt().lo >= sk_chord.hi)
                rem_c = ~ok_c
                if not np.any(rem_c):
                    pl_a = ph_a = np.array([])
                    break
                pm_c = 0.5 * (pl_a[rem_c] + ph_a[rem_c])
                pl_a = np.concatenate([pl_a[rem_c], pm_c])
                ph_a = np.concatenate([pm_c, ph_a[rem_c]])
            require(len(pl_a) == 0, f"{bid}: k(p) or sqrt(kappa(p)) coupled chord check failed")

            pkey = (b["kernel"], b["d_slope"], b["phi"], b["eta"], b["mu"])
            if pkey not in pair_cache:
                g_ids, g_plo, g_phi = pair_groups[pkey]
                require(p_lo_f >= g_plo and p_hi_f <= g_phi, f"{bid}: pair group interval mismatch")
                min_pair_iv, p_boxes = verify_pair_fhalf_iv("+".join(g_ids), kname, d_f, phi_f, eta_f, mu_f, g_plo, g_phi)
                pair_cache[pkey] = (min_pair_iv, p_boxes)
                total_pair_boxes += p_boxes
                pair_tag = f"iv_pair>={min_pair_iv:.2e}({p_boxes:5d}b)"
            else:
                min_pair_iv, p_boxes = pair_cache[pkey]
                pair_tag = f"iv_pair>={min_pair_iv:.2e}(union)"
        else:
            mp.iv.dps = 30
            p_h_iv = frac_mp_iv(p_hi_f)
            c_h_iv = ((1 - p_h_iv) ** (mp.iv.mpf(3) / 4) - (1 - p_h_iv) + p_h_iv ** (mp.iv.mpf(3) / 4) - p_h_iv) / 2
            k_h_iv = 2 * c_h_iv / frac_mp_iv(d_f)
            require(float(k_h_iv.b) <= float(frac_mp_iv(kmax_f).a), f"{bid}: R3b_1 k(p_hi) > k_max")
            min_pair_iv, p_boxes = verify_pair_r3b1_iv(bid, phi_f, eta_f, kap_lo_f, p_hi_f)
            total_pair_boxes += p_boxes
            pair_tag = f"iv_pair>={min_pair_iv:.2e}({p_boxes:5d}b)"

        # 3F. Rigorous 2D adaptive (p, z) outward-rounded IEEE-754 interval DC(3/4) check
        dc_str = "ZERO_TRANSFER"
        if kname != "G_bare75":
            th1_lb, th2_lb, e2c1, e2c2, e_ext, dc_boxes = verify_dc34_iv(bid, kname, p_lo_f, p_hi_f)
            total_dc_boxes += dc_boxes
            dc_str = f"IV DC(3/4) th1>={th1_lb:.3f} th2>={th2_lb:.4f} E''>={min(e2c1,e2c2):.3f} E_ext>={e_ext:.1e} ({dc_boxes}b)"

        print(
            f"  PASS {bid:6s} (h={h}, {len(masks_cache[h-1][0]):4d}f): "
            f"iv_base>={min_base:+.5f} iv_clos>={min_clos:+.5f}({clos_boxes:4d}b) {pair_tag} | {dc_str}"
        )
    print(
        f"  TOTAL Prop-1 interval enclosures: {total_clos_boxes} closure boxes, "
        f"{total_pair_boxes} pair boxes, {total_dc_boxes} DC(3/4) boxes."
    )


# ---------------------------------------------------------------------------
# 4. NEGATIVE CONTROL + MANIFEST + LEAN PARITY & HYGIENE
# ---------------------------------------------------------------------------
def verify_negative_control_and_manifest(cert: dict[str, Any], cert_sha: str) -> None:
    print("[4/4] Negative control + MANIFEST.sha256 + AlphaStability34.lean parity & hygiene...")
    # Negative control: perturb R3b_1 kappa_lo downward to 0 and confirm closure prover rejects!
    b0 = cert["prop1_bands"][-1]
    caught = False
    try:
        verify_closure_iv(
            "NEG_CTRL",
            int(b0["h"]),
            list(b0["cheb_numerators"]),
            int(b0["cheb_denom"]),
            parse_frac(b0["phi"]),
            parse_frac(b0["eta"]),
            Fraction(1, 10),
            parse_frac(b0["k_min"]),
            Fraction(1, 10),
            parse_frac(b0["k_max"]),
        )
    except RuntimeError:
        caught = True
    require(caught, "Negative control failed: invalid closure certificate was not rejected!")

    # Second negative control: perturb R3b_1 pair kappa upward to 11/10 and confirm 3E pair prover rejects!
    caught_pair = False
    try:
        verify_pair_r3b1_iv("NEG_PAIR", parse_frac(b0["phi"]), parse_frac(b0["eta"]), Fraction(11, 10), parse_frac(b0["p_hi"]))
    except RuntimeError:
        caught_pair = True
    require(caught_pair, "Negative control failed: invalid 3E pair certificate was not rejected!")

    lean_path = CERT_DIR / "AlphaStability34.lean"
    require(lean_path.is_file(), f"Missing {lean_path}")
    lean_src = lean_path.read_text(encoding="utf-8")
    expected_pin = f'def certificatesJsonSha256 : String := "{cert_sha}"'
    require(expected_pin in lean_src, "Lean file certificatesJsonSha256 does not match certificates.json!")
    for tok in ("native_decide", "ofReduceBool", "import Mathlib", "import Std"):
        require(tok not in lean_src, f"Forbidden token in {lean_path.name}: {tok}")
    for lineno, line in enumerate(lean_src.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("--") or stripped.startswith("/-") or stripped.startswith("*"):
            continue
        for kw in ("sorry", "admit", "axiom "):
            require(
                not (kw in stripped and not stripped.startswith("#print axioms")),
                f"Forbidden Lean keyword {kw!r} at {lean_path.name}:{lineno}: {stripped}",
            )

    manifest_path = CERT_DIR / "MANIFEST.sha256"
    if manifest_path.is_file():
        checked = 0
        for line in manifest_path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            expected_hash, fname = line.split(None, 1)
            target = CERT_DIR / fname.strip()
            require(target.is_file(), f"Manifest target missing: {fname}")
            actual_hash = hashlib.sha256(target.read_bytes()).hexdigest()
            require(actual_hash == expected_hash, f"SHA-256 mismatch for {fname}: expected {expected_hash}, got {actual_hash}")
            checked += 1
        require(checked >= 5, f"Manifest too small ({checked} entries)")
        print(f"  PASS: Negative control OK + MANIFEST.sha256 ({checked} files) + AlphaStability34.lean SHA-256 parity & hygiene OK.")
    else:
        raise RuntimeError(f"Missing {manifest_path}")


def main() -> None:
    t0 = time.time()
    raw = CERT_PATH.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    print(f"Verifying {CERT_PATH.name} (SHA-256: {sha[:16]}...)")
    verify_stitching(cert)
    verify_regime1(cert)
    verify_prop1_bands(cert)
    verify_negative_control_and_manifest(cert, sha)
    print(f"\nALL INDEPENDENT CHECKS PASSED 100% in {time.time() - t0:.2f}s (Unconditional Asymmetric alpha = 3/4 across all rho in [0, 1]).")


if __name__ == "__main__":
    main()
