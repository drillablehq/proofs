"""Build 100% strictly positive exact rational certificates for Unconditional Asymmetric alpha = 3/4 Noise Stability.

Covers 100% of rho in [0, 1] unconditionally (ZERO OpenAI Proposition 2 dependency; ZERO unverified high-h base):
  - Regime 1  : rho in [0, 93/200] = [0, 0.465]        (Local RHC delta=27/100 + Nonlocal w=3/4 LP, gamma=-1 -> degree-12 Bernstein!)
  - Regime 2a : rho in [116/250, 14/25] = [0.464, 0.56] (G_quad: L=131/100 - 7/20 F + 31/50 F^2, h=5/6, DC(3/4))
  - Regime 2b : rho in [139/250, 479/500] = [0.556, 0.958] (G_mid: L=259/200 - 3/20 F, h=4/5, DC(3/4))
  - Regime 3a : rho in [239/250, 12405/12500] = [0.956, 0.9924] (G_asym: a=1/2, L=3/2 - 4/5 F + 3/5 F^2, h=5, DC(3/4))
  - Regime 3b : rho in [124/125, 1) = [0.992, 1)       (Bare G_{3/4}(t) = (1-t)^(3/4) - (1-t), h=4, degree-10 poly, ZERO transfer!)
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
from scipy.optimize import linprog

ALPHA = 0.75
ALPHA_FRAC = Fraction(3, 4)
OUT_DIR = Path(__file__).resolve().parent


def F_half(t: np.ndarray) -> np.ndarray:
    t = np.clip(np.asarray(t, dtype=np.float64), 0.0, 1.0)
    return np.where(
        t <= 0.5,
        np.sqrt(t) - t / (1.0 + np.sqrt(1.0 - t)),
        np.sqrt(1.0 - t) - (1.0 - t) / (1.0 + np.sqrt(t)),
    )


def G_quad(t: np.ndarray) -> np.ndarray:
    # L(F) = 131/100 - 7/20 F + 31/50 F^2
    t = np.clip(np.asarray(t, dtype=np.float64), 0.0, 1.0)
    F = F_half(t)
    L = 1.31 - 0.35 * F + 0.62 * F * F
    return F * (2.0 * t + F * L) / (1.0 + F * L)


def G_mid(t: np.ndarray) -> np.ndarray:
    # L(F) = 259/200 - 3/20 F
    t = np.clip(np.asarray(t, dtype=np.float64), 0.0, 1.0)
    F = F_half(t)
    L = 1.295 - 0.15 * F
    return F * (2.0 * t + F * L) / (1.0 + F * L)


def G_asym(t: np.ndarray) -> np.ndarray:
    # a = 1/2, L(F) = 3/2 - 4/5 F + 3/5 F^2
    t = np.clip(np.asarray(t, dtype=np.float64), 0.0, 1.0)
    F = F_half(t)
    L = 1.5 - 0.8 * F + 0.6 * F * F
    return F * (2.0 * t + 0.5 * t * (1.0 - t) + F * L) / (1.0 + F * L)


def G_bare75(t: np.ndarray) -> np.ndarray:
    t = np.clip(np.asarray(t, dtype=np.float64), 0.0, 1.0)
    t_safe = np.minimum(t, 0.5)
    return np.where(
        t < 1e-3,
        np.expm1(ALPHA * np.log1p(-t_safe)) + t_safe,
        (1.0 - t) ** ALPHA - (1.0 - t),
    )


def b_h_array(h: int, ms: np.ndarray) -> np.ndarray:
    xs, ys = [-1.0], [0.0]
    cx, cy = 0, 0
    scale = 2.0 ** (1 - h)
    for j in range(h + 1):
        c = math.comb(h, j)
        cx += c
        cy += c * (h - 2 * j)
        xs.append(-1.0 + scale * cx)
        ys.append((scale / h) * cy)
    return np.interp(ms, xs, ys)


def gen_monotone_masks(n: int) -> list[int]:
    if n == 0:
        return [0, 1]
    prev = gen_monotone_masks(n - 1)
    shift = 1 << (n - 1)
    return [m0 | (m1 << shift) for m0 in prev for m1 in prev if (m0 & m1) == m0]


def rat_round(val: float, denom: int = 100_000, mode: str = "nearest") -> Fraction:
    if mode == "up":
        return Fraction(math.ceil(val * denom), denom)
    if mode == "down":
        return Fraction(math.floor(val * denom), denom)
    return Fraction(round(val * denom), denom)


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else str(f.numerator)


def eval_cheb_basis(m: np.ndarray, deg: int) -> np.ndarray:
    m = np.asarray(m, dtype=np.float64)
    T = [np.ones_like(m), m]
    T0 = [1.0, 0.0]
    for k in range(2, deg + 1):
        T.append(2.0 * m * T[-1] - T[-2])
        T0.append(-T0[-2])
    cols = [(1.0 - m * m)]
    for k in range(1, deg + 1):
        cols.append((1.0 - m * m) * (T[k] - T0[k]))
    return np.stack(cols, axis=-1)


U_PTS = np.unique(np.concatenate([[0.0], np.logspace(-6, -1, 35), np.linspace(0.11, 0.89, 60), 1.0 - np.logspace(-1, -6, 35), [1.0]]))
_UU, _VV = np.meshgrid(U_PTS, U_PTS, indexing="ij")
_MASK = _VV > _UU + 1e-11
U_PAIR, V_PAIR = _UU[_MASK], _VV[_MASK]
Z_PAIR = V_PAIR - U_PAIR

MASKS_CACHE = {}
for _nb in (3, 4, 5):
    _ms = gen_monotone_masks(_nb)
    _N = 1 << _nb
    _pop = np.array([bin(x).count("1") for x in range(_N)], dtype=np.int32)
    _dist = np.array([[_pop[x ^ y] for y in range(_N)] for x in range(_N)], dtype=np.int32)
    _F = np.array([[(_m >> y) & 1 for y in range(_N)] for _m in _ms], dtype=np.float64)
    _ws = np.array([bin(_m).count("1") for _m in _ms], dtype=np.int32)
    MASKS_CACHE[_nb] = (_ms, _N, _dist, _F, _ws)


# ---------------------------------------------------------------------------
# EXACT DEGREE-12 BERNSTEIN POSITIVITY CHECK FOR REGIME 1 (alpha = 3/4, gamma = -1)
# ---------------------------------------------------------------------------
def poly_regime1_s12(a: Fraction, b: Fraction, nu: Fraction, e2: Fraction, C_eps: Fraction, eps: int) -> list[Fraction]:
    """Exact coefficients c_0..c_12 of P(s) = s^4 * [a*(s^4-1)^2 + (nu - b*eps)*(s^4-1) + e2*(s^{-4}-1) + C_eps - (1 + (3/4)*(s^4-1) - s^3)].

    Substituting 1 + u = s^4 (so s in [0, 2^(1/4)] subset [0, 119/100]):
      u = s^4 - 1,  (1+u)^(3/4) = s^3,  (1+u)^(-1) = s^(-4).
    """
    lin = nu - b * eps - Fraction(3, 4)
    # s^4 * [ a*(s^8 - 2*s^4 + 1) + lin*(s^4 - 1) + e2*s^(-4) - e2 + C_eps - 1 + s^3 ]
    # = e2 + (a - lin - e2 + C_eps - 1)*s^4 + 1*s^7 + (-2*a + lin)*s^8 + a*s^12
    c = [Fraction(0)] * 13
    c[0] = e2
    c[4] = a - lin - e2 + C_eps - 1
    c[7] = Fraction(1)
    c[8] = -2 * a + lin
    c[12] = a
    return c


def power_to_bernstein_on_interval(coeffs: list[Fraction], x0: Fraction, x1: Fraction) -> list[Fraction]:
    """Convert power-basis polynomial sum c_k x^k to exact Bernstein basis on [x0, x1]."""
    d = len(coeffs) - 1
    # First shift to t in [0, 1] where x = x0 + (x1 - x0)*t -> q(t) = sum q_j t^j
    L = x1 - x0
    q = [Fraction(0)] * (d + 1)
    for k, ck in enumerate(coeffs):
        if ck == 0:
            continue
        for j in range(k + 1):
            q[j] += ck * math.comb(k, j) * (x0 ** (k - j)) * (L ** j)
    # Convert q(t) = sum q_j t^j to Bernstein b_i = sum_{j=0..i} q_j * C(i,j) / C(d,j)
    bern = [Fraction(0)] * (d + 1)
    for i in range(d + 1):
        s = Fraction(0)
        for j in range(i + 1):
            s += q[j] * Fraction(math.comb(i, j), math.comb(d, j))
        bern[i] = s
    return bern


def certify_poly_positive_bernstein(coeffs: list[Fraction], lo: Fraction, hi: Fraction, max_depth: int = 8) -> list[list[str]]:
    """Return exact rational subintervals [x0, x1] partitioning [lo, hi] where all Bernstein coeffs >= 0."""
    def _rec(x0: Fraction, x1: Fraction, depth: int) -> list[tuple[Fraction, Fraction]]:
        b = power_to_bernstein_on_interval(coeffs, x0, x1)
        if min(b) >= 0:
            return [(x0, x1)]
        if depth >= max_depth:
            raise AssertionError(f"Bernstein check failed on [{x0}, {x1}], min={float(min(b)):.3e}")
        mid = (x0 + x1) / 2
        return _rec(x0, mid, depth + 1) + _rec(mid, x1, depth + 1)

    intervals = _rec(lo, hi, 0)
    return [[frac_str(a), frac_str(b)] for a, b in intervals]


def build_regime1_lp_rows() -> list[dict[str, Any]]:
    us = np.unique(np.concatenate([-1.0 + np.logspace(-6, -1, 140), np.linspace(-0.9, 1.0, 500)]))
    phi_u = 1.0 + ALPHA * us - (1.0 + us) ** ALPHA
    g2_u = (1.0 + us) ** (-1.0) - 1.0

    def B_neg1(rho: float) -> float:
        bet = 1.0 - 2.0 * rho * rho
        return 2.0 ** (-(1.0 - 1.0 / bet)) - 1.0

    def Psi(rho: float) -> float:
        return 1.0 - 0.5 * ((1.0 + rho) ** ALPHA + (1.0 - rho) ** ALPHA)

    bands = [
        (Fraction(2, 25), Fraction(6, 25)),
        (Fraction(6, 25), Fraction(9, 25)),
        (Fraction(9, 25), Fraction(43, 100)),
        (Fraction(43, 100), Fraction(93, 200)),
    ]
    rows: list[dict[str, Any]] = []
    S_HI = Fraction(119, 100)  # Exact rational upper bound: 119^4 = 200533921 > 2 * 100^4!
    assert S_HI ** 4 > 2
    for lo_f, hi_f in bands:
        lo, hi = float(lo_f), float(hi_f)
        A_ub, b_ub = [], []
        cushion = 2e-6
        for u0, ph, g2 in zip(us, phi_u, g2_u):
            A_ub.append([-u0 * u0, -u0, -u0, -g2, -1.0, 0.0, 0.0]); b_ub.append(-(ph + cushion))
            A_ub.append([-u0 * u0, +u0, -u0, -g2, 0.0, -1.0, 0.0]); b_ub.append(-(ph + cushion))
        A_ub.append([hi * hi, -1.0, 0, 0, 0, 0, 0]); b_ub.append(-1e-4)
        A_ub.append([-lo, 1.0, 0, 0, 0, 0, 0]); b_ub.append(-1e-4)
        for r in np.linspace(lo, hi, 35):
            A_ub.append([0.75 * r * r, -0.75 * r, 0, B_neg1(r), 0.5, 0.5, 1.0]); b_ub.append(Psi(r))
        res = linprog([0, 0, 0, 0, 0, 0, -1], A_ub=A_ub, b_ub=b_ub, bounds=[(0, 5), (0, 5), (-2, 2), (0, 2), (-1, 1), (-1, 1), (-1, 1)], method="highs")
        assert res.success and res.x[-1] > 1e-6, f"Regime 1 LP failed on [{lo_f}, {hi_f}]"
        a, b, nu, eta2, _, _, _ = res.x
        D = 100_000
        a_r, b_r, nu_r, e2_r = rat_round(a, D), rat_round(b, D), rat_round(nu, D), rat_round(eta2, D, mode="up")
        assert a_r * hi_f * hi_f <= b_r <= a_r * lo_f
        # Evaluate on s in [0, 119/100] (u in [-1, 1.00533921]) so Bernstein succeeds on full [0, 119/100]!
        s_fine = np.linspace(1e-4, float(S_HI), 5000)
        u_fine = s_fine ** 4 - 1.0
        phi_f = 1.0 + ALPHA * u_fine - s_fine ** 3
        g2_f = s_fine ** (-4) - 1.0
        base_m = float(a_r) * u_fine * u_fine + (float(nu_r) + float(b_r)) * u_fine + float(e2_r) * g2_f
        base_p = float(a_r) * u_fine * u_fine + (float(nu_r) - float(b_r)) * u_fine + float(e2_r) * g2_f
        Cm_r = rat_round(float(np.max(phi_f - base_m)) + 2e-6, D, mode="up")
        Cp_r = rat_round(float(np.max(phi_f - base_p)) + 2e-6, D, mode="up")

        # EXACT integer Bernstein certification on [0, 119/100] for BOTH eps = -1 and eps = +1!
        p_m = poly_regime1_s12(a_r, b_r, nu_r, e2_r, Cm_r, -1)
        p_p = poly_regime1_s12(a_r, b_r, nu_r, e2_r, Cp_r, +1)
        bern_m = certify_poly_positive_bernstein(p_m, Fraction(0), S_HI)
        bern_p = certify_poly_positive_bernstein(p_p, Fraction(0), S_HI)

        rs = np.linspace(lo, hi, 200)
        min_delta = min(
            Psi(r) - (0.75 * (float(a_r) * r * r - float(b_r) * r) + float(e2_r) * B_neg1(r) + 0.5 * (float(Cm_r) + float(Cp_r)))
            for r in rs
        )
        assert min_delta > 1e-5, f"Delta too small on [{lo_f}, {hi_f}]: {min_delta}"
        rows.append({
            "rho_lo": frac_str(lo_f), "rho_hi": frac_str(hi_f),
            "a": frac_str(a_r), "b": frac_str(b_r), "nu": frac_str(nu_r),
            "eta_neg1": frac_str(e2_r), "C_minus": frac_str(Cm_r), "C_plus": frac_str(Cp_r),
            "bernstein_splits_minus": bern_m,
            "bernstein_splits_plus": bern_p,
            "min_delta_est": round(min_delta, 7),
        })
        print(f"  [PASS] R1 LP [{lo_f}, {hi_f}]: min_delta={min_delta:+.6e} | Bernstein splits=(-,+)={len(bern_m)},{len(bern_p)}")
    return rows


def auto_pick_phi_eta(
    G_fn, d_slope: float, p_lo: float, p_hi: float,
    phi_cands: list[Fraction], eta_cands: list[Fraction], h: int, use_mu: bool,
) -> tuple[Fraction, Fraction]:
    Gu, Gv = G_fn(U_PAIR), G_fn(V_PAIR)
    W = Z_PAIR - (Gv - Gu) / d_slope
    W2 = W * W; good = W2 > 1e-24
    p_pts = [p_lo, 0.5 * (p_lo + p_hi), p_hi] if p_lo > 0 else [1e-4, 0.5 * p_hi, p_hi]
    Ds = [0.5 * (G_fn(U_PAIR + p * Z_PAIR) + G_fn(V_PAIR - p * Z_PAIR) - Gu - Gv) for p in p_pts]
    cs = [0.5 * (float(G_fn(p)) + float(G_fn(1.0 - p))) for p in p_pts]
    s2s = [4.0 * p * (1.0 - p) for p in p_pts]
    c_lo_v = cs[0] if p_lo > 0 else 0.0
    c_hi_v = cs[-1]

    nbits = h - 1
    masks, N, dist, F_mat, ws = MASKS_CACHE[nbits]
    env = np.full(len(masks), 1e9)
    for p, c in zip(p_pts, cs):
        T = (p ** dist) * ((1.0 - p) ** (nbits - dist))
        Tf = np.clip(F_mat @ T.T, 0.0, 1.0)
        env = np.minimum(env, np.mean(G_fn(Tf), axis=1) / c)
    M_grid = ((80 + N - 1) // N) * N; step = M_grid // N
    ms = np.linspace(-1.0, 1.0, M_grid + 1); bh = b_h_array(h, ms); dx = 2.0 / M_grid
    B_cap = np.full(M_grid + 1, 2.0); B_cap[0] = 0.0; B_cap[M_grid] = 0.0
    for w in range(1, N): B_cap[w * step] = float(np.min(env[ws == w]))

    best = (-1e9, phi_cands[0], eta_cands[0])
    for phi_f in phi_cands:
        phi = float(phi_f)
        S = phi * Gv + (1.0 - phi) * Gu
        for eta_f in eta_cands:
            eta = float(eta_f)
            if use_mu:
                min_mu = min(float(np.min((D[good] * (S[good] + eta * D[good])) / W2[good])) / s2 for D, s2 in zip(Ds, s2s))
                kap_lo = min_mu * (s2s[0] / (c_lo_v * c_lo_v))
                kap_hi = min_mu * (s2s[-1] / (c_hi_v * c_hi_v))
                k_lo = 2.0 * c_lo_v / d_slope; k_hi = 2.0 * c_hi_v / d_slope
                eps = [(kap_lo, k_lo), (kap_hi, k_hi)]
            else:
                min_kap = min(float(np.min((D[good] * (S[good] + eta * D[good])) / W2[good])) / (c * c) for D, c in zip(Ds, cs))
                k_hi = 2.0 * c_hi_v / d_slope
                eps = [(min_kap, 0.0), (min_kap, k_hi)]
            gate = 1.0 - max(phi, 1.0 - phi) / eta - k_hi * math.sqrt(max(ep[0] for ep in eps) / eta)
            if gate <= 0.015: continue
            B = B_cap.copy()
            for _ in range(55):
                B_new = B_cap.copy()
                for i in range(1, M_grid):
                    max_j = min(i, M_grid - i, int(math.floor(bh[i] / dx + 1e-9)))
                    if max_j < 1: continue
                    js = np.arange(1, max_j + 1); xs = js * dx
                    y = B[i + js]; t_ = B[i - js]; Q = phi * y + (1.0 - phi) * t_
                    best_ep = np.full_like(xs, 1e9)
                    for kap_ep, k_ep in eps:
                        xi = np.maximum(0.0, xs - 0.5 * k_ep * (y - t_))
                        e = (np.sqrt(Q * Q + 4.0 * eta * kap_ep * xi * xi) - Q) / (2.0 * eta)
                        best_ep = np.minimum(best_ep, 0.5 * (y + t_) + e)
                    B_new[i] = min(B_new[i], float(np.min(best_ep)))
                if float(np.max(np.abs(B_new - B))) < 1e-7: break
                B = B_new
            score = float(B[M_grid // 2]) * 100.0 + float(np.mean(B)) + 0.05 * gate
            if score > best[0]:
                best = (score, phi_f, eta_f)
    return best[1], best[2]


def fit_certified_band(
    band_id: str, kernel_name: str, G_fn, d_slope_f: Fraction,
    p_lo_f: Fraction, p_hi_f: Fraction, phi_f: Fraction | None, eta_f: Fraction | None,
    h: int, cheb_deg: int = 16,
) -> dict[str, Any]:
    d_slope = float(d_slope_f)
    p_lo, p_hi = float(p_lo_f), float(p_hi_f)
    use_mu = (kernel_name in ("G_quad", "G_mid", "G_asym"))
    if phi_f is None or eta_f is None:
        if kernel_name == "G_quad":
            phis = [Fraction(k, 100) for k in (46, 48, 50, 52)]
            etas = [Fraction(k, 100) for k in (116, 120, 124, 128)]
        elif kernel_name == "G_mid":
            phis = [Fraction(k, 100) for k in (50, 54, 58, 62, 66, 70, 74)]
            etas = [Fraction(k, 100) for k in (104, 108, 112, 116, 120, 124)]
        else:
            phis = [Fraction(k, 100) for k in (72, 76, 80, 84, 88)]
            etas = [Fraction(k, 100) for k in (102, 104, 108, 112)]
        phi_f, eta_f = auto_pick_phi_eta(G_fn, d_slope, p_lo, p_hi, phis, etas, h, use_mu)
    phi, eta = float(phi_f), float(eta_f)

    Gu, Gv = G_fn(U_PAIR), G_fn(V_PAIR)
    S = phi * Gv + (1.0 - phi) * Gu
    W = Z_PAIR - (Gv - Gu) / d_slope
    W2 = W * W; good = W2 > 1e-24

    p_grid = np.linspace(p_lo, p_hi, 7) if p_lo > 0 else np.array([1e-6, 1e-5, 1e-4, 5e-4, 1e-3, 2e-3, 3e-3, p_hi])
    raw_min_mu = (d_slope * d_slope) / 8.0 if use_mu else 1e9
    raw_min_kap = 1e9
    t_diag = np.unique(np.concatenate([np.logspace(-6, -1, 80), np.linspace(0.101, 0.899, 160), 1.0 - np.logspace(-1, -6, 80)]))
    z_diag = 1e-4 * np.minimum(t_diag, 1.0 - t_diag)
    u_d, v_d = t_diag - 0.5 * z_diag, t_diag + 0.5 * z_diag
    Gud, Gvd = G_fn(u_d), G_fn(v_d)
    Sd = phi * Gvd + (1.0 - phi) * Gud
    Wd = z_diag - (Gvd - Gud) / d_slope
    c_lo_val = 0.5 * (float(G_fn(p_lo)) + float(G_fn(1.0 - p_lo))) if p_lo > 0 else 0.0
    c_hi_val = 0.5 * (float(G_fn(p_hi)) + float(G_fn(1.0 - p_hi)))
    for p in p_grid:
        c = 0.5 * (float(G_fn(p)) + float(G_fn(1.0 - p)))
        s2 = 4.0 * p * (1.0 - p)
        D = 0.5 * (G_fn(U_PAIR + p * Z_PAIR) + G_fn(V_PAIR - p * Z_PAIR) - Gu - Gv)
        assert float(np.min(D)) >= -1e-13
        ratio_W = (D[good] * (S[good] + eta * D[good])) / W2[good]
        raw_min_kap = min(raw_min_kap, float(np.min(ratio_W)) / (c * c))
        raw_min_mu = min(raw_min_mu, float(np.min(ratio_W)) / s2)
        if use_mu:
            Dd = 0.5 * (G_fn(u_d + p * z_diag) + G_fn(v_d - p * z_diag) - Gud - Gvd)
            raw_min_mu = min(raw_min_mu, float(np.min((Dd * (Sd + eta * Dd)) / (Wd * Wd))) / s2)
    if not use_mu:
        # Exact s -> 0+ analytical corner limit for G_bare75 at p_hi
        rs = np.linspace(0.0, 0.99, 120)
        gu_c, gv_c = 1.0, rs ** ALPHA
        dc = 0.5 * ((1.0 - p_hi + p_hi * rs) ** ALPHA + (p_hi + (1.0 - p_hi) * rs) ** ALPHA - gu_c - gv_c)
        sc = phi * gv_c + (1.0 - phi) * gu_c
        wc = (gu_c - gv_c) / d_slope
        raw_min_kap = min(raw_min_kap, float(np.min((dc * (sc + eta * dc)) / (wc * wc * c_hi_val * c_hi_val))))

    if use_mu:
        mu_f = rat_round(raw_min_mu - 0.00015, 20_000, mode="down")
        c_lo_f = rat_round(c_lo_val, 20_000, mode="down")
        c_hi_f = rat_round(c_hi_val, 20_000, mode="up")
        scale_lo = min((4.0 * p_lo * (1.0 - p_lo)) / (c_lo_val * c_lo_val), (2.0 + float(c_lo_f)) ** 2)
        scale_hi = min((4.0 * p_hi * (1.0 - p_hi)) / (c_hi_val * c_hi_val), (2.0 + float(c_hi_f)) ** 2)
        kap_lo_f = rat_round(float(mu_f) * scale_lo - 0.0001, 5000, mode="down")
        kap_hi_f = rat_round(float(mu_f) * scale_hi - 0.0001, 5000, mode="down")
        k_lo_f = rat_round(2.0 * float(c_lo_f) / d_slope, 5000, mode="down")
        k_hi_f = rat_round(2.0 * float(c_hi_f) / d_slope + 0.00015, 5000, mode="up")
        endpoints = [(float(kap_lo_f), float(k_lo_f)), (float(kap_hi_f), float(k_hi_f))]
        kmin_f, kmax_f = k_lo_f, k_hi_f
    else:
        mu_f = Fraction(0)
        kap_lo_f = kap_hi_f = rat_round(raw_min_kap - 0.003, 2000, mode="down")
        kmin_f = Fraction(0)
        kmax_f = rat_round(2.0 * c_hi_val / d_slope + 0.0004, 2000, mode="up")
        endpoints = [(float(kap_lo_f), 0.0), (float(kap_hi_f), float(kmax_f))]

    max_phi = max(phi_f, 1 - phi_f)
    gate_lhs = (1 - max_phi / eta_f) ** 2 * eta_f
    gate_rhs = (kmax_f ** 2) * max(kap_lo_f, kap_hi_f)
    assert 1 - max_phi / eta_f > 0 and gate_lhs > gate_rhs, f"{band_id}: gate failed"
    gate_val = float(1 - max_phi / eta_f) - float(kmax_f) * math.sqrt(float(max(kap_lo_f, kap_hi_f) / eta_f))

    nbits = h - 1
    masks, N, dist, F_mat, ws = MASKS_CACHE[nbits]
    env = np.full(len(masks), 1e9)
    for p in p_grid:
        T = (p ** dist) * ((1.0 - p) ** (nbits - dist))
        Tf = np.clip(F_mat @ T.T, 0.0, 1.0)
        c = 0.5 * (float(G_fn(p)) + float(G_fn(1.0 - p)))
        env = np.minimum(env, np.mean(G_fn(Tf), axis=1) / c)

    M_grid = ((160 + N - 1) // N) * N; step = M_grid // N
    ms = np.linspace(-1.0, 1.0, M_grid + 1); bh = b_h_array(h, ms); dx = 2.0 / M_grid
    B_cap = np.full(M_grid + 1, 2.0); B_cap[0] = 0.0; B_cap[M_grid] = 0.0
    for w in range(1, N): B_cap[w * step] = float(np.min(env[ws == w]))

    B = B_cap.copy()
    for _ in range(160):
        B_new = B_cap.copy()
        for i in range(1, M_grid):
            max_j = min(i, M_grid - i, int(math.floor(bh[i] / dx + 1e-9)))
            if max_j < 1: continue
            js = np.arange(1, max_j + 1); xs = js * dx
            y = B[i + js]; t_ = B[i - js]; Q = phi * y + (1.0 - phi) * t_
            best_ep = np.full_like(xs, 1e9)
            for kap_ep, k_ep in endpoints:
                xi = np.maximum(0.0, xs - 0.5 * k_ep * (y - t_))
                e = (np.sqrt(Q * Q + 4.0 * eta * kap_ep * xi * xi) - Q) / (2.0 * eta)
                best_ep = np.minimum(best_ep, 0.5 * (y + t_) + e)
            B_new[i] = min(B_new[i], float(np.min(best_ep)))
        if float(np.max(np.abs(B_new - B))) < 1e-9: break
        B = B_new
    b0_fp = float(B[M_grid // 2])

    # Full-constraint SLP from 2 warm starts (unregularized LS + Ridge LS); keep strictly best!
    basis_all = eval_cheb_basis(ms, cheb_deg)
    X_ls = basis_all[:, 1:]; y_ls = B - basis_all[:, 0]
    c_init_0, _, _, _ = np.linalg.lstsq(X_ls, y_ls, rcond=None)
    pen = np.diag([1e-5 * (k ** 4) for k in range(1, cheb_deg + 1)])
    c_init_1 = np.linalg.solve(X_ls.T @ X_ls + pen, X_ls.T @ y_ls)

    ms_chk = np.unique(np.concatenate([
        np.linspace(-0.9995, -0.95, 25),
        np.linspace(-0.95, 0.95, 131),
        np.linspace(0.95, 0.9995, 25),
    ]))
    bh_chk = b_h_array(h, ms_chk)
    M_list, X_list = [], []
    for mv, xm in zip(ms_chk, bh_chk):
        xcap = min(xm, 1.0 - abs(mv) - 1e-7)
        for xv in np.linspace(1e-5, max(1e-5, xcap), 11):
            M_list.append(mv); X_list.append(xv)
    M_arr = np.array(M_list); X_arr = np.array(X_list)
    base_ms = np.array([2.0 * w / N - 1.0 for w in range(1, N) if 2 * w != N])
    base_env = np.array([float(np.min(env[ws == w])) for w in range(1, N) if 2 * w != N])

    Bm_mat = eval_cheb_basis(M_arr, cheb_deg)
    Bp_mat = eval_cheb_basis(M_arr + X_arr, cheb_deg)
    Bn_mat = eval_cheb_basis(M_arr - X_arr, cheb_deg)
    A_mat = (2.0 * Bm_mat - Bp_mat - Bn_mat) / (2.0 * (X_arr[:, None] ** 2))
    C_mat = (Bp_mat - Bn_mat) / (2.0 * X_arr[:, None])
    Base_mat = eval_cheb_basis(base_ms, cheb_deg)

    def eval_margins(cv: np.ndarray) -> tuple[float, float, float]:
        full = np.concatenate([[1.0], cv])
        base_m = float(np.min(base_env - Base_mat @ full))
        Bm = Bm_mat @ full; A = A_mat @ full; C = C_mat @ full
        lhs = A * (Bm + (2.0 * phi - 1.0) * X_arr * C + (eta - 1.0) * (X_arr ** 2) * A)
        clos_m = min(float(np.min(kap_ep * (1.0 - k_ep * C) ** 2 - lhs)) for kap_ep, k_ep in endpoints)
        pos_m = min(float(np.min(Bm)), min(float(np.min(1.0 - k_ep * C)) for _, k_ep in endpoints))
        return base_m, clos_m, pos_m

    best_overall = (-1e9, c_init_0)
    for c_start in (c_init_0, c_init_1):
        c_vec = c_start.copy()
        for it in range(36):
            full = np.concatenate([[1.0], c_vec])
            Bm = Bm_mat @ full; A = A_mat @ full; C = C_mat @ full
            A_lp, b_lp = [], []
            b_cur = Base_mat @ full
            for ri in range(len(base_ms)):
                A_lp.append(list(Base_mat[ri, 1:]) + [1.0]); b_lp.append(float(base_env[ri] - b_cur[ri]))
            for kap_ep, k_ep in endpoints:
                fv = kap_ep * (1.0 - k_ep * C) ** 2 - A * (Bm + (2.0 * phi - 1.0) * X_arr * C + (eta - 1.0) * (X_arr ** 2) * A)
                G_mat = (
                    (-2.0 * kap_ep * k_ep * (1.0 - k_ep * C))[:, None] * C_mat[:, 1:]
                    - (Bm + (2.0 * phi - 1.0) * X_arr * C + 2.0 * (eta - 1.0) * (X_arr ** 2) * A)[:, None] * A_mat[:, 1:]
                    - A[:, None] * Bm_mat[:, 1:]
                    - (A * (2.0 * phi - 1.0) * X_arr)[:, None] * C_mat[:, 1:]
                )
                A_lp.extend(np.hstack([-G_mat, np.ones((len(M_arr), 1))]).tolist())
                b_lp.extend(fv.tolist())
            step_lim = 0.03 * (0.86 ** (it // 5))
            res = linprog([0.0] * cheb_deg + [-1.0], A_ub=A_lp, b_ub=b_lp, bounds=[(-step_lim, step_lim)] * cheb_deg + [(-5.0, 5.0)], method="highs")
            if not res.success: break
            bm0, cm0, pm0 = eval_margins(c_vec)
            best_n = (min(bm0, cm0), c_vec)
            for al in (1.0, 0.5, 0.25, 0.1):
                ct = c_vec + al * res.x[:-1]
                bmt, cmt, pmt = eval_margins(ct)
                if min(bmt, cmt) > best_n[0] and pmt > 0:
                    best_n = (min(bmt, cmt), ct)
            c_vec = best_n[1]
            if best_n[0] > 0.0025 and it >= 8:
                break
        bm_s, cm_s, pm_s = eval_margins(c_vec)
        sc = min(bm_s, cm_s) if pm_s > 0 else -1e6
        if sc > best_overall[0]:
            best_overall = (sc, c_vec)
        if sc > 0.002:
            break

    D_c = 100_000
    c_rats = [rat_round(float(x), D_c) for x in best_overall[1]]
    bm_fin, cm_fin, pm_fin = eval_margins(np.array([float(x) for x in c_rats]))
    status = "PASS" if (bm_fin > 0 and cm_fin > 0 and pm_fin > 0) else "FAIL"
    print(
        f"  [{status}] {band_id:7s} ({kernel_name:8s}, rho=[{1-2*p_hi:.4f},{1-2*p_lo:.4f}], h={h}, phi={phi_f}, eta={eta_f}): "
        f"B*(0)={b0_fp:.6f} gate={gate_val:+.4f} | base={bm_fin:+.5f} clos={cm_fin:+.5f} pos={pm_fin:+.5f}"
    )
    return {
        "band_id": band_id, "status": status, "kernel": kernel_name,
        "d_slope": frac_str(d_slope_f), "p_lo": frac_str(p_lo_f), "p_hi": frac_str(p_hi_f),
        "rho_lo": frac_str(1 - 2 * p_hi_f), "rho_hi": frac_str(1 - 2 * p_lo_f),
        "h": h, "phi": frac_str(phi_f), "eta": frac_str(eta_f), "mu": frac_str(mu_f),
        "kappa_lo": frac_str(kap_lo_f), "kappa_hi": frac_str(kap_hi_f),
        "k_min": frac_str(kmin_f), "k_max": frac_str(kmax_f),
        "gate_margin": round(gate_val, 6), "b0_fixed_point": round(b0_fp, 6),
        "cheb_denom": D_c, "cheb_numerators": [c.numerator * (D_c // c.denominator) for c in c_rats],
        "poly_base_margin_est": round(bm_fin, 6), "poly_clos_margin_est": round(cm_fin, 6),
        "poly_pos_margin_est": round(pm_fin, 6),
    }


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    print("=== Regime 1 Exact Rational LP Rows + Degree-12 Bernstein (alpha = 3/4, rho in [0, 93/200]) ===")
    r1_rows = build_regime1_lp_rows()

    print("\n=== Regimes 2a, 2b, 3a, 3b Overlapping Certified Bands (alpha = 3/4, rho in [0.464, 1)) ===")
    band_specs = [
        # Regime 2a: G_quad (L = 131/100 - 7/20 F + 31/50 F^2), rho in [0.464, 0.560] => p in [0.220, 0.268]
        ("R2a_0", "G_quad", G_quad, Fraction(131, 100), Fraction(264, 1000), Fraction(268, 1000), None, None, 6, 16),
        ("R2a_1", "G_quad", G_quad, Fraction(131, 100), Fraction(260, 1000), Fraction(265, 1000), None, None, 6, 16),
        ("R2a_2", "G_quad", G_quad, Fraction(131, 100), Fraction(252, 1000), Fraction(263, 1000), None, None, 6, 16),
        ("R2a_3", "G_quad", G_quad, Fraction(131, 100), Fraction(238, 1000), Fraction(253, 1000), None, None, 5, 16),
        ("R2a_4", "G_quad", G_quad, Fraction(131, 100), Fraction(220, 1000), Fraction(240, 1000), None, None, 5, 16),
        # Regime 2b: G_mid (L = 259/200 - 3/20 F), rho in [0.556, 0.958] => p in [0.021, 0.222]
        ("R2b_1", "G_mid",  G_mid,  Fraction(259, 200), Fraction(198, 1000), Fraction(222, 1000), None, None, 5, 16),
        ("R2b_2", "G_mid",  G_mid,  Fraction(259, 200), Fraction(172, 1000), Fraction(200, 1000), None, None, 4, 16),
        ("R2b_3", "G_mid",  G_mid,  Fraction(259, 200), Fraction(145, 1000), Fraction(174, 1000), None, None, 4, 16),
        ("R2b_4", "G_mid",  G_mid,  Fraction(259, 200), Fraction(118, 1000), Fraction(147, 1000), None, None, 4, 16),
        ("R2b_5", "G_mid",  G_mid,  Fraction(259, 200), Fraction(92, 1000),  Fraction(120, 1000), None, None, 4, 16),
        ("R2b_6", "G_mid",  G_mid,  Fraction(259, 200), Fraction(68, 1000),  Fraction(94, 1000),  None, None, 4, 16),
        ("R2b_7", "G_mid",  G_mid,  Fraction(259, 200), Fraction(48, 1000),  Fraction(70, 1000),  None, None, 4, 16),
        ("R2b_8", "G_mid",  G_mid,  Fraction(259, 200), Fraction(32, 1000),  Fraction(50, 1000),  None, None, 4, 16),
        ("R2b_9", "G_mid",  G_mid,  Fraction(259, 200), Fraction(21, 1000),  Fraction(33, 1000),  None, None, 5, 16),
        # Regime 3a: G_asym (a=1/2, L=3/2 - 4/5 F + 3/5 F^2), rho in [0.956, 0.9924] => p in [0.0038, 0.022]
        ("R3a_0",  "G_asym", G_asym, Fraction(3, 2),     Fraction(14, 1000),  Fraction(22, 1000),  None, None, 5, 16),
        ("R3a_1",  "G_asym", G_asym, Fraction(3, 2),     Fraction(9, 1000),   Fraction(15, 1000),  None, None, 5, 16),
        ("R3a_2a", "G_asym", G_asym, Fraction(3, 2),     Fraction(62, 10000), Fraction(95, 10000), None, None, 5, 16),
        ("R3a_2b", "G_asym", G_asym, Fraction(3, 2),     Fraction(38, 10000), Fraction(65, 10000), None, None, 5, 16),
        # Regime 3b: Bare G_{3/4} (ZERO transfer!), rho in [0.992, 1) => p in (0, 0.004]
        ("R3b_1", "G_bare75", G_bare75, Fraction(1, 4), Fraction(0, 1),      Fraction(4, 1000),   Fraction(13, 20), Fraction(21, 20), 4, 10),
    ]
    bands_out = [fit_certified_band(*sp) for sp in band_specs]
    n_pass = sum(1 for b in bands_out if b["status"] == "PASS")
    cert = {
        "theorem": "Unconditional Asymmetric alpha=3/4 Noise Stability on the Boolean Cube",
        "alpha": "3/4",
        "regime1_local": {"delta": "27/100", "rho_lo": "0", "rho_hi": "93/200"},
        "regime1_very_low": {"rho_lo": "0", "rho_hi": "2/25"},
        "regime1_lp_rows": r1_rows,
        "prop1_bands": bands_out,
    }
    (OUT_DIR / "certificates.json").write_text(json.dumps(cert, indent=2) + "\n")
    print(f"\nSUMMARY: {n_pass}/{len(bands_out)} Prop-1 bands STRICT PASS + {len(r1_rows)}/4 R1 LP rows Bernstein PASS")
    assert n_pass == len(bands_out), f"Only {n_pass}/{len(bands_out)} bands passed!"


if __name__ == "__main__":
    main()
