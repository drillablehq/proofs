"""Adversarial cutting-plane polisher ensuring every band in certificates.json passes dense 401x17 + 801x25 closure with margin."""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

import build_certificates as bc

CERT_PATH = Path(__file__).resolve().parent / "certificates.json"


def polish_band(b: dict) -> bool:
    bid = b["band_id"]
    h = int(b["h"])
    deg = len(b["cheb_numerators"])
    den = int(b["cheb_denom"])
    phi = float(Fraction(b["phi"]))
    eta = float(Fraction(b["eta"]))
    eps_list = [
        (float(Fraction(b["kappa_lo"])), float(Fraction(b["k_min"]))),
        (float(Fraction(b["kappa_hi"])), float(Fraction(b["k_max"]))),
    ]
    G_fn = {"G_quad": bc.G_quad, "G_mid": bc.G_mid, "G_asym": bc.G_asym, "G_bare75": bc.G_bare75}[b["kernel"]]
    p_lo, p_hi = float(Fraction(b["p_lo"])), float(Fraction(b["p_hi"]))
    p_grid = np.linspace(p_lo, p_hi, 11) if p_lo > 0 else np.array([1e-6, 1e-5, 1e-4, 5e-4, 1e-3, 2e-3, 3e-3, 4e-3, p_hi])

    # First tighten mu/kappa conservatively against verify_exact's pair triangle + diagonal + exact t->1- limit!
    u_pts = np.unique(np.concatenate([
        [0.0], np.logspace(-6, -1, 45), np.linspace(0.11, 0.89, 80), 1.0 - np.logspace(-1, -6, 45), [1.0],
    ]))
    UU, VV = np.meshgrid(u_pts, u_pts, indexing="ij")
    mask = VV > UU + 1e-12
    u_p, v_p = UU[mask], VV[mask]; z_p = v_p - u_p
    Gu, Gv = G_fn(u_p), G_fn(v_p)
    S_p = phi * Gv + (1.0 - phi) * Gu
    d_f = Fraction(b["d_slope"])
    W_p = z_p - (Gv - Gu) / float(d_f)
    W2_p = W_p * W_p; good_p = W2_p > 1e-26
    t_diag = np.unique(np.concatenate([np.logspace(-6, -1, 80), np.linspace(0.101, 0.899, 160), 1.0 - np.logspace(-1, -6, 80)]))
    z_diag = 1e-4 * np.minimum(t_diag, 1.0 - t_diag)
    u_d, v_d = t_diag - 0.5 * z_diag, t_diag + 0.5 * z_diag
    Gud, Gvd = G_fn(u_d), G_fn(v_d)
    Sd = phi * Gvd + (1.0 - phi) * Gud
    Wd = z_diag - (Gvd - Gud) / float(d_f)
    mu_cur = Fraction(b["mu"])
    if mu_cur > 0:
        # Exact b -> 0 (t -> 1-) corner limit across ALL a in [0, 1] and p in [p_lo, p_hi]
        a_b0 = np.linspace(0.0, 1.0, 2001)[:, None]
        p_b0 = np.linspace(p_lo, p_hi, 21)[None, :]
        w_b0 = np.sqrt(a_b0 * a_b0 + p_b0 * (1.0 - a_b0 * a_b0))
        t_b0 = np.sqrt(1.0 - p_b0 * (1.0 - a_b0 * a_b0))
        d0_v = float(d_f)
        T_b0 = d0_v / (1.0 + a_b0)
        Z_b0 = (T_b0 / (1.0 + w_b0) + ((a_b0 + w_b0) / (a_b0 + t_b0)) * T_b0 / (1.0 + t_b0)) / 8.0
        S1_b0 = phi * a_b0 * d0_v + (1.0 - phi) * d0_v + eta * 4.0 * p_b0 * (1.0 - p_b0) * ((1.0 - a_b0 * a_b0) ** 2) * Z_b0 / (a_b0 + w_b0)
        min_mu_dense = float(np.min((Z_b0 * S1_b0) / ((a_b0 + w_b0) * ((T_b0 / d0_v) ** 2))))
        for p in p_grid:
            s2 = 4.0 * p * (1.0 - p)
            D_p = 0.5 * (G_fn(u_p + p * z_p) + G_fn(v_p - p * z_p) - Gu - Gv)
            min_mu_dense = min(min_mu_dense, float(np.min((D_p[good_p] * (S_p[good_p] + eta * D_p[good_p])) / W2_p[good_p])) / s2)
            D_d = 0.5 * (G_fn(u_d + p * z_diag) + G_fn(v_d - p * z_diag) - Gud - Gvd)
            min_mu_dense = min(min_mu_dense, float(np.min((D_d * (Sd + eta * D_d)) / (Wd * Wd))) / s2)
        if min_mu_dense <= float(mu_cur) + 1e-4:
            mu_new = bc.rat_round(min_mu_dense - 0.00025, 20_000, mode="down")
            # Ensure coupled sqrt(kappa(p)) chord stays below sqrt(kappa_actual(p)) across ALL [p_lo, p_hi]
            pg_c = np.linspace(p_lo, p_hi, 501)
            cg_c = 0.5 * (G_fn(pg_c) + G_fn(1.0 - pg_c))
            kg_c = 2.0 * cg_c / d0_v
            kap_act = float(mu_new) * (4.0 * pg_c * (1.0 - pg_c)) / (cg_c * cg_c)
            sk_act = np.sqrt(kap_act)
            kmin_v, kmax_v = float(Fraction(b["k_min"])), float(Fraction(b["k_max"]))
            t_ch = (kg_c - kmin_v) / (kmax_v - kmin_v)
            # Fit linear upper chord strictly below sk_act across [p_lo, p_hi]
            s_lo0, s_hi0 = float(sk_act[0]), float(sk_act[-1])
            chord0 = s_lo0 + t_ch * (s_hi0 - s_lo0)
            overshoot = float(np.max(chord0 - sk_act))
            pad = max(0.0, overshoot) + 0.0002
            kap_lo_new = bc.rat_round((s_lo0 - pad) ** 2, 10_000, mode="down")
            kap_hi_new = bc.rat_round((s_hi0 - pad) ** 2, 10_000, mode="down")
            b["mu"] = bc.frac_str(mu_new)
            b["kappa_lo"] = bc.frac_str(kap_lo_new)
            b["kappa_hi"] = bc.frac_str(kap_hi_new)
            eps_list = [(float(kap_lo_new), kmin_v), (float(kap_hi_new), kmax_v)]
            print(f"  Tightened {bid:6s} pair mu: {mu_cur} -> {mu_new} | kap=[{kap_lo_new}, {kap_hi_new}]")
    else:
        c_hi_v = 0.5 * (float(math.expm1(0.75 * math.log1p(-p_hi)) + p_hi) + float(p_hi ** 0.75 - p_hi))
        rs = np.linspace(0.0, 0.99, 120)
        gu_c, gv_c = 1.0, rs ** 0.75
        dc = 0.5 * ((1.0 - p_hi + p_hi * rs) ** 0.75 + (p_hi + (1.0 - p_hi) * rs) ** 0.75 - gu_c - gv_c)
        sc = phi * gv_c + (1.0 - phi) * gu_c
        wc = (gu_c - gv_c) / float(d_f)
        min_kap_dense = float(np.min((dc * (sc + eta * dc)) / (wc * wc * c_hi_v * c_hi_v)))
        for p in p_grid:
            c = 0.5 * (float(math.expm1(0.75 * math.log1p(-p)) + p) + float(p ** 0.75 - p))
            D_p = 0.5 * (G_fn(u_p + p * z_p) + G_fn(v_p - p * z_p) - Gu - Gv)
            min_kap_dense = min(min_kap_dense, float(np.min((D_p[good_p] * (S_p[good_p] + eta * D_p[good_p])) / W2_p[good_p])) / (c * c))
        kap_cur = Fraction(b["kappa_lo"])
        if min_kap_dense <= float(kap_cur) + 1e-3:
            kap_new = bc.rat_round(min_kap_dense - 0.003, 2000, mode="down")
            b["kappa_lo"] = b["kappa_hi"] = bc.frac_str(kap_new)
            eps_list = [(float(kap_new), 0.0), (float(kap_new), float(Fraction(b["k_max"])))]
            print(f"  Tightened {bid:6s} pair kap: {kap_cur} -> {kap_new}")

    nb = h - 1
    masks, N, dist, F_mat, ws = bc.MASKS_CACHE[nb]
    env = np.full(len(masks), 1e9)
    for p in p_grid:
        T = (p ** dist) * ((1.0 - p) ** (nb - dist))
        Tf = np.clip(F_mat @ T.T, 0.0, 1.0)
        c = 0.5 * (float(G_fn(p)) + float(G_fn(1.0 - p)))
        env = np.minimum(env, np.mean(G_fn(Tf), axis=1) / c)
    base_ms = np.array([2.0 * w / N - 1.0 for w in range(1, N) if 2 * w != N])
    base_env = np.array([float(np.min(env[ws == w])) for w in range(1, N) if 2 * w != N])
    Base_mat = bc.eval_cheb_basis(base_ms, deg)

    # Dense 401x17 verification grid PLUS all exact b_h(m) kink vertices and local neighborhoods
    v_xs = [-1.0]
    cx_v = 0
    sc_v = 2.0 ** (1 - h)
    for j_v in range(h + 1):
        cx_v += math.comb(h, j_v)
        v_xs.append(-1.0 + sc_v * cx_v)
    v_near = [min(0.9999, max(-0.9999, xv + off)) for xv in v_xs[1:-1] for off in (-0.005, -0.002, -0.0005, 0.0, 0.0005, 0.002, 0.005)]
    ms_c = np.unique(np.concatenate([np.linspace(-0.999, 0.999, 401), np.linspace(-0.9998, -0.98, 25), np.linspace(0.98, 0.9998, 25), v_near]))
    bh_c = bc.b_h_array(h, ms_c)
    M_l, X_l = [], []
    for mv, xm in zip(ms_c, bh_c):
        xc = min(xm, 1.0 - abs(mv) - 1e-7)
        for xv in np.linspace(1e-5, max(1e-5, xc), 17):
            M_l.append(mv); X_l.append(xv)
    Ma = np.array(M_l); Xa = np.array(X_l)
    Bm_mat = bc.eval_cheb_basis(Ma, deg)
    Bp_mat = bc.eval_cheb_basis(Ma + Xa, deg)
    Bn_mat = bc.eval_cheb_basis(Ma - Xa, deg)
    A_mat = (2.0 * Bm_mat - Bp_mat - Bn_mat) / (2.0 * (Xa[:, None] ** 2))
    C_mat = (Bp_mat - Bn_mat) / (2.0 * Xa[:, None])

    def eval_m(cv):
        full = np.concatenate([[1.0], cv])
        bm = float(np.min(base_env - Base_mat @ full))
        Bm = Bm_mat @ full; A = A_mat @ full; C = C_mat @ full
        lhs = A * (Bm + (2 * phi - 1) * Xa * C + (eta - 1) * (Xa ** 2) * A)
        cm = min(float(np.min(ke * (1 - kk * C) ** 2 - lhs)) for ke, kk in eps_list)
        pm = min(float(np.min(Bm)), min(float(np.min(1 - kk * C)) for _, kk in eps_list))
        return bm, cm, pm

    c_vec = np.array([num / den for num in b["cheb_numerators"]], dtype=np.float64)
    bm0, cm0, pm0 = eval_m(c_vec)
    if bm0 > 1e-4 and cm0 > 1e-4 and pm0 > 1e-4:
        return False  # Already passes with strict margin including exact b_h vertices

    # Cutting-plane SLP using worst 1200 active points on dense grid
    for it in range(55):
        full = np.concatenate([[1.0], c_vec])
        Bm = Bm_mat @ full; A = A_mat @ full; C = C_mat @ full
        A_lp, b_lp = [], []
        b_cur = Base_mat @ full
        for ri in range(len(base_ms)):
            A_lp.append(list(Base_mat[ri, 1:]) + [1.0]); b_lp.append(float(base_env[ri] - b_cur[ri]))
        for ke, kk in eps_list:
            fv = ke * (1 - kk * C) ** 2 - A * (Bm + (2 * phi - 1) * Xa * C + (eta - 1) * (Xa ** 2) * A)
            idx = np.argsort(fv)[:900]
            G_mat = (
                (-2 * ke * kk * (1 - kk * C[idx]))[:, None] * C_mat[idx, 1:]
                - (Bm[idx] + (2 * phi - 1) * Xa[idx] * C[idx] + 2 * (eta - 1) * (Xa[idx] ** 2) * A[idx])[:, None] * A_mat[idx, 1:]
                - A[idx, None] * Bm_mat[idx, 1:]
                - (A[idx] * (2 * phi - 1) * Xa[idx])[:, None] * C_mat[idx, 1:]
            )
            A_lp.extend(np.hstack([-G_mat, np.ones((len(idx), 1))]).tolist())
            b_lp.extend(fv[idx].tolist())
        step = 0.02 * (0.90 ** (it // 6))
        res = linprog([0.0] * deg + [-1.0], A_ub=A_lp, b_ub=b_lp, bounds=[(-step, step)] * deg + [(-5, 5)], method="highs")
        if not res.success:
            break
        cur_bm, cur_cm, _ = eval_m(c_vec)
        best_n = (min(cur_bm, cur_cm), c_vec)
        for al in (1.0, 0.5, 0.25, 0.1):
            ct = c_vec + al * res.x[:-1]
            bmt, cmt, pmt = eval_m(ct)
            if min(bmt, cmt) > best_n[0] and pmt > 0:
                best_n = (min(bmt, cmt), ct)
        c_vec = best_n[1]
        if best_n[0] > 0.0004:
            break

    c_rats = [bc.rat_round(float(x), den) for x in c_vec]
    c_fin = np.array([float(x) for x in c_rats])
    bm_f, cm_f, pm_f = eval_m(c_fin)
    print(f"  Polished {bid:6s}: ({bm0:+.5f},{cm0:+.5f}) -> ({bm_f:+.5f},{cm_f:+.5f}) pos={pm_f:+.5f}")
    assert bm_f > 0 and cm_f > 0 and pm_f > 0, f"Polish failed on {bid}: bm={bm_f}, cm={cm_f}, pm={pm_f}"
    b["cheb_numerators"] = [c.numerator * (den // c.denominator) for c in c_rats]
    b["poly_base_margin_est"] = round(bm_f, 6)
    b["poly_clos_margin_est"] = round(cm_f, 6)
    b["poly_pos_margin_est"] = round(pm_f, 6)
    return True


def main() -> None:
    cert = json.loads(CERT_PATH.read_text())
    changed = 0
    for b in cert["prop1_bands"]:
        if polish_band(b):
            changed += 1
    if changed:
        CERT_PATH.write_text(json.dumps(cert, indent=2) + "\n")
    print(f"Polished {changed} band(s) in {CERT_PATH.name}.")


if __name__ == "__main__":
    main()
