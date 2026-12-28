# Independent Verification and Audit Summary (`PRF-014`)

**Attribution:** Drillable (AI-Assisted Research Report)
**Verdict:** Zero fatal mathematical flaws remain. Proactive interval auditing caught three sub-grid boundary defect classes (`R2a_0`, `R2b_8`, and `R2b_2` to `R2b_9`). All three were fixed and re-certified with zero grid sampling remaining.

## 1. Proactive Interval Audit Findings & Fixes

- **A1 (`R2a_0` exact `b_6` vertex defect):** 2D IEEE-754 interval auditing exposed a `-0.000617` closure violation at `(25/32, 5/32)`. Adding exact `b_h` vertices to `polish_certificates.py` raised `R2a_0` closure margin to `+0.00357` with base margin `+0.00436` (`1,455` closure boxes).
- **A2 (`R2b_8` coupled chord overshoot):** Verifying `sqrt(kappa(p))` against the coupled chord exposed a `-1.40e-5` rounding overshoot at `p_lo = 4/125`. Tightening `kappa_lo` and `kappa_hi` resolved the overshoot while preserving closure and gate margins.
- **A3 (Near-zero local reverse hypercontractivity):** Replaced point evaluation on `(0, 1/200]` with a rigorous `mpmath.iv` (`dps = 30`) second-derivative proof over 16 subintervals. This certifies `D''(t)/2 >= +1.995e-3` on `[0, 1/200]`.
- **A4 (Continuous-`p` base and `DC(3/4)` interval upgrades):** Replaced the 11-point `p_grid` in Stage 3C and finite differences in Stage 3F with outward-rounded IEEE-754 interval proofs. These use exclusively IEEE-754 `{+, -, *, /, sqrt}`, plus `r = p^(1/4)`-factored `mpmath.iv` on `R3b_1`.
- **A5 (Primary-source citation audit):** Verified `arXiv:2611.00868v1` and `arXiv:2612.13118v1` directly. Corrected attribution of Proposition 2 (OpenAI, Sep 2026) and Proposition 1 (Chen, Watanabe, and Yu, Dec 2026), plus Zenodo DOIs for Cui and Roberts.
- **A6 (Stage 3E interval upgrade):** 3-chart `D3` interval auditing caught `-5.7e-5` to `-2.07e-4` violations across `R2b_2` to `R2b_9`. These occurred at the `b -> 0` corner where `phi > 1/2` shifts the infimum below `a = 1`. Lowering `phi` by `1/100` on `R2b_2` to `R2b_9` (and tightening `R2b_4` `mu` to `261/1250`), re-polishing, and re-emitting Lean fixed all eight bands. Stage 3E now certifies 100% of `0 <= u < v <= 1` and `[p_lo, p_hi]` in `195,105` pair boxes.

## 2. Pure-Kernel Lean 4 Axiom Trace (`AlphaStability34.lean`)

- **Compiler:** Lean `4.34.0`, `Init`-only (zero Mathlib, zero external packages).
- **Build:** `~27 s`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `ofReduceBool`, `0` custom axioms.
- **Scale:** `1,958` lines, `137` theorems (`130` public and `7` private).
- **Certificate pin:** `certificatesJsonSha256 = "14a67910e162317f..."` matches `certificates.json` byte-for-byte.
- **Transitive `#print axioms` check:** strictly `[propext, Quot.sound]` on `alpha_3_4_master_certificates`, `coupled_endpoint_concavity`, `prop1_quadratic_closure_step`, `dc_transfer_step`, and `bernstein12_partition_nonneg`.

## 3. Verification Scope & Trust Boundary

1. **Machine-checked in Lean 4:** Rational field `Q`, degree-12 Bernstein soundness, `2 < (119/100)^4`, and universal nonnegativity of all 9 Regime-1 polynomials. Also covers the 25-tile cover of $[0, 1]$, three exact rational algebraic lemmas, and all 19 band rational gate and normalization checks. Lean does not formalize Boolean functions, the noise operator, dimension induction, or upward Tsallis transfer.
2. **100% Domain-Wide Interval-Checked in [`verify.py`](verify.py) (`python3 -O` safe via `require`, zero grid sampling):**
   - Regime 1 local reverse hypercontractivity on `(0, 93/200]`, very-low AM-GM on `(0, 2/25]`, and `Delta(rho) > 0` on all 4 LP rows (`mpmath.iv`, `dps = 30`).
   - Exhaustive `(h-1)`-bit monotone bases across 100% of `[p_lo, p_hi]` for all 19 bands (`20` / `168` / `7,581` functions).
   - Proposition 1 closure and positivity across 100% of `[-1, 1] x [0, b_h(m)]` at both coupled endpoints (`21,847` interval boxes).
   - Pointwise pair inequality `D_p > 0` and `D_p(S + eta D_p) > kappa c^2 W^2` across all `0 <= u < v <= 1` and `[p_lo, p_hi]` (`195,105` interval boxes). Uses 3-chart `D3` enclosures (`b <= 25/32`, `l, a <= 5/8`) on 18 `F_{1/2}` bands, plus analytic concavity and 2-chart enclosures on `R3b_1`.
   - Band parameter envelopes `k(p) in [k_min, k_max]` and `sqrt(kappa(p)) >= coupled chord` across `[p_lo, p_hi]`.
   - Double-Contact Transfer `DC(3/4)` across 100% of `[p_lo, p_hi] x [0, 1]` on all 18 transfer bands (`66,409` interval boxes).
   - Two fail-closed negative controls confirming invalid closure and invalid 3E pair parameters raise `RuntimeError`.
3. **Analytic framework outside Lean:** Coordinate sorting, reverse hypercontractivity, Proposition 1 induction, and Yu's upward Tsallis transfer are classical results cited in the companion paper.

## 4. Verified Execution Receipts (28 Dec 2026)

- `lean AlphaStability34.lean` (Lean `4.34.0`): exit `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, axioms `[propext, Quot.sound]`.
- `python3 -O verify.py`: exit `0`, `95.65 s`, `25` tiles, `21,847` closure boxes, `195,105` pair boxes, `66,409` `DC(3/4)` boxes, two negative controls passed, manifest parity verified.
- `shasum -a 256 -c MANIFEST.sha256`: exit `0`, all 12 digests verified.

## 5. Artifact Inventory (SHA-256)

See `MANIFEST.sha256` for the exact cryptographic digest of every file in this bundle.
