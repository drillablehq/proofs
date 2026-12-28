# Gem `014`: Asymmetric Order-3/4 Noise Stability on the Boolean Cube (Hybrid Computer-Assisted Proof)

**Attribution:** Drillable (AI-Assisted Research Report)
- **ID:** `PRF-014` | **Domain:** Analysis of Boolean Functions / Information Theory
- **Lean 4 Rational Certificate Kernel:** [`AlphaStability34.lean`](AlphaStability34.lean) (`Init`-only Lean `4.34.0`, `137` theorems, `0 sorry`, `0 warnings`, `0 native_decide`, axioms `[propext, Quot.sound]`)
- **Domain-Wide Interval Verifier:** [`verify.py`](verify.py) (exact `Fraction`, `mpmath.iv`, and `283,361` outward-rounded IEEE-754 interval boxes, `~96 s`, `python3 -O` safe, zero grid sampling, two negative controls)
- **Audit Summary:** [`AUDIT.md`](AUDIT.md) | **Preprint:** [`paper/asymmetric_noise_stability_3_4.pdf`](paper/asymmetric_noise_stability_3_4.pdf) | **Manifest:** [`MANIFEST.sha256`](MANIFEST.sha256)

## Layer 0: Plain English

### 1. The Problem
Let $f : \{-1, 1\}^n \to \{0, 1\}$ be a balanced Boolean function with $\mathbb{E}[f] = 1/2$.
Let $T_\rho$ be the Bonami-Beckner noise operator at correlation $\rho \in [0, 1]$ with flip probability $p = (1 - \rho)/2$.
The asymmetric $\alpha$-stability conjecture states that dictators minimize `E[(T_rho f)^alpha]` for all `alpha in [1/2, 1)` and `rho in [0, 1]`.
Lei Yu (`arXiv:2611.00868v1`) proved $\alpha = 7/8$ conditionally on Proposition 2 from an unpublished OpenAI manuscript.
No proof below $\alpha = 1$ across the full interval $[0, 1]$ had removed that Proposition 2 assumption.

### 2. What This Hybrid Computer-Assisted Proof Establishes
Our companion paper and verified certificates prove asymmetric $3/4$-stability for every balanced Boolean indicator $f$ and every $\rho \in [0, 1]$:

$$\mathbb{E}\big[(T_\rho f)^{3/4}\big] \ge M_{3/4}(\rho) := \frac{1}{2}\left(\left(\frac{1+\rho}{2}\right)^{3/4} + \left(\frac{1-\rho}{2}\right)^{3/4}\right).$$

Here, "unconditional" means completely independent of Proposition 2 from the unpublished OpenAI manuscript.
This lowers the certified asymmetric exponent from $\alpha = 7/8$ to $\alpha = 3/4$ across all $\rho \in [0, 1]$.
All induction base cases use only exhaustively verified monotone functions of size $h \le 6$.
Combining this theorem with Yu's cited upward Tsallis transfer (`arXiv:2611.00868v1`, Proposition 1) implies `E[(T_rho f)^alpha] >= M_alpha(rho)` for all `alpha in [3/4, 1)`.
Under that same cited transfer, it also settles Li and Medard Conjecture 2 for all `alpha in (1, 2)` and balanced one-sided Shannon stability.

**Exact Three-Layer Proof Architecture (No Overstatement of Lean Scope):**
1. **Analytic Framework (Paper + Cited Literature, Outside Lean):** Coordinate sorting, reverse hypercontractivity, and Proposition 1 induction (`arXiv:2612.13118v1`) live in the paper. Upward Tsallis transfer (`arXiv:2611.00868v1`) is also cited there. `AlphaStability34.lean` does not formalize Boolean functions, the noise operator, dimension induction, or upward transfer.
2. **Lean `4.34.0` Kernel Core ([`AlphaStability34.lean`](AlphaStability34.lean)):** Machine-checks only exact rational and algebraic certificates over `Q`. It proves degree-12 Bernstein soundness, all 9 Regime-1 majorants, and the 25-tile cover of `[0, 1]`. It also proves three algebraic induction/transfer lemmas and all 19 rational band gate and normalization checks.
3. **100% Domain-Wide Rigorous Interval Arithmetic ([`verify.py`](verify.py)):** Discharges every continuous-domain analytic inequality with zero grid sampling anywhere. It certifies Regime 1 (`mpmath.iv`, `dps = 30`) and continuous-$p$ exhaustive bases. It also certifies 2D closure (`21,847` boxes), 3D pair inequalities (`195,105` boxes), coupled chords, and 2D `DC(3/4)` (`66,409` boxes).

| Regime | Interval in $\rho$ | Method and Kernel | Max $h$ | Verification Layer |
| :--- | :--- | :--- | :--- | :--- |
| Endpoints | $\{0, 1\}$ | Exact identities $T_0 f = 1/2$, $T_1 f = f$ | N/A | Paper identity and Lean tile cover |
| Regime 1 (Local + Very-Low) | $(0, 2/25]$ | Local reverse hypercontractivity ($\delta = 27/100$) + AM-GM $(11/16, 5/16)$ + $(s-1)^4$-factored deg-12 Bernstein | N/A | Lean (`very_low_amgm_nonneg`) and interval arithmetic |
| Regime 1 (Nonlocal LP) | $[2/25, 93/200]$ | 4 rational LP rows ($\gamma = -1$), 8 deg-12 integer Bernstein majorants on $s \in [0, 119/100]$ | N/A | Lean (`r1_row1_minus_nonneg`..`r1_row4_plus_nonneg`) and interval arithmetic |
| Regime 2a | $[58/125, 14/25]$ | 5 bands (`R2a_0`..`R2a_4`), `G_quad`, `DC(3/4)` | 6 | Lean rational gate/norm (`band_R2a_0_gate_and_norm`..`band_R2a_4_gate_and_norm`); domain-wide interval verifier |
| Regime 2b | $[139/250, 479/500]$ | 9 bands (`R2b_1`..`R2b_9`), `G_mid`, `DC(3/4)` | 5 | Lean rational gate/norm (`band_R2b_1_gate_and_norm`..`band_R2b_9_gate_and_norm`); domain-wide interval verifier |
| Regime 3a | $[239/250, 2481/2500]$ | 4 bands (`R3a_0`..`R3a_2b`), `G_asym`, `DC(3/4)` | 5 | Lean rational gate/norm (`band_R3a_0_gate_and_norm`..`band_R3a_2b_gate_and_norm`); domain-wide interval verifier |
| Regime 3b | $[124/125, 1)$ | 1 band (`R3b_1`), bare $G_{3/4}(t) = (1-t)^{3/4} - (1-t)$, zero transfer | 4 | Lean rational gate/norm (`band_R3b_1_gate_and_norm`); domain-wide interval verifier |

Headline rational theorems in [`AlphaStability34.lean`](AlphaStability34.lean):
- `alpha_3_4_master_certificates`: bundles the stitching cover, `exact_s_hi_bound`, all 9 degree-12 Bernstein majorants, and all 19 rational band gate checks.
- `master_stitching_cover`: proves that the 25 exact rational tiles cover every rational $\rho \in [0, 1]$ with zero gaps.
- `bernstein12_partition_nonneg`: proves degree-12 integer Bernstein positivity soundness over exact rationals `Q`.
- `coupled_endpoint_concavity`, `prop1_quadratic_closure_step`, and `dc_transfer_step`: formalize the exact rational algebraic lemmas used in the induction and transfer steps.

### 3. Real-World Use
- Information theorists obtain a Proposition-2-free proof of asymmetric $3/4$-stability. Via Yu's upward transfer, this settles Li and Medard Conjecture 2 for all $\alpha \in (1, 2)$.
- Boolean analysis researchers studying the $\alpha = 1/2$ conjecture get reusable certified kernels (`G_quad`, `G_mid`, `G_asym`, `G_bare75`) and `h <= 6` bases.
- Formal verification teams get an `Init`-only Lean `4.34.0` degree-12 Bernstein engine and a domain-wide 3-chart divided-difference interval verifier.

## Layer 1: Prior Art Split & Exact Scope Caveats

### Credited Prior and Concurrent Literature
1. **Lei Yu (`arXiv:2611.00868v1`, 31 Oct 2026):** Proves balanced asymmetric $\alpha = 7/8$ stability conditional on Proposition 2. Also establishes upward Tsallis transfer (Proposition 1).
2. **OpenAI (manuscript, 24 Sep 2026; cited as `[10]` in `arXiv:2611.00868v1`):** Source of the asymmetric Hellinger kernel Proposition 2 assumed in Yu's proof.
3. **Jun Chen, Shun Watanabe, and Lei Yu (`arXiv:2612.13118v1`, 8 Dec 2026):** Proves balanced symmetric order-$1/2$ stability. Develops the Proposition 1 scalar-to-product kernel induction criterion and divided-difference pair charts.
4. **Fangge Cui (`10.5281/zenodo.25201944`, 14 Dec 2026; `10.5281/zenodo.25247813`, 15 Dec 2026):** Proves balanced one-sided noise stability for real orders `b in [2, 7]` and `b in [2, 9]`.
5. **Josh Roberts (`10.5281/zenodo.25376552`, 18 Dec 2026):** Concurrent Lean `4.36` formalization of the symmetric order-$1/2$ Tsallis inequality for arbitrary mean.

None of these concurrent Zenodo deposits address asymmetric $\alpha < 1$ noise stability.

### New Results
- Lowers the asymmetric balanced noise stability threshold from conditional $\alpha = 7/8$ to Proposition-2-free $\alpha = 3/4$ across all $\rho \in [0, 1]$.
- Replaces Proposition 2 with explicit finite-base (`h <= 6`) Proposition 1 certificates covering $[58/125, 1)$, verified with zero grid sampling.
- Combined with Yu's cited transfer (`arXiv:2611.00868v1`, Proposition 1), yields Li and Medard Conjecture 2 for `alpha in (1, 2)` and one-sided Shannon stability.

### Exact Scope & Verification Boundary
1. **Lean 4.34.0 Kernel Core ([`AlphaStability34.lean`](AlphaStability34.lean), `1,958` lines, `137` theorems):**
   - Section 1 (`L30-L479`): exact unreduced ordered rational field `Q`.
   - Section 2 (`L480-L1073`): finite sums, binomial theorem, and `bernstein12_partition_nonneg`.
   - Section 3 (`L1074-L1508`): `coupled_endpoint_concavity`, `prop1_quadratic_closure_step`, and `dc_transfer_step` over `Q`.
   - Section 4 (`L1509-L1589`): exact Chebyshev profile evaluator and `checkProp1Band` / `checkTileChain`.
   - Section 5 (`L1590-L1958`): generated certificates pinned to `certificatesJsonSha256`. Covers `exact_s_hi_bound`, `very_low_amgm_nonneg`, all 8 `r1_row*` majorants, `master_stitching_cover`, and all 19 `band_*_gate_and_norm` rational gate and normalization theorems.
   - All theorems compile with `0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`, and axioms strictly `[propext, Quot.sound]`.
2. **100% Domain-Wide Rigorous Interval Verification ([`verify.py`](verify.py), Zero Grid Sampling):**
   - Stage 2 (`mpmath.iv`, `dps = 30`): certifies local reverse hypercontractivity on $(0, 1/200]$ via $D'' > 0$ and on $[1/200, 93/200]$ via mean-value enclosure. Also certifies very-low AM-GM on $(0, 2/25]$ and $\Delta(\rho) > 0$ on all 4 LP rows.
   - Stage 3C (continuous-`p` intervals): certifies every non-trivial `(h-1)`-bit monotone base function across all `p in [p_lo, p_hi]`. Uses outward-rounded IEEE-754 intervals on all 18 $F_{1/2}$ bands and `r = p^(1/4)`-factored `mpmath.iv` on `R3b_1`.
   - Stage 3D (2D IEEE-754 intervals, `21,847` boxes): certifies `B(m)/(1-m^2) > 0`, `1 - k*C > 0`, and closure on `[-1, 1] x [0, b_h(m)]` at both endpoints.
   - Stage 3E (domain-wide IEEE-754 intervals, `195,105` boxes): certifies `D_p > 0` and the pair inequality across all `0 <= u < v <= 1` and `[p_lo, p_hi]`. On all 18 $F_{1/2}$ bands, uses 3-chart divided-difference `D3` enclosures (`b <= 25/32`, `l, a <= 5/8`). On `R3b_1`, uses exact concavity in $b = (1-u)^{1/4}$ plus 2-chart enclosures on `(0, 1/250]`. Also certifies `k(p) in [k_min, k_max]` and `sqrt(kappa(p)) >= coupled chord`.
   - Stage 3F (2D IEEE-754 intervals, `66,409` boxes): certifies `DC(3/4)` across `[p_lo, p_hi] x [0, 1]` on all 18 transfer bands. Proves `theta1, theta2 > 0`, `E'' > 0` near contacts, and `E > 0` outside.
   - Stage 4: runs two fail-closed negative controls (invalid closure and invalid 3E pair) plus SHA-256 parity and manifest checks.
3. **Honest Trust Boundary:**
   - All continuous-domain numerical inequalities are proved by rigorous outward-rounded interval arithmetic in Python (`verify.py`), not inside the Lean kernel.
   - Classical reductions (coordinate sorting, reverse hypercontractivity, Proposition 1 induction, and Yu's upward transfer) appear in the paper and are not in Lean.
   - The critical asymmetric exponent $\alpha = 1/2$ remains open.

## Layer 2: Independent Audit Summary
See [`AUDIT.md`](AUDIT.md).

## Layer 3: How to Verify Every Claim
Run from the repository root:

```bash
python3 verify_all.py --gem PRF-014
```

Or run the standalone checks inside this directory:

```bash
python3 -O verify.py
lean AlphaStability34.lean
shasum -a 256 -c MANIFEST.sha256
```

Requires Python `3.9+` (`numpy`, `mpmath`) and Lean `4.34.0`.
