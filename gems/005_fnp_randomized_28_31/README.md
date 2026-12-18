# Gem 005 — Exact Asymptotic `28/31` Efficiency Limit for Randomized Fake-Account-Proof Auctions (`m = 2, V = {1, 2, 3, 4}`)

- **ID:** `PRF-005` *(formerly `DRILL-005`)* | **Domain:** Algorithmic Mechanism Design (`m = 2` goods, randomized, discrete valuations `{1, 2, 3, 4}`)
- **Lean 4 Proof:** [randomized_fnp_28_31.lean](randomized_fnp_28_31.lean) (`Lean 4.34.0`, `Init`-only, `0` Mathlib, `117` theorems, `0 sorry`, `0 warnings`, `0 native_decide`, `0 ofReduceBool`, axioms strictly `[propext, Classical.choice, Quot.sound]`)
- **Independent Exact Verifier:** [verify.py](verify.py) (pure `fractions.Fraction`, all `125` states + `625` payment entries + `20,000` live messy random draws `n <= 20`, arbitrary `1 -> k` splits `k = 1..6`, `0` violations, exact `min_eff = 28/31`)
- **Audit Summary:** [AUDIT.md](AUDIT.md)

---

## Layer 0 — Plain English

### 1. The Problem
Extend [Gem 002](../002_fnp_randomized_12_13/README.md) from the 3-level valuation grid `{1, 2, 3}` to the 4-level grid `{1, 2, 3, 4}`: two items (`A`, `B`), single-minded bidders requesting `A`, `B`, or `AB`, with non-negative monetary payments (`0 <= p_i <= v_i * x_i`).

On `V = {1, 2, 3, 4}`, [Gem 001](../001_fnp_staircase/README.md) proves deterministic fake-account-proof auctions cap at **`3/4` (`75.00%`)**, and an exact linear program over all `19` valid deterministic FNP rules across `6,175` profiles (`n = 2..5`) shows even arbitrary convex mixtures of those deterministic rules cap at **`3/4` (`75.00%`)**. How high can a genuinely randomized fake-account-proof lottery go?

### 2. What We Proved
We pinch the exact asymptotic randomized efficiency limit for `m = 2, V = {1, 2, 3, 4}` from **both sides** in pure `Init`-only Lean `4.34.0` (`117` zero-sorry theorems):

$$\lim_{N \to \infty} r^*_{\text{rand}}(m = 2, V = 4, N) = \frac{28}{31} \approx 90.32\%.$$

- **Constructive Matching Lower Bound (`Pinch28_31.d62FullMech_isFNP_allK` & `d62_mech_universal_sound_allK`):** An explicit 125-state randomized auction with denominator `D = 62` ([mechanism_125state.json](mechanism_125state.json)) over arbitrary finite single-minded bid lists (`n >= 2`) proved in Lean 4 to satisfy `IsSym`, `IsFeas`, `IsNPT`, `IsIR`, `IsDSIC`, `IsFNP` (`1 -> 2`), and **arbitrary-arity `IsFNP_allK` (for EVERY `k >= 1`)** via 3-channel `{0,1}^3` hypercube multilinear convexity while guaranteeing expected social welfare **`>= (28/31) * OPT`** for every `n >= 2` (tight at `(0, 0, 1)`).
- **Denominator-Free Cauchy-Real Upper Bound (`Pinch28_31_Real.farkas_ub_V4_real_R`) + Integer-`D` `BidList` Upper Bound (`Pinch28_31.farkas_ub_universal`):** For every population cap `N >= 3`, no symmetric DSIC + IR + NPT + `1 -> 2` FNP randomized auction (including arbitrary Cauchy-real mechanisms with `boundedRegR` welfare sequences — proved closed under `regularR` coordinates via `boundedRegR_W_of_coords` and non-vacuous via `realAxioms_nonvacuous` & `leR_embedQ_iff`) beats:

$$U_4(N) = \frac{47 + 112 \cdot 2^{N - 3}}{44 + 124 \cdot 2^{N - 3}}, \qquad U_4(N) - \frac{28}{31} = \frac{225}{31 \cdot (44 + 124 \cdot 2^{N - 3})}.$$

  At small `N`, `U_4(3) = 53/56` (`94.64%`), `U_4(4) = 271/292` (`92.81%`), `U_4(5) = 11/12` (`91.67%`), converging monotonically to **`28/31`**.

| Mechanism (`m = 2, V = {1, 2, 3, 4}`) | Fake-Account-Proof? | Worst-Case Efficiency |
| :--- | :---: | :---: |
| Grand-Bundle Vickrey / Uniform Baseline | Yes | `1/2` (`50.00%`) |
| Continuous Anonymous Reserve Price (Iwasaki et al. 2010) | Yes (`NPT`) | `2/3` (`66.67%`) |
| Deterministic FNP Optimum (Gem 001) & Convex Hull of 19 Valid Deterministic Rules (`n <= 5`) | Yes (`NPT`) | `3/4` (`75.00%`) |
| **Our 125-State `D = 62` Randomized FNP Auction** | **Yes (all `1 -> k` splits, `NPT`)** | **`28/31` (`90.32%`, exact asymptotic optimum)** |
| Finite-`N` Optimal Ceilings (`N = 3`, `N = 4`, `N = 5`) | Yes (`NPT`) | `53/56`, `271/292`, `11/12` |

---

## Layer 1 — Prior Art Split & Exact Scope Caveats

### Credited Prior Art vs. New Result
- **Credited Prior Art:**
  - **Yokoo, Sakurai, & Matsubara (GEB 2004):** False-name-proof combinatorial auction framework.
  - **Iwasaki et al. (AAMAS 2010):** Continuous-domain `2/(m+1) = 2/3` ARP guarantee.
  - **Precursors:** [Gem 001](../001_fnp_staircase/README.md) (`3/4` deterministic staircase at `V = 4`) and [Gem 002](../002_fnp_randomized_12_13/README.md) (`12/13` randomized pinch at `V = 3`, which introduced the geometric Farkas upper-bound + Cauchy-real `RealR` template extended here).
- **New Result:** The exact `V = {1, 2, 3, 4}` randomized pinch constant **`28/31`**, the explicit `D = 62` 125-state all-`k` FNP lottery (`d62FullMech`), the closed-form harmonic Farkas sequence `U_4(N)`, and the `boundedRegR` Cauchy-real refinement (`boundedRegR_W_of_coords` + `leR_embedQ_iff`).

### Exact Scope & Limitations (Zero Overclaim)
1. **Strictly `m = 2`, `V = {1, 2, 3, 4}`, single-minded bidders, `NPT` monetary payments (`0 <= p_i <= v_i * x_i`):** Does not apply to payment-free settings or `V >= 5` (at `V = 5`, exact LP efficiency drops to `155/173 = 0.8960` and transplanting `D = 62` incurs FNP violations).
2. **Anonymity & `RealR` scope:** The Lean Cauchy-real upper bound (`farkas_ub_V4_real_R`) quantifies over anonymous summary-profile mechanisms with `boundedRegR` welfare sequences. Non-anonymous equivalence at `N = 3` (`t* = 53/56`, gap `0.000e+00`) is independently verified by a `14,001`-variable, `191,952`-constraint real-valued ordered-list LP; non-anonymous equivalence for `N >= 4` is not proved in Lean.
3. **Deterministic convex-hull check:** The `t_mix = 3/4` convex-mixture upper bound is verified numerically over the `19`-rule valid deterministic FNP library across all `6,175` profiles (`n = 2..5`), not as a universal Lean theorem over all conceivable deterministic rules.
