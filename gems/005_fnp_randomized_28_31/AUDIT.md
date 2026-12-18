# Independent Audit Summary — `DRILL-005` (`m = 2, V = {1, 2, 3, 4}`, Exact `28/31` Pinch)

## 1. Machine-Checked Kernel Verification (`Lean 4.34.0`)
- **File:** [randomized_fnp_28_31.lean](randomized_fnp_28_31.lean) (`Init`-only, `0` Mathlib imports, `117` theorems).
- **Zero banned constructs:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` compiler warnings.
- **Axioms:** All exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (purely constructive lemmas depend only on `[propext, Quot.sound]`).
- **Key kernel theorems:**
  - `Pinch28_31.d62FullMech_isFNP_allK`: arbitrary-arity `1 -> k` (`k >= 1`) FNP for `d62FullMech` over `BidList`.
  - `Pinch28_31.d62_mech_universal_sound_allK`: full `IsSym ∧ IsFeas ∧ IsNPT ∧ IsIR ∧ IsDSIC ∧ IsFNP ∧ IsFNP_allK` + `>= 28/31 * OPT` for all valid `BidList` (`n >= 2`).
  - `Pinch28_31.farkas_ub_universal`: `BidList` `FullMechanism` universal upper bound `U_4(N) -> 28/31`.
  - `Pinch28_31_Real.farkas_ub_V4_real_R`: denominator-free Cauchy-real (`RealR := Nat -> Nat`) upper bound using `boundedRegR` (proved automatically closed under `regularR` coordinate sequences via `boundedRegR_W_of_coords`, with `half_v4_witness_boundedRegR` verifying fractional value-4 allocations are included, `leR_embedQ_iff` proving exact rational order reflection, and `realAxioms_nonvacuous` proving satisfiability).

## 2. Independent Numerical & Solver Cross-Checks
- **Standalone pure-Fraction verifier (`verify.py`):** Verifies all `125` canonical states, `625` payment entries, tight `28/31` witness at `(0, 0, 1)`, `20,000` live messy random draws (`n <= 20`, `1 -> k` splits `k = 1..6`, `0` violations), and exact `U_4(N)` residuals for `N = 3..12`.
- **Dual-solver verification:** `N = 9` exact rational Farkas system independently checked in both `Z3` and `cvc5 1.5.0` (`gt = unsat`, `ge = sat`).
- **Axiom necessity & non-anonymous closure (`N = 3`):**
  - Dropping any single axiom (`FNP`, `DSIC`, `IR`, `NPT`, or `FEAS`) strictly increases `t*` above `53/56` (`+0.0536` for `FNP/DSIC/IR/NPT`, `+0.0179` for `FEAS`).
  - Solving the `14,001`-variable, `191,952`-constraint non-anonymous, real-valued ordered-list LP at `N = 3` gives `t* = 53/56` (`gap = 0.000e+00`).
- **Deterministic-mixture baseline (`n = 2..5`):** Exhaustive audit of `37` candidate deterministic rules (`19` valid FNP/DSIC/IR/NPT through `n <= 4`, including `DRILL-001`'s `V = 4` `3/4` staircase and grand-bundle Vickrey `1/2`) shows the best convex mixture over all `19` rules across all `6,175` profiles caps at `3/4 = 0.7500` (`83.04%` of `28/31`), and `d62FullMech` is outside their convex hull.
- **Prior-art audit:** Scoped `cs.GT` / `econ.TH` arXiv & Crossref audit confirmed `0` prior statements of the `28/31` finite-grid randomized pinch while crediting Yokoo–Sakurai–Matsubara (GEB 2004), Iwasaki et al. (AAMAS 2010), `DRILL-001`, and `DRILL-002`.
