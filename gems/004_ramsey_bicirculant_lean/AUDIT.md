# Adversarial Review & Scope Audit Summary (`DRILL-004`)

Before publication, `DRILL-004` underwent independent multi-angle adversarial review covering formal specification soundness, prior-art attribution, non-vacuity, mutation testing, and plain-language accuracy.

## Checks Completed & Issues Resolved Prior to Release
1. **Closed End-to-End Lean 4.34.0 Composition (Zero Unbridged Gap):** Replaced separate CNF-only LRAT replay (`Cell10_40.lean`) and small-order bridge instantiation (`n = 10`) with fully closed, end-to-end kernel theorems `Full10_40.no_bicirculant_ramsey_3_10_40` (`n = 40`) and `Full11_48.no_bicirculant_ramsey_3_11_48` (`n = 48`). Every clause in both core CNFs (`8,575` clauses for `(3, 10; 40)` and `16,062` clauses for `(3, 11; 48)`) is proved inside Lean to follow from `G.CliqueFree 3 ∧ NoIndSet G k` under `canonShiftEquiv m`, and `ctx_eq_all_parts : core_ctx = all_parts := rfl` guarantees exact definitional identity with the LRAT-refuted formula.
2. **Strict Axiom Audit (`0 Lean.ofReduceBool`, `0 native_decide`, `0 sorry`):** Independently verified `#print axioms` directly in Lean `4.34.0` on `Full10_40.no_bicirculant_ramsey_3_10_40`, `Full11_48.no_bicirculant_ramsey_3_11_48`, and `Witness22.mckay_3_7_22_nonvacuity`; all three depend strictly on `[propext, Classical.choice, Quot.sound]`.
3. **Kernel-Checked Positive Witness (`Witness22.lean`):** Supplemented the `n = 8` Wagner graph check with a full Lean kernel proof (`Witness22.mckay_3_7_22_nonvacuity`) that the unique McKay `(3, 7; 22)` bicirculant graph satisfies `IsAut`, `HasTwoCycles 11`, `CliqueFree 3`, and `indepNum = 6`, proving the definitions are non-vacuous at tight Ramsey parameters.
4. **`4/4` Adversarial Mutations Rejected by the Lean Kernel:**
   - `Mut1_drop_sym`: Removing the `[m, m]` cycle-type symmetry premise → rejected by Lean.
   - `Mut2_indep_lt6`: Tightening the witness independence bound from `< 7` to `< 6` → rejected by Lean (`indepNum = 6`).
   - `Mut3_bad_lrat`: Corrupting an indispensable LRAT derivation step → rejected by both `lrat-check` and Lean `FromLRAT`.
   - `Mut4_bad_witness`: Corrupting a required orbital clause witness while preserving clause identifiers → rejected by Lean (`checkFmla = true` fails `rfl`).
5. **External Catalogue & Prior-Art Checks:** Canonical equivalence against all `390,129` graphs in McKay's complete catalogues (`r36_{6..16}.g6`, `r37_22.g6`) matched `7/7` cells with `0` mismatches; prior-art audit confirmed `0` prior Lean/LRAT symmetric-class Ramsey exclusion theorems at open `R(3, k)` orders while crediting Angeltveit (`arXiv:2401.00392`), Radziszowski (`DS1.17`), and McKay.

## Explicit Scope Boundaries
- Excludes graphs with a fixed-point-free `[m, m]` bicirculant automorphism at `(3, 10; 40)` and `(3, 11; 48)`. Does **not** resolve the unrestricted open Ramsey numbers `R(3, 10) ∈ {40, 41}` or `R(3, 11) ∈ [47, 50]`.
- Computational maxima `a_2(k) = {7: 22, 8: 26, 9: 32, 10: 38, 11: 44}` and McKay catalogue comparisons are explicitly reported as computational companions rather than Lean-kernel theorems.
