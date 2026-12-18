# Adversarial Review & Scope Audit Summary (`DRILL-003`)

Before publication, `DRILL-003` underwent independent multi-angle adversarial review covering formal specification soundness, prior-art attribution, baseline dominance, and plain-language accuracy.

## Checks Completed & Issues Resolved Prior to Release
1. **Honest Hybrid Certificate Scope (No Single-Kernel Overclaim):** Clarified explicitly that `CoveringZ15xZ12.lean` (`61` theorems, `0 sorry`, `[propext, Quot.sound]`) certifies `Z_15 x Z_12` stabilizer equivariance and `anchored_covering`, while the `w <= 13` lower bound is certified by dual independent SAT solvers (`CaDiCaL + ITotalizer` and `Kissat + Sinz` reversed XOR tree) checked by `drat-trim` (`3/3` corrupted proofs rejected).
2. **Exact Lean-to-Matrix & CNF Semantic Bridge (`verify.py`):** Verified all `129,600` entries of `Hx` and `Hz` against the Lean formulas and `raw_360.npz`, checked quotient-basis completeness (`rank = 188/188`) and symplectic duality (`rank = 16/16`), audited all `8` saved CNF files via exact SHA-256 + unit propagation, and verified `12/12` independently corrupted certificate bundles are rejected fail-closed.
3. **SAT-Side `w <= 14` Non-Vacuity & Small-`n` Exhaustive Differential Check:** Verified that relaxing only the cardinality bound from `w <= 13` to `w <= 14` yields valid weight-14 physical logical operators (`4/4` SAT) under both solvers and both encodings, and verified `0` discrepancies across `56` cells (`1,064,960` vectors) on `4` small Bivariate Bicycle codes against exhaustive `GF(2)` brute force.
4. **Honest Prior-Art & Baseline Attribution:** Credited Bravyi et al. (*Nature* 2024, `arXiv:2308.07915`) for Bivariate Bicycle codes and translation automorphisms, credited `arXiv:2606.02418v1` Table V for the `[[360, 16]]` code polynomials and `d <= 14` upper bound, and audited subsequent 2026 preprints (`arXiv:2606.12445v1`, `arXiv:2609.39395v2`) to confirm the `d >= 14` lower bound for `[[360, 16]]` remained unclosed.
5. **No Extrapolation of `w <= 11` Speedups:** Restricted the `85x–158x` combined-OR orbit-anchoring speedup numbers strictly to the measured 32-cell `w <= 11` benchmark suite rather than extrapolating them to `w <= 13`.

## Explicit Scope Boundaries
- Certifies the exact code distance `d_X = d_Z = 14` (`d = 14`) of the `l = 15, m = 12` `[[360, 16]]` Bivariate Bicycle CSS code (`A = y^2 + y^4 + x^3`, `B = y^6 + x^2 + x^4`). Does not claim a circuit-level distance `d_circ`.
- The trusted checking base consists of Lean `4.34.0` (for symmetry equivariance and orbit covering), `drat-trim` (for all `8` UNSAT proofs across two independent encodings), and the audited CNF-to-GF(2) bridge script `verify.py`.
