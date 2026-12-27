# Independent Audit Summary: `PRF-006` (35 Lean 4 Kernel-Certified Non-Binary Code Upper Bounds over `F_3`, `F_4`, `F_5`)

## 1. Machine-Checked Kernel Verification (`Lean 4.34.0`)
- **File:** [`QarySubspaceBounds.lean`](QarySubspaceBounds.lean) (`Init`-only, `0` Mathlib imports, `166` theorems). It compiles and checks all 35 certificates by kernel `decide` in `~19 s`.
- **Zero banned constructs:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` compiler warnings.
- **Axioms:** All exported theorems depend strictly on standard kernel axioms (`[propext, Classical.choice, Quot.sound]`).
- **Layer A: First-Principles Concrete Code Proofs (`C : List (Fin 6 → F4)`, `C.Nodup`, `hammingDist x y ≥ 3`):**
  - `QarySubspaceBounds.coset_collision_bound` and `QarySubspaceBounds.hash_collision_ge_cosetLB` prove universal integer convexity `cosetLB M K` for arbitrary bucket hashes.
  - `QarySubspaceBounds.Vec.delsarte_krawtchouk_nonneg` proves universal Delsarte Krawtchouk positivity over `F_4^n` for every length `n` and degree `k`.
  - `QarySubspaceBounds.Vec.sum_scaling_chi` evaluates closed-form monomial scaling averages over `(F_4^×)^n` for arbitrary length `n`.
  - `QarySubspaceBounds.coord3_collision_ineq`, `QarySubspaceBounds.r6_collision_ineq`, `QarySubspaceBounds.r3r3_collision_ineq`, and `QarySubspaceBounds.p3_collision_ineq` prove exact subspace coset-collision inequalities on concrete quaternary codes.
  - `QarySubspaceBounds.delsarte_lp_a4_6_3_le_179` proves the classical Delsarte (1973) LP ceiling (`896/5 = 179.2`, hence `C.length ≤ 179`).
  - `QarySubspaceBounds.a4_6_3_le_173` proves the 4-line Krawtchouk plus coordinate-triple upper bound (`C.length ≤ 173`).
  - `QarySubspaceBounds.a4_6_3_le_172` proves the sharp `F_4`-subspace upper bound (`C.length ≤ 172`), beating Litjens-Polak-Schrijver (2017, `176`) by `4`.
- **Layer B: Exact-Integer Farkas Kernel Checker and All 35 Per-Row Theorems:**
  - `QarySubspaceBounds.farkas_cert_sound` proves soundness of `checkCert cert = true` over `QaryCodeDist q n d M`. The kernel regenerates Krawtchouk polynomials, subspace weight enumerators, exact MacWilliams duals, non-negative coefficients, and strictly negative right-hand sides.
  - All `35/35` individual named kernel theorems (`refute_a3_9_3_M922` through `refute_a5_11_5_M43583`) are proved via `farkas_cert_sound ... (by decide)`.
  - `32/35` theorems require zero external hypotheses (`AllCapsHold = True`).
  - `3/35` theorems (`refute_a3_10_4_M888`, `refute_a4_9_3_M9015`, `refute_a4_12_8_M234`) carry an explicit `CapHolds` hypothesis in their Lean signatures. Those caps are `A_3(7,4)<=33`, `A_4(8,3)<=2340` (already superseded by our zero-external `refute_a4_8_3_M2252`), and `A_4(11,8)<=60`.

## 2. Zero-Dependency Exact Rational Certificate Cross-Verifier (`verify.py`)
- **Certificate bundle:** [`certificates_q3_q4_q5.json`](certificates_q3_q4_q5.json) (`SHA-256: 881ee12323d0fadb47d81f08e99346045ae248a2a6f88a509587ab2cd7e7bf46`, `35` sharpest bounds across `q = 3, 4, 5`).
- **Pure-stdlib rational replay:** [`verify.py`](verify.py) regenerates every Krawtchouk polynomial, subspace weight enumerator (`COORD_s`, `R_b`, `P_b`, `MDS`, `HEX_6_3`, `C1^c`), MacWilliams dual, and coset-collision bound in `fractions.Fraction`. It verifies `35/35` certificates in `8-20 ms` with zero LP solvers and zero floats.

## 3. Positive and Negative Controls (Soundness Checks)
- **Known-exact Brouwer positive controls (`83/83`):** We tested the identical `F_q`-subspace LP on `83` exact Brouwer entries (`LB = UB`) across `q = 3, 4, 5`. Result: `0/83` false refutations (`0%` false-positive rate).
- **Random nonlinear code controls (`60/60`, embedded in `verify.py`):** We generated `60` random nonlinear codes (`20` each over `F_3`, `F_4`, `F_5`). Every Krawtchouk and coset-collision inequality passed with `0` violations.
- **Corrupted-certificate negative controls (`2/2`, embedded in `verify.py`):** Tampering a multiplier to `y = 0` or over-claiming `M - 1` without a valid dual fails closed (`2/2` rejected).

## 4. Prior-Art Split and Anti-Overclaim Audit
- **Credit split:**
  - **Delsarte (1973):** Classical LP bound (`A_4(6, 3) <= 179`, formalized as `delsarte_lp_a4_6_3_le_179`).
  - **Litjens, Polak, and Schrijver (2017):** SDP bound `A_4(6, 3) <= 176` in Brouwer's table.
  - **Tseng and Yu (`arXiv:2612.18146`, Dec 2026):** Binary (`q = 2`) integer-projection LP cuts. Binary bounds are excluded from `PRF-006`.
  - **Kapralov (Nov 2026):** `A_4(9, 7) = 18`. Trivial shortening corollaries `A_4(10, 7) <= 72`, `A_4(11, 7) <= 288`, and `A_4(12, 7) <= 1152` are excluded from the 35-bound count.
  - **Hashimoto (`10.5281/zenodo.24912279`, Dec 2026) and Vander Galien (`10.5281/zenodo.25161089`, Dec 2026):** Concurrent Zenodo non-binary upper bounds. Against Vander Galien v1.0 and v1.1, `PRF-006` is tighter on `14` entries and unique on `1` (`A_3(10,4)<=887`). It ties `9` entries (including `A_4(6,3)<=172`) and is looser on `11`. All `35` entries carry pure-kernel `Init`-only Lean 4.34.0 proofs.
- **Concrete vs. distributional scope disclosure:** `a4_6_3_le_172` is proved from scratch on concrete finite `List (Fin 6 → F4)` codes. The 35 `refute_a*` theorems prove exact Farkas infeasibility for any `QaryCodeDist q n d M`. Layer A instantiates this model over `F_4^6`, and `verify.py` cross-checks it on `60/60` random nonlinear codes over `F_3`, `F_4`, and `F_5`.
