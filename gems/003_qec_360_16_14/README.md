# Gem 003 — Machine-Certified Exact Distance `d = 14` for the `[[360, 16]]` Bivariate Bicycle Code

- **ID:** `PRF-003` *(formerly `DRILL-003`)* | **Domain:** Quantum Error Correction (`[[360, 16, 14]]` qLDPC / Bivariate Bicycle CSS code, `l = 15, m = 12`)
- **Lean 4 Symmetry Reduction Proof:** [CoveringZ15xZ12.lean](CoveringZ15xZ12.lean) (`Lean 4.34.0`, `Init`-only, `61` theorems, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms `[propext, Quot.sound]`)
- **Independent Hybrid Bridge Verifier:** [verify.py](verify.py) (verifies all `129,600` matrix entries against Lean, quotient-basis completeness `188/188`, `w = 14` X & Z physical witnesses, `4/4` `w <= 14` SAT non-vacuity, `56/56` exhaustive small-`n` differential cells, `8/8` dual-solver cross-encoded `w <= 13` CNF SHA-256 + unit-propagation semantics, and rejects `12/12` corrupted certificate bundles)
- **Adversarial Audit Summary:** [AUDIT.md](AUDIT.md)

---

## Layer 0 — Plain English (ASD-STE100)

### 1. The Problem
Quantum computers need error-correcting codes to protect fragile qubits from noise. A **Bivariate Bicycle (BB) code** packs many logical qubits into fewer physical qubits than standard surface codes while keeping stabilizer checks low-weight (`w = 6`).

Finding the **exact code distance `d`** — the smallest number of physical qubit errors that can corrupt a logical qubit undetected — is computationally hard (`NP`-hard in general). In June 2026 (`arXiv:2606.02418v1`, Table V), researchers published the `l = 15, m = 12` `[[360, 16]]` Bivariate Bicycle code (`A = y^2 + y^4 + x^3`, `B = y^6 + x^2 + x^4`) with an **upper bound `d <= 14`** (having certified `7/32` logical sectors), leaving exact equality `d = 14` unclosed.

### 2. What We Certified (Hybrid Lean 4 + Dual-Solver DRAT Certificate)
We close the published gap and certify the **exact code distance `d([[360, 16]]) = 14`** (`d_X = 14`, `d_Z = 14`):

- **Upper bound (`d <= 14`):** Explicit weight-14 `X` and `Z` logical operators verified directly over `GF(2)` (zero syndrome, weight `14`, stabilizer-augmented rank `173 > 172`).
- **Exact lower bound (`d >= 14`, no nontrivial logical operator of weight `<= 13`):**
  1. **Lean 4 symmetry covering (`CoveringZ15xZ12.lean`):** Machine-checked proof (`0 sorry`, `[propext, Quot.sound]` only) that `Z_15 x Z_12` translations leave the `[[360, 16]]` stabilizer matrices equivariant and map every nonzero 360-bit vector to an anchored representative (`L0`: bit `0 = 1`, or `R0`: left block all-zero and bit `180 = 1`).
  2. **Dual independent SAT + `drat-trim` UNSAT proofs at `w <= 13`:** Every anchored sector (`X_L0`, `X_R0`, `Z_L0`, `Z_R0`) is certified `UNSAT` with **two completely independent solvers and two separate cardinality/XOR encodings** (`0` shared cardinality clauses), both checked by `drat-trim`:

| Solver & Cardinality Encoding | `X_R0` | `Z_R0` | `X_L0` | `Z_L0` | Total Solve + `drat-trim` |
|---|---:|---:|---:|---:|---:|
| **CaDiCaL + ITotalizer** | `0.01s` (`s VERIFIED`) | `0.01s` (`s VERIFIED`) | `262.8s` (`s VERIFIED`) | `284.0s` (`s VERIFIED`) | `0.15` core-h solve + `0.24` core-h verify |
| **Kissat + Sinz (reversed XOR tree)** | `0.04s` (`s VERIFIED`) | `0.03s` (`s VERIFIED`) | `456.7s` (`s VERIFIED`) | `657.1s` (`s VERIFIED`) | `0.32` core-h solve + `0.43` core-h verify |

- **Non-vacuity & soundness checks:**
  - Setting the cardinality threshold to `w <= 14` on the exact same encoders yields **valid weight-14 physical logical operators (`4/4` SAT)** across both `CaDiCaL+ITotalizer` and `Kissat+Sinz`.
  - On `4` small BB codes (`56` cells, `1,064,960` vectors), both encoders match exhaustive `GF(2)` brute force with **`0` discrepancies** and exact all-solutions set equality.
  - Combined-OR orbit anchoring (`A4`) outperforms raw CaDiCaL by **`144.6x`**, BreakID + CaDiCaL by **`85.1x`**, and HiGHS ILP by **`158.0x`** on the 32-cell `w <= 11` benchmark suite (while proving that naive fixed-basis per-logical anchoring is unsound because `0/32` fixed basis logicals are translation-invariant).

### 3. Real-World Applications
- **Certified fault-tolerant qLDPC code tables:** Exact code distance (not heuristic BP-OSD upper bounds) determines whether a candidate quantum memory code truly hits its target logical error rate before hardware layout commitment.
- **Reusable combined-OR orbit-anchored SAT certification:** The symmetry-anchored combined-OR formulation transfers directly to certifying exact distances of other group-algebra qLDPC codes where raw SAT and ILP time out.

---

## Layer 1 — Prior Art Split & Exact Trust Boundary

### What Is Prior Art (Credited) vs. What Is New
- **Credited Prior Art:**
  - **Bravyi, Cross, Gambetta, Maslov, Rall, & Yoder (*Nature* 2024, `arXiv:2308.07915`):** Introduced Bivariate Bicycle qLDPC codes, translation automorphisms, and ZX duality.
  - **`arXiv:2606.02418v1` (Table V):** Published the `l = 15, m = 12` `[[360, 16]]` code polynomials (`A = y^2 + y^4 + x^3`, `B = y^6 + x^2 + x^4`) with upper bound `d <= 14` (`7/32` logicals certified).
  - The `Z_15 x Z_12` translation equivariance and orbit-covering identities in `CoveringZ15xZ12.lean` formalize established group-action mathematics for this concrete code.
- **Genuinely New Contribution:**
  - Closing the open lower bound **`d >= 14`** (hence exact **`d([[360, 16]]) = 14`**) via dual-solver, dual-encoding `drat-trim`-verified UNSAT certificates bridged to the Lean 4 covering theorem and verified against exhaustive small-`n` differential and `w <= 14` non-vacuity checks.

### Explicit Hybrid Certificate Trust Boundary (Zero Overclaim)
1. **Hybrid certificate, not single-kernel Lean LRAT:** `CoveringZ15xZ12.lean` proves `Z_15 x Z_12` matrix equivariance and `anchored_covering` inside Lean 4 (`0 sorry`). The weight `<= 13` nonexistence proof itself is certified by **dual independent SAT solvers (`CaDiCaL` + `Kissat`)**, **dual independent CNF encodings (`ITotalizer` + reversed-XOR `Sinz`)**, **`drat-trim` UNSAT proof checking** (`3/3` corrupted proofs rejected), and the Python semantic bridge verifier ([verify.py](verify.py)).
2. **Saved CNFs vs. multi-GB DRAT logs:** All `8` DIMACS CNF files (`~1.8 MB` total) and their exact SHA-256 hashes are included directly in `evidence/` so anyone can re-run `cadical`/`kissat` + `drat-trim` from scratch in ~10 minutes on a workstation without downloading `5+ GB` of raw DRAT proof streams.

---

## Layer 2 & Layer 3 — Reproduce From Scratch

```bash
# 1. Verify all 61 Lean 4.34.0 symmetry/covering theorems (0 sorry, 0 warnings)
lean CoveringZ15xZ12.lean

# 2. Verify full hybrid semantic bridge, 129,600 matrix entries, 8 CNFs,
#    w=14 non-vacuity, 56-cell small-n differential check, and 12/12 invalid-bundle rejections
python3 verify.py

# 3. Optional: re-solve & drat-trim any saved w<=13 CNF directly (e.g. X_R0 in <0.1s, X_L0 in ~4 min)
cadical evidence/X_R0_w13.cnf /tmp/X_R0.drat
drat-trim evidence/X_R0_w13.cnf /tmp/X_R0.drat
```
