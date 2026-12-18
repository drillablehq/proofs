# Gem 004 — Single-Kernel Lean 4 Proofs Ruling Out Bicirculant Ramsey Graphs at Open Orders `(3, 10; 40)` and `(3, 11; 48)`

- **ID:** `PRF-004` *(formerly `DRILL-004`)* | **Domain:** Extremal Combinatorics / Ramsey Theory (`R(3, 10) ∈ [40, 41]`, `R(3, 11) ∈ [47, 50]`)
- **Lean 4.34.0 Kernel Proofs (`Mathlib` + `FromLRAT`, zero `ofReduceBool`):**
  - [Full10_40.lean](lean_project/Probe/Full10_40.lean) — closed theorem `Full10_40.no_bicirculant_ramsey_3_10_40`
  - [Full11_48.lean](lean_project/Probe/Full11_48.lean) — closed theorem `Full11_48.no_bicirculant_ramsey_3_11_48`
  - [Witness22.lean](lean_project/Probe/Witness22.lean) — kernel-checked McKay `(3, 7; 22)` bicirculant positive witness `mckay_3_7_22_nonvacuity`
  - [BridgeCore.lean](lean_project/Probe/BridgeCore.lean) — generic conjugation WLOG (`L1`) and orbital-CNF soundness (`L2`) bridge (`1,089` total theorems across `30` modules, `0 sorry`, `0 warnings`, `0 native_decide`, `0 Lean.ofReduceBool`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
- **Independent Zero-Trust Verifier:** [verify.py](verify.py) (replays **every RUP derivation step** of both `core10_40.lrat` (`8,575` clauses) and `core11_48.lrat` (`16,062` clauses) from scratch in pure Python, checks SHA-256 hashes, rejects corrupted LRAT controls, and audits all `30` Lean modules)
- **Adversarial Audit Summary:** [AUDIT.md](AUDIT.md)

---

## Layer 0 — Plain English (ASD-STE100)

### 1. The Problem
A classic question in Ramsey theory asks: how large can a graph be if it contains **no triangle (`K_3`)** and **no independent set of size `k`**? The exact thresholds `R(3, 10)` (currently known only to lie in `[40, 41]`) and `R(3, 11)` (currently known only to lie in `[47, 50]`) remain open.

Because searching all arbitrary 40- or 48-vertex graphs is intractable, mathematicians frequently construct Ramsey lower bounds using highly symmetric **bicirculant graphs** — graphs whose vertices split into two equal cycles of length `m` shifted by a fixed-point-free automorphism of cycle type `[m, m]`.

### 2. What We Proved (Two Closed End-to-End Lean 4 Kernel Theorems)
We prove **end-to-end inside the Lean 4.34.0 kernel** — with **no external SAT trust**, **no `Lean.ofReduceBool`**, and **no `sorry`** — that **no bicirculant graph** can witness either open order `n = 40` for `R(3, 10)` or `n = 48` for `R(3, 11)`:

```lean
theorem Full10_40.no_bicirculant_ramsey_3_10_40 :
    ∀ (G : SimpleGraph (Fin 40)),
      (∃ σ : Equiv.Perm (Fin 40), IsAut G σ ∧ HasTwoCycles 20 σ) →
      ¬ (G.CliqueFree 3 ∧ G.indepNum < 10)

theorem Full11_48.no_bicirculant_ramsey_3_11_48 :
    ∀ (G : SimpleGraph (Fin 48)),
      (∃ σ : Equiv.Perm (Fin 48), IsAut G σ ∧ HasTwoCycles 24 σ) →
      ¬ (G.CliqueFree 3 ∧ G.indepNum < 11)
```

To certify that the formal definitions (`IsAut`, `HasTwoCycles`, `CliqueFree 3`, `indepNum`) are non-vacuous, we also prove inside the same Lean kernel that the unique McKay `(3, 7; 22)` bicirculant Ramsey graph satisfies them:

```lean
theorem Witness22.mckay_3_7_22_nonvacuity :
    ∃ G : SimpleGraph (Fin 22),
      (∃ σ : Equiv.Perm (Fin 22), IsAut G σ ∧ HasTwoCycles 11 σ) ∧
      G.CliqueFree 3 ∧ G.indepNum = 6
```

| Theorem | Open Survey Interval | Core Orbital Clauses (`U`) | Lean 4.34.0 Kernel Axioms | `Lean.ofReduceBool` |
|---|---|---:|---|:-:|
| `no_bicirculant_ramsey_3_10_40` | `R(3, 10) ∈ [40, 41]` | `8,575` (`453` TRI, `8,122` IND) | `[propext, Classical.choice, Quot.sound]` | **None** |
| `no_bicirculant_ramsey_3_11_48` | `R(3, 11) ∈ [47, 50]` | `16,062` (`583` TRI, `15,479` IND) | `[propext, Classical.choice, Quot.sound]` | **None** |
| `mckay_3_7_22_nonvacuity` | Tight `(3, 7; 22)` witness | Positive control (`α = 6`) | `[propext, Classical.choice, Quot.sound]` | **None** |

### 3. Why This Matters
- **Rules out bicirculant search at open `R(3, 10)` and `R(3, 11)` orders:** Future constructive lower-bound searches for `R(3, 10) >= 41` or `R(3, 11) >= 49` must break `[m, m]` bicirculant symmetry (and computational cross-checks also map the exact bicirculant maxima `a_2(k) = {7: 22, 8: 26, 9: 32, 10: 38, 11: 44}`, matching McKay's complete `390,129`-graph catalogues with `0` mismatches).
- **Single-kernel SAT-to-graph bridge template:** Demonstrates sharded `FromLRAT` refutation bridged directly to Mathlib `SimpleGraph` definitions without `native_decide` or `Lean.ofReduceBool`, keeping the entire trusted computing base inside the standard Lean 4 kernel.

---

## Layer 1 — Prior Art Split & Exact Scope Caveats

### What Is Prior Art (Credited) vs. What Is New
- **Credited Prior Art:**
  - **Radziszowski Dynamic Survey (`DS1.17`):** Established `R(3, 10) ∈ [40, 41]`, `R(3, 11) ∈ [47, 50]`, `R(3, 12) ∈ [53, 59]`.
  - **Angeltveit (`arXiv:2401.00392`) & Exoo / Goedgebeur–Radziszowski:** Established the best known unrestricted bounds on `R(3, 10)` and `R(3, 11)`.
  - **McKay complete Ramsey catalogues (`r36_*`, `r37_22.g6`):** Complete small-order `(3, k)` graph catalogues used for independent canonical verification (`390,129` graphs, `0` mismatches).
  - **Mathlib `Mathlib.Tactic.Sat.FromLRAT`:** Kernel-checked LRAT proof checker used as the refutation backend.
- **Genuinely New Contribution:**
  - Closed, zero-`ofReduceBool` Lean `4.34.0` kernel proofs (`no_bicirculant_ramsey_3_10_40` and `no_bicirculant_ramsey_3_11_48`) combining generic `[m, m]` conjugation WLOG, orbital-clause witness soundness, sharded `FromLRAT` refutation, and the kernel-checked `(3, 7; 22)` non-vacuity witness.

### Exact Scope & Limitations (Zero Overclaim)
1. **Restricted symmetry class only:** Both theorems exclude **bicirculant graphs** (graphs admitting a fixed-point-free automorphism of cycle type `[m, m]`). They do **not** resolve the unrestricted Ramsey numbers `R(3, 10) ∈ {40, 41}` or `R(3, 11) ∈ [47, 50]`.
2. **Workstation RAM for full Mathlib rebuild:** Unlike `PRF-001..003` (`Init`-only), full Lean recompilation from scratch requires Mathlib (`leanprover/lean4:v4.34.0`, pinned in `lean_project/lake-manifest.json`) and ~`24–48 GB` RAM on a workstation (`lake build Probe.Full10_40 Probe.Full11_48 Probe.Witness22`). The lightweight standalone verifier `verify.py` replays every LRAT step of both proofs and audits all `30` Lean source modules in `~2` seconds on any machine.

---

## Layer 2 & Layer 3 — Reproduce From Scratch

```bash
# 1. Fast (~2s) zero-trust pure-Python verification of BOTH full LRAT proofs + all 30 Lean modules:
python3 verify.py

# 2. Full single-kernel Lean 4.34.0 + Mathlib rebuild from scratch (requires >=32 GB RAM for 10_40, >=48 GB for 11_48):
cd lean_project
lake exe cache get
lake build Probe.BridgeCore Probe.Witness22 Probe.Full10_40 Probe.Full11_48
```
