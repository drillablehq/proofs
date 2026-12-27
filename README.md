# Drillable Verified Frontier Proofs (`github.com/drillablehq/proofs`)

[![Verify All Proofs](https://github.com/drillablehq/proofs/actions/workflows/verify.yml/badge.svg)](https://github.com/drillablehq/proofs/actions/workflows/verify.yml)

Every theorem in this repository is **drillable from plain English all the way down to the Lean 4 kernel**:
1. **Plain-English ASD-STE100 explanation + real-world impact** (Layer 0)
2. **Explicit prior-art split and exact scope caveats** — zero overclaiming (Layer 1)
3. **Adversarial review & scope audit summary** documenting every objection verified before release (Layer 2)
4. **One-command zero-trust verification** — `Init`-only Lean 4 (`0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only) plus exact rational arithmetic scripts (Layer 3)

Verify every proof in this repository from scratch with one command (or pass `--gem PRF-007` to verify a single gem):
```bash
python3 verify_all.py
```

AI coding and math agents: see [`AGENTS.md`](AGENTS.md) for fast entry points and context-budget tips.

---

## Published Proofs Catalog (`registry.json`)

| ID | Title | Key Verified Result | Lean 4 Kernel | Exact Cross-Verifier | Audit Summary |
| :--- | :--- | :--- | :---: | :---: | :---: |
| **`PRF-001`** | [Exact Finite-Grid Efficiency Limit for Deterministic FNP Auctions](gems/001_fnp_staircase/README.md) | `r*(V) = (2k+1)/(3k+1)` for all `V >= 3` (`k = floor((V-1)/2)`), tight via `ceil(ab/2)`-ARP (`IsFNPPerm`) | `85` theorems (`0 sorry`) | `100,002` `n <= 5` splits (`V = 3..16`, `0` viols) | [AUDIT.md](gems/001_fnp_staircase/AUDIT.md) |
| **`PRF-002`** | [Exact Asymptotic `12/13` Limit for Randomized FNP Auctions (`m=2, V=3`)](gems/002_fnp_randomized_12_13/README.md) | `lim_{N->inf} r*_rand(2, 3, N) = 12/13` (`92.31%`), explicit 64-state `D = 26` all-`k` FNP lottery + `U(N)` Farkas ceiling | `92` theorems (`0 sorry`) | `2,139,696` `k = 1..5` + `20k` random splits (`0` viols) | [AUDIT.md](gems/002_fnp_randomized_12_13/AUDIT.md) |
| **`PRF-003`** | [Machine-Certified Exact Distance `d = 14` for the `[[360, 16]]` Bivariate Bicycle Code](gems/003_qec_360_16_14/README.md) | Closes `arXiv:2606.02418v1` gap: exact `d([[360, 16]]) = 14` (`d_X = d_Z = 14`) via Lean 4 `Z_15 x Z_12` covering + dual-solver (`CaDiCaL`/`Kissat`) `drat-trim` proofs | `61` theorems (`0 sorry`) | `129,600` matrix entries, `8` CNFs, `56` small-`n` cells, `12/12` corrupt bundles rejected | [AUDIT.md](gems/003_qec_360_16_14/AUDIT.md) |
| **`PRF-004`** | [Single-Kernel Lean 4 Proofs Ruling Out Bicirculant Ramsey Graphs at `(3, 10; 40)` and `(3, 11; 48)`](gems/004_ramsey_bicirculant_lean/README.md) | Closed Lean `4.34.0` + `FromLRAT` theorems (`0 ofReduceBool`) ruling out `[20,20]` & `[24,24]` bicirculant Ramsey graphs at open orders `n = 40, 48` + McKay `(3,7;22)` kernel witness | `1,089` theorems across `30` modules (`0 sorry`, `Mathlib`) | Pure-Python full LRAT replay (`8,575` + `16,062` clauses, `86,116` steps, `2/2` corrupt rejected) | [AUDIT.md](gems/004_ramsey_bicirculant_lean/AUDIT.md) |
| **`PRF-005`** | [Exact Asymptotic `28/31` Limit for Randomized FNP Auctions (`m=2, V=4`)](gems/005_fnp_randomized_28_31/README.md) | `lim_{N->inf} r*_rand(2, 4, N) = 28/31` (`90.32%`), explicit 125-state `D = 62` all-`k` FNP lottery + denominator-free Cauchy-real Farkas ceiling `U_4(N)` | `117` theorems (`0 sorry`, `Init`-only) | `125` states + `20,000` live `1 -> k` splits (`0` viols) + `P49/P50` LP closure | [AUDIT.md](gems/005_fnp_randomized_28_31/AUDIT.md) |
| **`PRF-006`** | [35 Lean 4 Kernel-Certified Non-Binary Hamming Block Code Upper Bounds (`q = 3, 4, 5`)](gems/006_qary_subspace_code_bounds/README.md) | `35` individual Lean 4.34.0 kernel-certified Hamming bounds across Brouwer's `q = 3, 4, 5` tables (`32` zero-external) + first-principles `F_4^6` proof of `A_4(6, 3) <= 172` (was `176`) | `166` theorems (`0 sorry`, `Init`-only) | `35/35` pure-rational Farkas certs (`20 ms`) + `60/60` random nonlinear codes + `2/2` corrupt rejected | [AUDIT.md](gems/006_qary_subspace_code_bounds/AUDIT.md) |
| **`PRF-007`** | [33 Lean 4 Kernel-Verified Regular `(3, L)` Girth-12 QC-LDPC Lifting Records (`L = 4..36`)](gems/007_qc_ldpc_girth12_lifting/README.md) | `33` consecutive Lean 4.34.0 exact girth-12 matrices (`9` Table III beaten up to `-20.6%`, `5` open filled, `16` beyond Table III) + `girth12_moore_bound` + `5` C++20 optimality certifiers (`L = 4..8`) + Moore-tight `GH(2, 8)` | `96` theorems (`0 sorry`, `Init`-only) | `33/33` Tanner BFS + Lean parity (`13.5 s`) + `36/36` corruptions rejected + `GH(2, 8)` `Z_13` quotient | [AUDIT.md](gems/007_qc_ldpc_girth12_lifting/AUDIT.md) |
| **`PRF-008`** | [Two-Coset Torus-Cubing Lower Bounds for Permutation Arrays `M(q+1, q-3)` and Sporadic `GF(25)` Order-3 Closure](gems/008_permutation_arrays_mnd/README.md) | Universal `M(q+1, q-3) >= 2q^3 - 2q` for all prime powers `q >= 4` + sporadic `M(26, 22) >= 46,800` (`+200%`) + `6` isolated records + `9` large-`q` theorem witnesses + `3` subsumed + `7` structural walls | `56` theorems (`0 sorry`, `Init`-only) | `17/17` prime powers + `18/18` coset certs vs all `|PGL(2,q)|` (`5.9 s`) + `4/4` negative controls + `MANIFEST.sha256` | [AUDIT.md](gems/008_permutation_arrays_mnd/AUDIT.md) |
| **`PRF-009`** | [Primorial Spectral Gaps, Zhang Question 5.1, and Barely Lonely Runners](gems/009_barely_lonely_runners/README.md) | Unconditional Zhang Q5.1 (`N >= 7`), primorial spectral-gap & dual families (`E_8 #1/#2`), multi-runner & `k=2` top-end Q5.2 necessity, `(1/2) n ln n` envelope, + `45` new `E_9..E_21` (`331.96B` exact nodes, `0` Schur-free) | `60` theorems (`0 sorry`, `Init`-only) | `10/10` zero-float suites (`18.7 s`): `7,448` `p_0`-tilings, `481` `e^m` pairs, `45` `E_9..E_21`, CSV parity, `4/4` neg. controls + `MANIFEST.sha256` | [AUDIT.md](gems/009_barely_lonely_runners/AUDIT.md) |
| **`PRF-010`** | [Real Golomb Rulers: Exponential Denominators, Sharp `n = 8` Threshold, and Quadratic Non-Integral Optima](gems/010_real_golomb_rulers/README.md) | Chamber-doubling lifting (all `n >= 7`; fractional length `L not in Z` iff `n >= 8`), `q_max(n) >= 7^floor((n-4)/11)` & Nathanson dilation bound, exact `2^a 3^b 5^c 7^d` realizability, quadratic decoupling `limsup <= 2`, `1.33M`-LP census (`0 < G_Z`), + `71x` C++17 B&B | `150` theorems (`0 sorry`, `Init`-only) | `8/8` zero-float suites (`-I -O`): `6` amplifiers + Lean parity, `57/57` `n=4..60`, `256/256` smooth tuples, `10/10` Singer + Erdos-Turan, `4/4` neg. controls + `MANIFEST.sha256` | [AUDIT.md](gems/010_real_golomb_rulers/AUDIT.md) |
| **`PRF-011`** | [Compact Exact Discharging Certificates for Identifying Codes on Archimedean Grids](gems/011_archimedean_identifying_codes/README.md) | Exact `d*(3.4.6.4) = 11/30` (`199` rules, `Q = 60`), `7/22 <= d*(3^2.4.3.4) <= 9/28` (`90.9%` of Sampaio v4 gap closed, `674` exact `QQ` rules), `89/207 <= d*(4.6.12) <= 13/30` (`5.2 KB`, `81` rules, `Q = 89,424`, 64-bit cyclic DP over `2^36` patterns), + `6^3` `B_3` benchmark `>= 17/41` | `117` theorems (`44` public + `73` private, `0 sorry`, `Init`-only) | `4/4` zero-float suites (`-I -O`): `6,016` + `101,217` + `217,771` exact balls + C++17 6-step cyclic DP (`2,566` states, `112,554` edges) + periodic witnesses | [AUDIT.md](gems/011_archimedean_identifying_codes/AUDIT.md) |
| **`PRF-012`** | [Sharp Circuit-Rank Threshold for Holographic Bell-Extractability](gems/012_holographic_superbalance/README.md) | Universal unicyclic non-saturation (`b_1(W) <= 1`, all `N >= 2`, arbitrary bulk outside `W`) + real-weight Theorem 2 vs. global NBE (`tau_max = 0`) of the `32`-vertex unit-weight `C_6 vee C_6` pure cactus (`b_1 = 2`, `N = 9`, `32 x 44` & compact `32 x 22` contraction maps), refuting Cactus & Outerplanar global BE conjectures | `163` theorems (`11` headline, `0 sorry`, `Init`-only) | `8/8` zero-dependency suites (`-I -O`): Lean audit, `G_pure8` + `30` unicyclic/high-genus graphs, `88,161` `N=6` facets, Tier 2/3 surgeries, `e_27` (`Z_2 x Z_2`), `e_15` + Lean parity + `MANIFEST.sha256` | [AUDIT.md](gems/012_holographic_superbalance/AUDIT.md) |

**Totals:** **`2,252` zero-sorry Lean 4.34.0 theorems** (zero `sorry`, zero `native_decide`, zero `ofReduceBool`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and full standalone verification scripts (`verify_all.py`).

---

## Repository Structure (Built to Scale)

- [`registry.json`](registry.json) — Machine-readable manifest powering both `verify_all.py` and [drillable.com/proofs](https://drillable.com/proofs).
- [`verify_all.py`](verify_all.py) — Compiles every registered `.lean` proof (checking `#print axioms`, `0 sorry`, `0 warnings`, `0 native_decide`), runs every exact verifier script, checks for internal path/jargon leaks, and emits [`VERIFICATION_RECEIPT.json`](VERIFICATION_RECEIPT.json).
- `gems/<NNN>_<slug>/` — Self-contained folder per published proof containing its ASD-STE100 `README.md`, `AUDIT.md`, `.lean` proof, and standalone exact verifier.
- [`GEM_WRITEUP_TEMPLATE.md`](GEM_WRITEUP_TEMPLATE.md) — Standard 4-layer ASD-STE100 template for incoming proofs.
