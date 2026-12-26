# Independent Audit Summary: `PRF-007` (Regular `(3, L)` Girth-12 QC-LDPC Lifting, `L = 4..36`)

## 1. Self-Contained Lean 4 Kernel Proof (`QCLDPCGirth12.lean`)
- **Toolchain and trust base:** Pure `Init`-only Lean `4.34.0`. Uses zero Mathlib, `0 sorry`, `0 admit`, `0 native_decide`, `0 custom axioms`, `0 warnings`, and `0 set_option` overrides. Strictly standard kernel axioms `[propext, Classical.choice, Quot.sound]`.
- **Layer A (First-principles graph theory and Moore bound, `Sections 1-2`):**
  - Concrete bipartite regular `(3, L)` QC-LDPC Tanner graph (`TannerVertex`, `tannerAdj`, `tannerAdj_symm`) with `(L + 3) * N` vertices.
  - Bidirectional algebraic closed-walk bridge (`ClosedAltWalk`, `edge_check_var`, `edge_var_check`, `closes_at_k`, `noback_at_check`, `noback_at_var`).
  - Column-deletion invariance (`col_deletion_preserves_girth12`).
  - First-principles edge-rooted bipartite Moore bound (`girth12_moore_bound : 4 * L * L + 3 - 6 * L <= N` for all `L >= 1` via `pathEnd_injective`).
- **Layer B (Eisenstein rank-1 cycle reduction and separating-oracle soundness, `Sections 3-4`):**
  - Proves exact `k = 2, 3, 4, 5` short-cycle elimination under `row2[c] == m * row1[c] (mod N)` with `m^2 - m + 1 == 0 (mod N)` (`checkEisensteinCert_sound`, `checkCycle12_sound`).
  - Separating oracles (`BST` for `k = 3, 4B, 5`, `KVTree` for `k = 4A`) and column-scaling orbit reduction (`checkOrbitCover`) need zero BST-ordering invariants for soundness.
- **Layer C (33 individual kernel-verified exact girth-12 theorems, `Section 5`):**
  - `32` explicit matrices (`L = 4..34` and `L = 36`) certified via `checkEisensteinCert_sound cert_L<L>_N<N> (by decide)` (`48,848` orbit-reduced 10-cycle triples).
  - Row `L = 35` (`N = 139,503`) certified in `exact_girth12_L35_N139503` directly from `exact_girth12_L36_N139503` via `col_deletion_preserves_girth12` plus `checkCycle12_sound`.
  - **Scope boundary:** The Lean 4 kernel certifies `girth12_moore_bound` and exact girth `== 12` for all `33` explicit matrices (`L = 4..36`). Exhaustive UNSAT optimality proofs (`L = 4..8`) run in bundled standalone C++20 certifiers (`certifiers/`).

## 2. Standalone Pure-Python Exact Verification (`verify.py`)
- **Archive:** [`records_girth12_L4_to_L36.json`](records_girth12_L4_to_L36.json) stores `30` new/improved/beyond-Table-III explicit shift matrices (`L = 6..36`, excluding `L = 8`) plus `3` reference optimality witnesses (`L = 4, 5, 8`).
- **Verification method:** Zero-dependency Python 3.9+ stdlib runs flat-array bipartite Tanner-graph BFS over all `L` shift-0 variable roots. Depth-4 expansion rules out all `4-, 6-, 8-, 10-`cycles. A depth-5 pass witnesses exact girth `== 12` for all `33/33` consecutive rows `L = 4..36` in `~13.5 s`.
- **No-shortcut cross-check:** Full all-vertex BFS across all `(L + 3) * N` vertices confirms exact girth `== 12` on `L = 4, 5, 6` with `0` discrepancies.
- **Lean-to-JSON parity check:** `verify.py` parses `QCLDPCGirth12.lean` and asserts exact equality of `(L, N, row1)` and `row2[c] == (m * row1[c]) % N` across all `33/33` matrices (`0` discrepancies).
- **Practitioner exports:** [`exports/matrices_L4_to_L36.csv`](exports/matrices_L4_to_L36.csv) and [`exports/matrices_labsticc_matlab.txt`](exports/matrices_labsticc_matlab.txt) mirror all `33` verified matrices in standard tabular and MATLAB formats.
- **Prior historical verification audits (campaign logs):**
  - Cycle 14 (`P3`): `600` mutants, `6` originals, and unnormalized inputs gave `0` pairwise discrepancies across `V_A`, `V_B`, and Python. All `300/300` planted short cycles were caught.
  - Cycle 15 (`P2`, Arm 0): `6,000/6,000` random Tanner isomorphisms returned girth `12`, and `6,000/6,000` `+1` mutations returned girth `< 12`. All `6/6` `mod-(N-1)` reductions were caught (`0` discrepancies).
  - Cycle 17 (`P1`): `3,600` seeded (`seed=17`) single-entry boundary mutants (including `3,094` girth-8 and `184` girth-10 mutants) gave `0/3,600` discrepancies.
  - Cycle 18 (`P4`): A `2,400`-case stress test up to `N = 100,000` (`gcd > 1`) gave `0/2,400` discrepancies and `600/600` exact cycle lengths. A stratified `120`-case 3-way Python check gave `0/120` discrepancies.

## 3. Five Consecutive Exact Optimality Theorems (`L = 4..8`) & Partial Lower Bounds

Standalone C++20 sources and build rules are bundled in [`certifiers/`](certifiers/README.md).

| `L` | Certified Value | Scope | Bundled Certifier & Exhausted Domain | Reference Runtime | Cycle |
| :---: | :---: | :--- | :--- | :---: | :---: |
| `4` | **`73`** | Unrestricted | `cert_L4_opt73.cpp`: `30/30` moduli `43..72` EXHAUSTIVE_UNSAT; `73` SAT | `2.16 s` | C6 (`P4`) |
| `5` | **`151`** | Unrestricted | `cert_L5_opt151.cpp`: `78/78` moduli `73..150` EXHAUSTIVE_UNSAT via `S_3 x Z_N^*` canonicalization + 64-bit bitset triangle join (`9/9` raw match); `151` SAT (`20` canonical solutions) | `51.75 s` | C8 (`P3`) |
| `6` | **`247`** | All-moduli rank-1 | `cert_L6_r1_opt247.cpp`: `136/136` moduli `111..246` (`1,374` Arm U + `4,723` Arm Z = `6,097/6,097` jobs, `0` timeouts); bit-for-bit rerun matched in `1.35 s` | `8.91 s` | C15 (`P5`), C16 (`P4`) |
| `7` | **`399`** | All-moduli rank-1 | `cert_L7_r1_opt399.cpp`: `242/242` moduli `157..398` (`3,711` Arm U + `13,020` Arm Z = `16,731/16,731` jobs, `0` timeouts); all `9` witnesses in `399..460` are Eisenstein | `33.25 s` | C16 (`P4`) |
| `8` | **`619`** | All-moduli rank-1 (zero gaps) | `cert_L8_r1_primes_eis.cpp` + `cert_L8_r1_primes_all.cpp` + `cert_L8_r1_composites.cpp`: `408/408` moduli `211..618` (`42,239/42,239` canonical families, `0` timeouts): `67/67` primes + `44/44` composite Eisenstein + `137/137` odd composite non-Eisenstein unit pairs + Even-N Lemma + `341/341` Arm Z zero-divisor rank-1 composites | multi-phase | C10, C15, C16 |

**Additional historical campaign lower-bound notes (not bundled in `certifiers/`):**
- `L = 6` unrestricted: `N_min >= 161` (`50/50` moduli `111..160` EXHAUSTIVE_UNSAT, Cycle 15 `P5`).
- `L = 9` all-moduli rank-1: `N_min >= 494` (`221/221` moduli `273..493`, `21,006/21,006` jobs, `0` timeouts, `180.05 s`, Cycle 17 `P4`). Full `[273..902]` sweep projected `~60 h` and was stopped.
- `L = 20` single cyclic orbit `(1, 20, 0)`: `N_min = 12,871` logged in Cycle 16 `P3` (`26,424` subgroups + `4.83M` non-Eisenstein multipliers in `2.84 s`). Only the `N = 12,871` matrix witness is formally certified in `QCLDPCGirth12.lean` and `verify.py`.

## 4. Moore-Tight Generalized Hexagon `GH(2, 8)` at `L = 9` (`verify_gh28.py`)
- **Construction:** `verify_gh28.py` builds the twisted triality generalized hexagon `GH(2, 8)` from the 5 Chevalley commutator relations of `3D4(2)` over `F_8` and `F_2`. All `200/200` associativity triples pass, and the `4,096`-element bijection is exact.
- **Exact graph invariants (full `3,276`-vertex BFS):** `819` checks of degree `9`, `2,457` variables of degree `3`, exact girth `= 12`, exact diameter `= 6`.
- **Effective lifting degree and rank:** `N_eff = 819 / 3 = 273 = M(9)` (`rho = 1.0000`, `-69.8%` vs QC `L = 9` record `903`). `GF(2)` rank is `791 / 819` (rate `0.6781` vs nominal `0.6667`).
- **Fixed-point-free cyclic quotients:**
  - `Z_13` (`63 x 189` base, verified live in `verify_gh28.py`): block-weight histogram `{0: 11346, 1: 555, 2: 6}` (`6` weight-2 circulants, unique up to Sylow-13 conjugacy; `555 + 2*6 = 567`, `567 * 13 = 7,371 = 819 * 9`).
  - `Z_7` (`117 x 351` base, logged in the protograph reframe audit): block-weight histogram `{1: 1011, 2: 21}` (`21` weight-2 circulants).
- **Obstruction to extending past `L = 9`:** By Haemers-Roos (`t <= s^3 = 8` for generalized hexagons of order `(s, t)` with `s = 2`), `L = t + 1 <= 9`.

## 5. Empirical Walls Logged (`52` Total Across Cycles `0..25` + Protograph Reframe Branch)

The cumulative wall counter reached `52` at Cycle `25` (`35` at C15, `38` at C17, `44` at C20, `52` at C25). Earlier Cycles `1..14` did not stamp individual `#1..#34` IDs onto every tag. The table below lists the exact logged `wall_type` entries from the cycle verdict files.

| Cycle(s) | Exact Logged `wall_type` / Mechanism | Key Quantitative Evidence |
| :---: | :--- | :--- |
| C1 | `PREFIX_DENSITY_COLLAPSE` (x3), `UNIVERSAL_ALGEBRAIC_6_CYCLE_OBSTRUCTION` | Random greedy failed `L >= 5` (`1.29B` trials); cubic-orbit voltage identically hits 6-cycle `-(1+m+m^2)u = 0`. |
| C2 | `OVERDETERMINED_GF2_SYSTEM`, `UNSTRUCTURED_GLASSY_FLOOR` | `0/700` consistent GF(2) parity systems (`L = 4,5,7,8`); global tabu stalled for `L >= 6` (`177M` moves). |
| C3 | `algebraic_obstruction`, `combinatorial_overconstraint`, `orbit_replication_wall` | Quadratic shifts `0/5.16M`; sequential CRT `0/146`; `t=1` puncturing `0/11` rows. |
| C4 | `MOTHER_MOD_REDUCTION_COLLAPSE` (x3), `AFFINE_BAND_GLASSY_FLOOR` | Mod-reduction of mother matrices collapsed (`4/10` cells `z <= -1.65`). |
| C5 | `UNIVERSAL_8_CYCLE_ARITHMETIC_ROW`, `RECIPROCAL_ANSATZ_EXHAUSTION`, `UNSTRUCTURED_MRV_DFS_WALL` | Welch-Costas `0/7,056` (8-cycle on rows `{0,1}`); reciprocal `0/454,090` units; MRV DFS stalled at `L >= 5`. |
| C6 | `MULTIPLIER_ORBIT_EXHAUSTED_L5_L8`, `EXHAUSTIVE_L5_SCALING_WALL` | Untried `(t,d,z)` orbits `0` hits on `L=5,8` (Wall #11); uncanonicalized `L=5` DFS timed out at `N=100` (Wall #12). |
| C7 | `L5_EISENSTEIN_AND_RANK1_EXHAUSTIVELY_UNSAT`, `L8_EISENSTEIN_BELOW_619_ZERO_HITS`, `UNCONSTRAINED_MOD_REDUCED_SEARCH_WALL` | `14/14` Eisenstein-split `L=5` moduli UNSAT; deep `L=8` Eisenstein DFS `0` hits (`max 7/8`). |
| C8 | `SIDON_A_SAMPLING_B_EXTENSION_WALL` | Random Sidon-A -> B ban-mask failed `L=5` calibration (`270,911` sets) and `L=8` `N=613..618` (`0` hits). |
| C9 | `L8_EISENSTEIN_K6_DENSE_GRAPH_TIMEOUT`, `L8_COMPAT_GRAPH_TOO_DENSE_FOR_PEELING`, `L8_PRIME_RANK1_NON_EISENSTEIN_UNSAT`, `L8_UNCONSTRAINED_SCATTER_LOCAL_MINIMA_WALL` | `82%` dense Eisenstein compat graph blocked peeling; `L=8 N=617` `103/103` rank-1 slopes UNSAT; scatter stalled at `134..160` viols. |
| C10 | `L8_COMPOSITE_EISENSTEIN_UNIT_PAIR_UNSAT`, `CADICAL_POINTWISE_LAZY_NOGOOD_WALL` | `44/44` composite Eisenstein roots UNSAT; CaDiCaL lazy nogood stalled at girth `6..8` (`L=6,7,8`). |
| C11 | `SMALL_FACTOR_HISTOGRAM_WEAK_PRUNING`, `Z3_QFLIA_MODULAR_WALK_TIMEOUT_WALL`, `L8_CRT_REFLECTION_PACKET_ZERO_HITS`, `L8_ODD_COMP_NON_EISENSTEIN_RANK1_UNSAT` | Z3 `QF_LIA` timed out `0/3`; CRT reflections `0/3.42M` 6-col packets; `362/362` odd-composite slopes UNSAT. |
| C12 | `L8_EISENSTEIN_DEFECT1_NON_RANK1_EXHAUSTIVELY_UNSAT`, `NEAR_RANK1_DEFECT_ALGEBRAICALLY_SUPPRESSED`, `L8_MOORE_RATIO_HEADROOM_SATURATED`, `RANDOM_CRT_MASK_OVERLAP_EXPONENTIAL_WALL` | `1,020,996` 7-col Eisenstein prefixes (`~360B` matrices) -> `0` NR1 hits; `>2,000x` NR1 suppression at `N=757`; CRT join `0/8.0B` pairs. |
| C13 | `COUPLED_ROW_COL_C3_C2_BELOW_INCUMBENT_UNSAT`, `L8_CRT_COUPLED_C3_EXHAUSTIVELY_UNSAT_AND_C2_ZERO_HITS`, `SYMMETRY_ALIGNED_CRT_INCREASES_MASK_OVERLAP` | `50/50` CRT-split `C_3` moduli UNSAT (`540..618`); `C_2` `0/138k` 8-col candidates; aligned `C_3` raised overlap. |
| C14 | `TWO_ADIC_XORSAT_DOUBLE_COVER_OVERDETERMINED` (Wall #35) | `2`-adic double-cover XORSAT `0` hits on `N=728, 744` (`330.3M` GF(2) prunes). |
| C16 | `ZERO_DIVISOR_RANK1_EXHAUSTIVELY_UNSAT_L8` (Wall #36) | Final `74/74` Arm Z composites `531..618` (`9,965` jobs, `418.8M` nodes, `1,760.22 s`) UNSAT. |
| C17 | `NON_RANK1_2BLOCK_MIXED_AND_AFFINE_COSETS_UNSAT_BELOW_R1_OPT` (Walls #37-38), `L9_FULL_ALLMODULI_RANK1_SCALING_WALL_214KS` | `310,615` 2-block classes + `39` affine classes UNSAT below `L=6,7,8` R1 optima; `L=9` full sweep projected `60 h`. |
| C18 | `LNS_SUB_NREF_TAIL_COMPLETION_ZERO_YIELD_L22_28`, `LNS_BEATEN_BY_PLAIN_MULTICOSET_BASE_CAPTURE_1P31` (Wall #39), `TREND_GAP_HEURISTIC_FALSIFIED` | `0/30,000` sub-`N_ref` completions on `L=22..28`; plain `BASE` beat LNS (`capture=1.3078`); LOO resid SD `10.35%`. |
| C19 | `INDEPENDENT_SLOPE_2ORBIT_SATURATION_L27_32` (Wall #43) | `0/10,260` bitmap survivors below `N_ref` on `L=27..32`. |
| C20 | `CONJUGATE_PHASE_COSET_MIXING_ZERO_YIELD` (Wall #44) | `MIXED(w, 1-w)` hit `0/8` rows vs `SINGLE(w)` `6/8` native + `1` col-del. |
| C21 | `INTEGER_LIFT_DEFECT_DIVISOR_SIEVE_ZERO_SURVIVOR` (Wall #45) | Uniform integer templates hit `100%` zero-defect collapse on `L >= 20` (`50/50` at `L=20`, `20/20` at `L=33,36`). |
| C22 | `PRIME_1ORBIT_L37_EXHAUSTIVE_EMPTY_UP_TO_160K` (Wall #46), `CAUCHY_ZECH_LOG_PREFIX_SATURATION` (Wall #47), `ULTRAMETRIC_2ADIC_VALUATION_SUBMATRIX_BOUND` (Wall #48) | `0/117` primes `N == 1 (mod 37)` up to `160k` (`387.6 s`); Cauchy Zech-log saturated `L <= 22`; 2-adic 7-col collapse `<= 256 < 399`. |
| C23 | `AFFINE_PISOT_QUASICRYSTAL_8CYCLE_ADDITIVE_COLLAPSE` (Wall #49), `PRIME_3COSET_D13_L39_EXHAUSTIVE_EMPTY_BELOW_160K` (Wall #50) | Cubic Pisot `0/400` even at `L=6`; `0/227` primes `N == 1 (mod 39)` (`1,079,128` triangles, `53.0 s`). |
| C24 | `ANCHORED_CRT_ORDER9_QUOTIENT_PARITY_AND_COSET_EXHAUSTION` (Wall #51) | `0/264` anchored CRT tasks `<= 160k`: `q=19` had `0` triangles (index-2 parity); `q=37` tested `198,763` 4-cliques (`0` hits). |
| C25 | `RECORD_CORE_EXACT_1COL_MAXIMALITY_ZERO_SURVIVORS` (Wall #52) | Exhaustive 1-col extension: `0/94,827` residues on `L=33` (`8.99e9` pairs) and `0/111,487` on `L=34` (`1.24e10` pairs) in `0.11 s`. |
| `M2` branch | `GH28_REQUIRES_WEIGHT2_CIRCULANTS_AND_HAEMERS_ROOS_L_LE_9`, `FROBENIUS_TWIST_WORSE_THAN_ABELIAN_CONTROL_SMALL_ORDER_KERNEL_COLLAPSE`, `INDEPENDENT_SPARSE_BASE_SHIFTS_GLASSY_LOCAL_SEARCH_WALL` | `GH(2,8)` needs `6` weight-2 circulants under `Z_13`; Frobenius twist worse than abelian control on `13/15` cells (`0` hits); sparse `3q x qL` base `0` hits across `10` cells (`>30M` evals). |

## 6. Negative Controls & Soundness Checks (`verify.py`)
- **`33/33` duplicated-column corruptions:** Every record (`L = 6..36`) and optimality witness (`L = 4, 5, 8`) with column `1` overwritten by column `0` returns exact girth `== 4`.
- **`3/3` extra corruption controls:** Out-of-range negative shift (`-1`), single-entry `+1` mutation on `(3, 6) N = 247`, and modulus reduction `N = 246` all fail closed (`range error` / girth `< 12`).

## 7. Campaign Closure & Strategic Decision
- **Stopping telemetry:** The tail window hit `5` consecutive Honest Nulls (`C21..C25`, `0` surviving proposals, `$10.69` spent). Rolling median gain fell to `0.0%` against the `6.18%` floor across `52` logged empirical walls.
- **Closure decision:** `STOP_PUBLISH`. Close active search, stage the complete `L = 4..36` Lean 4, Python, and C++20 bundle, and pivot future compute to a fresh benchmark.
