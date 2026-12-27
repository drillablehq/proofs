# Independent Verification and Audit Summary (`PRF-012`)

**Attribution:** Drillable (AI-Assisted Research Report)
**Verdict:** Zero fatal mathematical flaws found; pure-kernel Lean `4.34.0` formalization covers both Theorem 1 and Theorem 3 (`163` theorems total).

## 1. Independent Audit Checks Integrated

- **P1 (Pure-leaf 32-vertex cactus graph audit):** Eliminated any ambiguity between multi-colored bulk vertices and pure degree-1 boundary leaves. `cactusC66_full_pure_cactus` proves inside Lean that `|V| = 32`, `2 |E| = 66`, all `21` boundary vertices have degree `1`, and `b_1(G) = 2`. `cactusC66_isMinimalMinCut_AB` and `cactusC66_emin_ab_circuit_rank` prove `E_min(AB)` has `22` vertices, `23` edges, and `b_1(E_min(AB)) = 2`.
- **P2 (No hidden assumptions on contraction validity or saturation):** `cactusIneq_valid` proves `e_27` over arbitrary finite non-negative integer-weighted graphs. It uses kernel-checked `decide` on all `10 x 44` boundary conditions and `32 x 5` Hamming-1 edges. `cactusC66_saturates_cactusIneq` proves exact saturation (`368 == 368`) via `5` explicit LHS witness cuts and `27` explicit RHS edge-disjoint path packings.
- **P3 (Exact `b_1 = 2` hierarchy and real-weight consistency):** Replayed all Tier-2 chord-shortcut and Tier-3 Steiner-subdivision surgeries across all `127` cuts with zero residual mutual information (`I(G') = 0`). Verified `G_pure8`, `15` random unicyclic graphs, and `15` graphs with `K_4` handles outside `W` (`b_1(G) >= 6`, `b_1(W) = 1`).
- **P4 (Fail-closed `-O`-safe Python verifier and SHA-256 manifest):** Every verification check uses explicit `require(...)` raising `RuntimeError` instead of `assert`, so `python3 -I -O` retains every check. Check 8 validates every file digest in `MANIFEST.sha256`.

## 2. Pure-Kernel Lean 4 Axiom Trace (`UnicyclicBellExtractability.lean`)

- **Compiler:** Lean `4.34.0`, `Init`-only (zero Mathlib, zero external packages).
- **Build:** `~18 s`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms.
- **Scale:** `4,489` lines, `163` total theorems (`11` headline theorems across `HolographicUnicyclic` and `CactusGlobalNBE`).
- **Transitive `#print axioms` check (all `163` theorems):** strictly subset of `{propext, Classical.choice, Quot.sound}`:
  - `cactusC66_full_pure_cactus`, `cactusC66_emin_ab_circuit_rank`, `cactusIneq_non_superbalanced`: `[propext, Quot.sound]`.
  - `unicyclic_ew_exists_dirReach`, `exact_integer_extraction_step`, `unicyclic_ew_cannot_saturate_non_superbalanced`: `[propext, Classical.choice, Quot.sound]`.
  - `cactusC66_isMinimalMinCut_AB`, `cactusIneq_valid`, `cactusC66_saturates_cactusIneq`, `cactusC66_IAB_pos`, `cactusC66_globally_non_bell_extractable`: `[propext, Classical.choice, Quot.sound]`.

## 3. Scope Clarifications and Honest Disclosures

1. **Circuit-rank encoding in Lean:** Theorem 1 encodes `b_1(W) <= 1` on a connected component `W` as `countPairs <= 2 * |W|` (ordered adjacent pairs in `W`). Because each undirected edge contributes two ordered pairs, this equals `|E(W)| <= |W|`, which is `b_1(W) <= 1` for connected `W`.
2. **Integer-to-real bridge:** `UnicyclicBellExtractability.lean` defines `WeightedGraph` over `Int` non-negative weights. Because `contraction5_sound` sums non-negative Hamming-1 bounds, `e_27` and `e_15` hold verbatim for all `R_{>=0}`-weighted graphs and real conic combinations in `HEC_9`.
3. **Composite inequalities vs. irreducible facets:** Both `e_15` (`32 x 22`, `<b_AB, e_15> = +2`, `27/45` nonzero Bell pairings) and `e_27` (`32 x 44`, `<b_AB, e_27> = +4`, `30/45` nonzero Bell pairings) are composite valid HEIs. They prove `tau_max = 0` and existence of an `N = 9` non-superbalanced facet via Farkas' lemma without decomposing into irreducible facets.
4. **Open problems:** Six-party superbalance (`HolographicSuperbalance.lean`) remains open (`88,160` superbalanced + `1` subadditivity across all `88,161` published `SergioHC95` orbits). Whether a weighted pure cactus has `tau_max = 0` at `N = 7` or `N = 8` also remains open.

## 4. Verified Execution Receipts (27 Dec 2026)

- `lean UnicyclicBellExtractability.lean` (Lean `4.34.0`): exit `0`, `~18 s`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`.
- `python3 -I -O verify_all_holographic_standalone.py`: exit `0`, `8/8` checks passed, `0` errors.
- `shasum -a 256 -c MANIFEST.sha256`: exit `0`, all digests verified.

## 5. Artifact Inventory (SHA-256)

See `MANIFEST.sha256` for the exact cryptographic digest of every file in this bundle.
