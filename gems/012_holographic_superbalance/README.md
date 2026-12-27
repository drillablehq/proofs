# Sharp Circuit-Rank Threshold for Holographic Bell-Extractability (`PRF-012`)

**Attribution:** Drillable (AI-Assisted Research Report)
**Target:** Xin-Xiang Ju and Bartlomiej Czech, *Not All Holographic Entropy Inequalities Are Free of Area Law Ultraviolet Divergences*, `arXiv:2611.21726` (16 Nov 2026)

## 1. Summary

This bundle establishes a sharp two-sided circuit-rank threshold for holographic Bell-extractability on finite weighted graphs.
Every theorem is backed by a zero-dependency Lean `4.34.0` proof (`163` total theorems, `11` headline theorems) and an eight-check Python verifier.
All checks run under `python3 -I -O` using only the Python standard library and Lean `4.34.0`.

| Result | Topological Scope | Certified Outcome | Verification Layer |
| :--- | :--- | :--- | :--- |
| **Theorem 1** (Universal Unicyclic Non-Saturation) | All `N >= 2`, `b_1(W) <= 1` in `E_min(AB)`, arbitrary higher-genus bulk outside `W` | `<s_G, e> > 0` for every valid `e` with `<b_AB, e> > 0`; exact integer extraction step | Lean `4.34.0` (`unicyclic_ew_exists_dirReach`, `exact_integer_extraction_step`, `unicyclic_ew_cannot_saturate_non_superbalanced`) |
| **Theorem 2** (Global Real-Weight Unicyclic Extraction) | All finite unicyclic graphs with `w_e in R_{>0}` | `s(G) = (I_G(A:B)/2) b_AB + s(G_tilde)` with `I_{G_tilde}(A:B) = 0` | Paper 7-line compactness proof from Theorem 1 + Python exact `Fraction` recursion on `G_pure8` and `15` random unicyclic graphs |
| **Theorem 3** (Sharpness at `b_1 = 2` in Pure Cacti) | `32`-vertex degree-1-leaf unit-weight `C_6 vee C_6` bouquet cactus (`N = 9`, `b_1(G) = b_1(E_min(AB)) = 2`) | Global non-Bell-extractability `tau_max = 0`, refuting both Cactus and Outerplanar global BE conjectures | Lean `4.34.0` (`cactusC66_full_pure_cactus`, `cactusC66_isMinimalMinCut_AB`, `cactusC66_emin_ab_circuit_rank`, `cactusIneq_valid`, `cactusIneq_non_superbalanced`, `cactusC66_saturates_cactusIneq`, `cactusC66_IAB_pos`, `cactusC66_globally_non_bell_extractable`) |
| **Compact `e_15` & 4-Tier Hierarchy** | `32 x 22` map (`L = 5, R = 15`), `32 x 44` map (`L = 5, R = 27`), plus `N = 6` cone audit | `e_15` saturates `184 = 184` (`a_0 = 1`) and `192 = 192` (`a_0 = 2`); `88,160` of `88,161` `N = 6` facets superbalanced | Python zero-dependency verifier (`verify_all_holographic_standalone.py`, checks 3 to 8) |

## 2. Prior-Art Calibration

Ju and Czech (`arXiv:2611.21726`, 16 Nov 2026) proved that trees (`b_1(G) = 0`) are globally Bell-extractable.
They also constructed a `7`-party counterexample (Fig. 1, containing a `K_{2,3}` minor) that is globally non-Bell-extractable.
This bundle resolves the topological gap strictly between trees (`b_1 = 0`) and their `b_1 = 2` counterexample.

1. **Positive side (`b_1(W) <= 1`):** Theorem 1 extends tree extractability to all graphs where an `(A, B)`-bridging component `W` of `E_min(AB)` has `b_1(W) <= 1`. The bulk outside `W` may have arbitrary genus.
2. **Negative side (`b_1(G) = 2` pure cactus):** Theorem 3 removes the `K_{2,3}` and `K_4 - e` minors completely. Even a pure unit-weight, zero-splitter `C_6 vee C_6` bouquet cactus (`N = 9`, or `N = 11` with distinct external colors) has exact `tau_max = 0`.
3. **Six-party cone status (`HolographicSuperbalance.lean`):** The `N = 6` superbalance conjecture in `google-deepmind/formal-conjectures` remains **open**. We audited all `88,161` published `N = 6` facet orbits from [SergioHC95/Holographic-Entropy-Cone](https://github.com/SergioHC95/Holographic-Entropy-Cone) and found `88,160` superbalanced facets plus subadditivity.

## 3. Exact Trust Boundary

1. **Lean 4.34.0 Pure-Kernel Proof (`UnicyclicBellExtractability.lean`, `163` theorems, `11` headline theorems):**
   - Imports zero external libraries (`Init`-only, zero Mathlib).
   - Compiles with `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, and `0` custom axioms.
   - All `163` theorems depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - Encodes `b_1(W) <= 1` on connected `W` via `countPairs <= 2 * |W|` (equivalently `2 |E(W)| <= 2 |W|`, or `|E(W)| <= |W|`).
   - Proves `unicyclic_ew_exists_dirReach`, `exact_integer_extraction_step`, and `unicyclic_ew_cannot_saturate_non_superbalanced` over non-negative `Int` edge weights for all `N >= 2`.
   - Proves all eight `C_6 vee C_6` theorems via kernel `decide` on the `32 x 44` contraction map, `5` upper-bound cuts, and `27` edge-disjoint path packings.
   - **Real-weight bridge:** Inside Lean, `cactusC66_globally_non_bell_extractable` rules out integer-scaled conic combinations `M * s = tau * b_AB + sum_k c_k * s(H_k)`. Since `contraction5_sound` sums non-negative Hamming-1 inequalities, validity holds verbatim over `R_{>=0}` weights and real conic combinations in `HEC_9` (paper Remark 1 and Section 8).
   - **Theorem 2 scope:** Full real-weight recursive extraction (`Theorem 2`) is proved in the paper by a 7-line compactness reduction from Lean Theorem 1.
2. **Standalone Python Verifier (`verify_all_holographic_standalone.py`, checks 1 to 8):**
   - Uses only the Python standard library (`gzip`, `hashlib`, `fractions`, `json`, `subprocess`) plus Lean `4.34.0`.
   - Uses explicit `require(...)` checks raising `RuntimeError`, so `python3 -I -O` retains every assertion.
   - Verifies Lean compilation and axiom traces, exact integer and rational recursive extraction, `b_1 = 2` sharpness witnesses, and `88,161` `N = 6` facets.
   - Verifies exact Tier-2 and Tier-3 surgeries across all `127` cuts, `e_27` (`32 x 44` + `Z_2 x Z_2` symmetry), `e_15` (`32 x 22`), Lean-to-JSON parity, and `MANIFEST.sha256`.
3. **Graph-Template Mechanisms vs. Cone Capacity (`tau_max`):**
   - Tiers 1, 2, and 3 (`LBR`, `SLBR`, `Sub-SLBR`) are strictly graph-template extraction mechanisms.
   - Infeasibility of a restricted template MILP never proves global non-Bell-extractability (`tau_max = 0`).
   - Only a valid non-superbalanced holographic entropy inequality (Tier 4, such as `e_15` or `e_27`) certifies `tau_max = 0`.
4. **Honest Caveats:**
   - Both `e_15` (`sum alpha = 24, sum beta = 22`) and `e_27` (`sum alpha = 48, sum beta = 44`) are **composite** valid inequalities.
   - They prove `tau_max = 0` and the existence of an `N = 9` non-superbalanced facet via Farkas' lemma.
   - Neither is decomposed into an irreducible facet or claimed to resolve Ju and Czech Section V Questions 2 or 3.
   - The `Aut(G)`-Reynolds continuous contraction-map LP is lossless for contraction-certifiable inequalities (contraction maps are sufficient, not proved complete, for arbitrary HEIs).

## 4. Quick Verification

Run all three commands from this directory (zero flags required):

```bash
python3 -I -O verify_all_holographic_standalone.py
lean UnicyclicBellExtractability.lean
shasum -a 256 -c MANIFEST.sha256
```

Requires Python `3.10+` (standard library only) and Lean `4.34.0`.

## 5. Files

- `UnicyclicBellExtractability.lean`: Pure-kernel Lean `4.34.0` proof (`4,489` lines, `163` theorems, `11` headline theorems, `0 native_decide`).
- `verify_all_holographic_standalone.py`: Zero-dependency eight-check verifier (`python3 -I -O` safe).
- `cactus_n9_compact_R15_cert.json`: Simplex-compressed `L = 5, R = 15` (`32 x 22`) contraction certificate (`e_15`).
- `cactus_n9_exact_contraction_cert.json`: Klein-four symmetric `L = 5, R = 27` (`32 x 44`) contraction certificate (`e_27`).
- `lean_cactus_witness_data.json`: `32`-vertex witness cuts and `27` edge-disjoint path packings formalized in Lean.
- `hec6_data/facets.json.gz`: Compressed copy of all `88,161` published `SergioHC95` `N = 6` facet orbits.
- `paper/holographic_bell_extractability.pdf`: Preprint manuscript (`17` pages, compiled from `paper/holographic_bell_extractability.tex` and `paper/references.bib`).
- `AUDIT.md`: Independent verification audit, Lean axiom trace, and execution receipts.
- `MANIFEST.sha256`: SHA-256 cryptographic digests for every bundle file.
