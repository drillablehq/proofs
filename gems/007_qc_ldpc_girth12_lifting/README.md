# Gem 007: 33 Lean 4 Kernel-Verified Regular `(3, L)` Girth-12 QC-LDPC Lifting Records (`L = 4..36`)

- **ID:** `PRF-007` | **Domain:** Coding Theory (Regular `(3, L)` girth-12 QC-LDPC block codes)
- **Lean 4 Kernel Proof:** [`QCLDPCGirth12.lean`](QCLDPCGirth12.lean) (`Init`-only Lean `4.34.0`, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only)
- **Standalone Verifiers:** [`verify.py`](verify.py) (zero-dependency exact Tanner BFS + Lean cross-check) and [`verify_gh28.py`](verify_gh28.py) (`3D4(2)` `GH(2, 8)` verifier)
- **Bundled Certifiers & Exports:** [`certifiers/`](certifiers/README.md) (`7` C++20 source files for `5` optimality results, `L = 4..8`) and [`exports/`](exports/) (`CSV` + `MATLAB` matrices)
- **Machine-Readable Archive:** [`records_girth12_L4_to_L36.json`](records_girth12_L4_to_L36.json) (`30` new/improved/beyond-Table-III shift matrices + `3` optimality witnesses)
- **Audit Summary:** [`AUDIT.md`](AUDIT.md) | **Manifest & Receipt:** [`MANIFEST.sha256`](MANIFEST.sha256), [`VERIFICATION_RECEIPT.json`](VERIFICATION_RECEIPT.json)

---

## Layer 0: Plain English

### 1. The Problem
A regular `(3, L)` quasi-cyclic LDPC code lifts a `3 x L` base matrix by `N x N` cyclic shifts. Shorter lifting degree `N` reduces frame length and hardware memory.

Girth `12` eliminates all `4-`, `6-`, `8-`, and `10-`cycles from the Tanner graph. The edge-rooted bipartite Moore lower bound is `M(L) = 4L^2 - 6L + 3`.

In `Table III` of Tasdighi and Boutillon (IEEE TIT 2022, `arXiv:2003.08707`), explicit matrices stop at `L = 15`. Rows `L = 16..20` stay open dashes.

### 2. What We Proved
This bundle covers **`33` consecutive rows (`L = 4..36`)** with zero gaps. Every explicit matrix has Lean 4 kernel-verified exact Tanner-graph girth `12`.

- **First-principles Lean 4 theory ([`QCLDPCGirth12.lean`](QCLDPCGirth12.lean)):** Proves `girth12_moore_bound` (`4L^2 + 3 - 6L <= N`), `col_deletion_preserves_girth12`, and `checkEisensteinCert_sound` from `TannerVertex` and `tannerAdj`.
- **33 individual Lean 4 exact girth-12 theorems:** Kernel theorems `exact_girth12_L4_N73` through `exact_girth12_L36_N139503` certify every shift matrix (`L = 4..36`) with zero `native_decide`.
- **`9` Table III rows strictly improved (`L = 6, 7, 9..15`):** Reductions reach `-20.6%` at `L = 12` (`2,289` vs `2,883`) and `-16.5%` at `L = 15` (`5,281` vs `6,321`).
- **`5` open Table III rows filled (`L = 16..20`):** Row `L = 17` (`7,869`) beats the Tanner prime `11,833` by `-33.5%`. Row `L = 19` (`12,099`) beats the Tanner prime `21,661` by `-44.1%`.
- **`16` explicit rows beyond Table III (`L = 21..36`):** Composite multi-coset lifting extends explicit coverage through `L = 36` (`N = 139,503`).
- **`5` consecutive exact optimality theorems (`L = 4..8`):** Seven bundled C++20 certifiers prove unrestricted optima for `L = 4, 5` and all-moduli rank-1 optima for `L = 6, 7, 8` (`408/408` moduli).
- **Moore-tight non-QC generalized hexagon `GH(2, 8)` at `L = 9`:** Exact `3D4(2)` construction gives `N_eff = 273 = M(9)` (`-69.8%` vs `903`). Under `Z_13`, its `63 x 189` quotient needs `6` weight-2 circulants.
- **`52` empirical walls logged across Cycles `0..25`:** Five consecutive honest nulls (`C21..C25`, `0.0%` rolling median gain) triggered campaign closure (`STOP_PUBLISH`).

### Complete Verified Table (`L = 4..36`)

`M(L) = 4L^2 - 6L + 3` and `rho = N / M(L)`. Table III values follow Tasdighi and Boutillon (IEEE TIT 2022, `arXiv:2003.08707`).

| `L` | `N` | Factors | `M(L)` | `rho` | Table III (2022) | Delta vs Table III | Tanner Prime | Lean 4 Kernel Theorem & Status |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `4` | **`73`** | prime | `43` | `1.70` | `73` | `0` | - | `exact_girth12_L4_N73` (**Unrestricted OPT**, `30/30` UNSAT) |
| `5` | **`151`** | prime | `73` | `2.07` | `151` | `0` | - | `exact_girth12_L5_N151` (**Unrestricted OPT**, `78/78` UNSAT) |
| `6` | **`247`** | `13*19` | `111` | `2.23` | `271` | `-24 (-8.9%)` | - | `exact_girth12_L6_N247` (**R1 OPT**, `136/136` UNSAT; unres. `>= 161`) |
| `7` | **`399`** | `3*7*19` | `157` | `2.54` | `427` | `-28 (-6.6%)` | - | `exact_girth12_L7_N399` (**R1 OPT**, `242/242` UNSAT) |
| `8` | **`619`** | prime | `211` | `2.93` | `619` | `0` | - | `exact_girth12_L8_N619` (**R1 OPT**, `408/408` zero-gap UNSAT) |
| `9` | **`903`** | `3*7*43` | `273` | `3.31` | `921` | `-18 (-2.0%)` | - | `exact_girth12_L9_N903` (Improved; R1 `>= 494`; non-QC `GH(2,8)` `N_eff=273`) |
| `10` | **`1,263`** | `3*421` | `343` | `3.68` | `1,303` | `-40 (-3.1%)` | - | `exact_girth12_L10_N1263` (Improved, `t=2, d=5`) |
| `11` | **`1,729`** | `7*13*19` | `421` | `4.11` | `2,011` | `-282 (-14.0%)` | - | `exact_girth12_L11_N1729` (Improved, `t=3, d=3, z=2`) |
| `12` | **`2,289`** | `3*7*109` | `507` | `4.51` | `2,883` | `-594 (-20.6%)` | - | `exact_girth12_L12_N2289` (Improved, `t=3, d=4, z=0`) |
| `13` | **`3,367`** | `7*13*37` | `601` | `5.60` | `3,769` | `-402 (-10.7%)` | - | `exact_girth12_L13_N3367` (Improved, `t=3, d=4, z=1`) |
| `14` | **`4,327`** | prime | `703` | `6.16` | `4,953` | `-626 (-12.6%)` | - | `exact_girth12_L14_N4327` (Improved, `t=2, d=7, z=0`) |
| `15` | **`5,281`** | prime | `813` | `6.50` | `6,321` | `-1,040 (-16.5%)` | - | `exact_girth12_L15_N5281` (Improved, `t=3, d=5, z=0`) |
| `16` | **`6,541`** | `31*211` | `931` | `7.03` | open (`-`) | - | - | `exact_girth12_L16_N6541` (Filled open Table III row) |
| `17` | **`7,869`** | `3*43*61` | `1,057` | `7.44` | open (`-`) | - | `11,833` | `exact_girth12_L17_N7869` (`-33.5%` vs Tanner prime) |
| `18` | **`10,137`** | `3*31*109` | `1,191` | `8.51` | open (`-`) | - | - | `exact_girth12_L18_N10137` (Filled open Table III row) |
| `19` | **`12,099`** | `3*37*109` | `1,333` | `9.08` | open (`-`) | - | `21,661` | `exact_girth12_L19_N12099` (Native; `-44.1%` vs Tanner prime) |
| `20` | **`12,871`** | `61*211` | `1,483` | `8.68` | open (`-`) | - | - | `exact_girth12_L20_N12871` (Filled open Table III row, `t=1, d=20`) |
| `21` | **`18,421`** | `13^2*109` | `1,641` | `11.23` | beyond | - | - | `exact_girth12_L21_N18421` (Beyond Table III, `t=5, d=4, z=1`) |
| `22` | **`22,819`** | `19*1201` | `1,807` | `12.63` | beyond | - | - | `exact_girth12_L22_N22819` (Beyond Table III, `t=4, d=5, z=2`) |
| `23` | **`26,509`** | `7^2*541` | `1,981` | `13.38` | beyond | - | - | `exact_girth12_L23_N26509` (Beyond Table III, native `t=4, d=5, z=3`) |
| `24` | **`26,677`** | `7*37*103` | `2,163` | `12.33` | beyond | - | - | `exact_girth12_L24_N26677` (Beyond Table III, `t=4, d=6, z=0`) |
| `25` | **`33,411`** | `3*7*37*43` | `2,353` | `14.20` | beyond | - | - | `exact_girth12_L25_N33411` (Beyond Table III, `t=4, d=6, z=1`) |
| `26` | **`38,299`** | prime | `2,551` | `15.01` | beyond | - | - | `exact_girth12_L26_N38299` (Beyond Table III, `t=2, d=13, z=0`) |
| `27` | **`42,069`** | `3*37*379` | `2,757` | `15.26` | beyond | - | - | `exact_girth12_L27_N42069` (Beyond Table III, `t=3, d=9, z=0`) |
| `28` | **`50,407`** | `7*19*379` | `2,971` | `16.97` | beyond | - | - | `exact_girth12_L28_N50407` (Beyond Table III, `t=3, d=9, z=1`) |
| `29` | **`58,801`** | `127*463` | `3,193` | `18.42` | beyond | - | - | `exact_girth12_L29_N58801` (Beyond Table III, `t=2, d=14, z=1`) |
| `30` | **`60,451`** | `61*991` | `3,423` | `17.66` | beyond | - | - | `exact_girth12_L30_N60451` (Beyond Table III, `t=2, d=15, z=0`) |
| `31` | **`69,967`** | `31*37*61` | `3,661` | `19.11` | beyond | - | - | `exact_girth12_L31_N69967` (Beyond Table III, `t=2, d=15, z=1`) |
| `32` | **`77,287`** | `7*61*181` | `3,907` | `19.78` | beyond | - | - | `exact_girth12_L32_N77287` (Beyond Table III, `t=3, d=10, z=2`) |
| `33` | **`94,827`** | `3*73*433` | `4,161` | `22.79` | beyond | - | - | `exact_girth12_L33_N94827` (Beyond Table III, `t=2, d=16, z=1`) |
| `34` | **`111,487`** | prime | `4,423` | `25.21` | beyond | - | - | `exact_girth12_L34_N111487` (Beyond Table III, `t=2, d=17, z=0`) |
| `35` | **`139,503`** | `3*7^2*13*73` | `4,693` | `29.73` | beyond | - | - | `exact_girth12_L35_N139503` (`GirthAtLeast12` via `col_deletion_preserves_girth12` + 12-cycle via `checkCycle12_sound`) |
| `36` | **`139,503`** | `3*7^2*13*73` | `4,971` | `28.06` | beyond | - | - | `exact_girth12_L36_N139503` (Beyond Table III, `t=3, d=12, z=0`) |

### 3. Real-World Use
- **LDPC hardware designers** get shorter regular `(3, L)` girth-12 block lengths in ready-to-import [`CSV`](exports/matrices_L4_to_L36.csv) and [`MATLAB`](exports/matrices_labsticc_matlab.txt) formats.
- **Coding-theory table maintainers** can audit all `33` matrices independently in Lean 4 or pure Python in seconds.
- **Algebraic combinatorics researchers** get exact rank-1 lower bounds (`L = 4..9`), C++20 certifiers, and `52` documented empirical dead ends.

---

## Layer 1: Prior Art Split & Exact Scope Caveats

### Credited Prior Art vs. New Results
- **Credited Prior Art:**
  - **Bocharova, Hug, Johannesson, Kudryashov, and Satyukov (IEEE TIT 2012):** Foundational table of girth-12 `(3, L)` QC-LDPC lifting degrees.
  - **Tasdighi and Boutillon (IEEE TIT 2022, `arXiv:2003.08707`):** Live `Table III` benchmark and Lab-STICC database (`L = 4..15` explicit; `L = 16..20` open).
  - **Karimi and Banihashemi (2013), Tasdighi, Banihashemi, and Sadeghi (2016), Amirzade and Sadeghi (2018):** Reference girth-12 lifting methods screened across prior-art audits.
  - **Zhou et al. (IEEE Access 2021):** Tanner `(3, L)` algebraic prime baselines (`L = 17: 11,833`; `L = 19: 21,661`).
  - **Haemers and Roos (1981) / generalized hexagons:** Inequality `t <= s^3 = 8` caps `L <= 9` for `GH(2, t)`.
- **New Results:** `9` beaten `Table III` rows (`L = 6, 7, 9..15`), `5` filled open rows (`L = 16..20`), and `16` explicit rows beyond `Table III` (`L = 21..36`). Plus `96` Lean 4 theorems, `7` C++20 sources for `5` optimality results (`L = 4..8`), and explicit `GH(2, 8)` `Z_13` quotient extraction.

### Exact Scope & Limitations
1. **Lean 4 vs. C++20 boundary:** `QCLDPCGirth12.lean` proves `girth12_moore_bound` and exact girth `12` for all `33` matrices (`L = 4..36`). Exhaustive UNSAT optimality runs for `L = 4..8` live in `7` separate C++20 sources (`certifiers/`, built via `make`, not invoked by `verify.py`).
2. **Unrestricted vs. rank-1 optimality:** Rows `L = 4` (`73`) and `L = 5` (`151`) are unrestricted optima. Rows `L = 6` (`247`), `L = 7` (`399`), and `L = 8` (`619`) are all-moduli rank-1 optima.
3. **Partial bounds:** Unrestricted `L = 6` is bounded by `>= 161`. All-moduli rank-1 `L = 9` is bounded by `>= 494`.
4. **Non-QC status of `GH(2, 8)`:** The exhibited `Z_13` quotient of `GH(2, 8)` achieves `N_eff = 273 = M(9)` with `6` weight-2 circulants. It does not beat `903` inside weight-1 QC lifting.
5. **Column-deletion disclosure:** Only `L = 35` (`139,503`) uses column deletion from `L = 36` (`col_deletion_preserves_girth12` for `GirthAtLeast12`, plus `checkCycle12_sound` for exact girth `12`). Rows `L = 19` (`12,099`) and `L = 23` (`26,509`) are native constructions.

---

## Layer 2: Independent Audit Summary

See [`AUDIT.md`](AUDIT.md) for the Lean 4 proof architecture, C++20 optimality receipts, `GH(2, 8)` extraction, the `52`-wall catalog, controls, and closure telemetry.

---

## Layer 3: How to Verify Every Claim

Run the single-gem zero-trust check (Lean 4 kernel + `#print axioms` + exact Python + `GH(2, 8)` + manifest):
```bash
python3 verify_all.py --gem PRF-007
```

Or run the standalone verifier directly (`33` matrices, Lean parity, negative controls, `GH(2, 8)`, and `MANIFEST.sha256`):
```bash
python3 gems/007_qc_ldpc_girth12_lifting/verify.py
```

Build the standalone C++20 optimality certifiers for `L = 4..8`:
```bash
make -C gems/007_qc_ldpc_girth12_lifting/certifiers all
```
