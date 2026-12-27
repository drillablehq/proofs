# Gem 006: 35 Lean 4 Kernel-Certified Non-Binary Hamming Block Code Upper Bounds (`q = 3, 4, 5`)

- **ID:** `PRF-006` | **Domain:** Coding Theory (`q`-ary error-correcting codes, `q = 3, 4, 5`)
- **Lean 4 Proof:** [`QarySubspaceBounds.lean`](QarySubspaceBounds.lean) (`Lean 4.34.0`, `Init`-only, `0` Mathlib, `166` theorems, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only)
- **Independent Exact Verifier:** [`verify.py`](verify.py) (stdlib-only `fractions.Fraction`, `35/35` exact rational Farkas certificates, `60/60` random nonlinear codes, `2/2` corrupted certificates rejected)
- **Audit Summary:** [`AUDIT.md`](AUDIT.md)

---

## Layer 0: Plain English

### 1. The Problem
An error-correcting code packs codewords of length `n` over an alphabet of size `q` with pairwise Hamming distance at least `d`. The maximum size of any such linear or nonlinear code is `A_q(n, d)`.

Classical Delsarte linear programming bounds `A_q(n, d)` using continuous non-negativity of the MacWilliams transform. For decades, many entries in Andries Brouwer's tables for `q = 3`, `4`, and `5` stayed open with wide gaps.

Integer coset-collision bounds tighten Delsarte LP because codewords must partition into integer bucket counts. Tseng and Yu (`arXiv:2612.18146`, Dec 2026) applied integer projections to binary codes (`q = 2`). Concurrent December 2026 Zenodo deposits by Hashimoto (`10.5281/zenodo.24912279`) and Vander Galien (`10.5281/zenodo.25161089`) also tightened non-binary Brouwer entries.

### 2. What We Proved
We extend monomial-averaged linear-subspace coset-collision inequalities and exact rational Farkas duality to `F_3`, `F_4`, and `F_5`. This yields **35 non-trivial upper-bound improvements** across Brouwer's ternary, quaternary, and quinary tables.

Every one of the 35 bounds now has its own machine-checked Lean 4.34.0 theorem in [QarySubspaceBounds.lean](QarySubspaceBounds.lean) (`166` theorems total, `0 sorry`, `0 native_decide`).

Our formalization has two explicit, transparent layers inside the same `Init`-only Lean 4 file:

- **Layer A: First-Principles Concrete Code Proof (`C : List (Fin 6 → F4)`):**
  - `QarySubspaceBounds.coset_collision_bound` and `QarySubspaceBounds.hash_collision_ge_cosetLB` prove universal integer convexity for arbitrary bucket hashes.
  - `QarySubspaceBounds.Vec.delsarte_krawtchouk_nonneg` proves Delsarte Krawtchouk positivity over `F_4^n` for every length `n` and degree `k`.
  - `QarySubspaceBounds.Vec.sum_scaling_chi` evaluates monomial trace-character averages over `(F_4^×)^n` in closed form.
  - `QarySubspaceBounds.delsarte_lp_a4_6_3_le_179` proves Delsarte's classical `A_4(6, 3) <= 179` ceiling.
  - `QarySubspaceBounds.a4_6_3_le_173` proves `A_4(6, 3) <= 173` via `3*K_2 + 2*K_3 + 5*K_6` and coordinate-triple collisions.
  - `QarySubspaceBounds.a4_6_3_le_172` proves **`A_4(6, 3) <= 172`** via `COORD_s=3`, `R3+R3`, `R6`, and `P3`, beating Litjens-Polak-Schrijver (`176`) by `4`. Combining those four inequalities with weights `(72, 2, 5, 3)` gives uniform coefficient `375` for `i = 3..6` and contradiction margin `2,670` at `M = 173`.
- **Layer B: Exact-Integer Farkas Kernel Checker for All 35 Bounds:**
  - `QarySubspaceBounds.farkas_cert_sound` proves soundness of our `Init`-only exact-integer certificate checker `checkCert` over `QaryCodeDist q n d M`.
  - All 35 per-row theorems (`refute_a3_9_3_M922` through `refute_a5_11_5_M43583`) are discharged directly by kernel `decide` (zero `native_decide`).
  - Exactly **32 theorems require zero external shortened-code assumptions**. The other **3 theorems** (`A_3(10, 4)`, `A_4(9, 3)`, `A_4(12, 8)`) state their exact `CapHolds` hypothesis in the Lean type signature.

### Complete Table of All 35 Lean 4 Kernel-Certified Upper Bounds

| Alphabet | Parameter | Published UB | New UB | Gain | External Cap? | Lean 4 Kernel Theorem |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `q = 3` | `A_3(9, 3)` | `937` | **`921`** | `-16` | No | `QarySubspaceBounds.refute_a3_9_3_M922` |
| `q = 3` | `A_3(10, 3)` | `2,808` | **`2,755`** | `-53` | No | `QarySubspaceBounds.refute_a3_10_3_M2756` |
| `q = 3` | `A_3(10, 4)` | `891` | **`887`** | `-4` | Yes (`A_3(7,4)<=33`) | `QarySubspaceBounds.refute_a3_10_4_M888` |
| `q = 3` | `A_3(11, 3)` | `7,029` | **`6,990`** | `-39` | No | `QarySubspaceBounds.refute_a3_11_3_M6991` |
| `q = 3` | `A_3(12, 5)` | `1,557` | **`1,547`** | `-10` | No | `QarySubspaceBounds.refute_a3_12_5_M1548` |
| `q = 3` | `A_3(14, 3)` | `153,527` | **`153,430`** | `-97` | No | `QarySubspaceBounds.refute_a3_14_3_M153431` |
| `q = 3` | `A_3(14, 8)` | `237` | **`234`** | `-3` | No | `QarySubspaceBounds.refute_a3_14_8_M235` |
| `q = 3` | `A_3(15, 3)` | `434,815` | **`434,719`** | `-96` | No | `QarySubspaceBounds.refute_a3_15_3_M434720` |
| `q = 3` | `A_3(15, 9)` | `165` | **`164`** | `-1` | No | `QarySubspaceBounds.refute_a3_15_9_M165` |
| `q = 3` | `A_3(16, 5)` | `77,217` | **`77,196`** | `-21` | No | `QarySubspaceBounds.refute_a3_16_5_M77197` |
| `q = 3` | `A_3(16, 9)` | `451` | **`448`** | `-3` | No | `QarySubspaceBounds.refute_a3_16_9_M449` |
| `q = 4` | `A_4(6, 3)` | `176` | **`172`** | `-4` | No | `QarySubspaceBounds.a4_6_3_le_172` & `QarySubspaceBounds.refute_a4_6_3_M173` |
| `q = 4` | `A_4(7, 3)` | `596` | **`585`** | `-11` | No | `QarySubspaceBounds.refute_a4_7_3_M586` |
| `q = 4` | `A_4(8, 3)` | `2,340` | **`2,251`** | `-89` | No | `QarySubspaceBounds.refute_a4_8_3_M2252` |
| `q = 4` | `A_4(8, 4)` | `596` | **`584`** | `-12` | No | `QarySubspaceBounds.refute_a4_8_4_M585` |
| `q = 4` | `A_4(9, 3)` | `9,344` | **`9,014`** | `-330` | Yes (`A_4(8,3)<=2340`) | `QarySubspaceBounds.refute_a4_9_3_M9015` |
| `q = 4` | `A_4(9, 4)` | `2,314` | **`2,250`** | `-64` | No | `QarySubspaceBounds.refute_a4_9_4_M2251` |
| `q = 4` | `A_4(10, 3)` | `30,427` | **`30,257`** | `-170` | No | `QarySubspaceBounds.refute_a4_10_3_M30258` |
| `q = 4` | `A_4(11, 3)` | `109,226` | **`108,516`** | `-710` | No | `QarySubspaceBounds.refute_a4_11_3_M108517` |
| `q = 4` | `A_4(11, 4)` | `30,427` | **`30,257`** | `-170` | No | `QarySubspaceBounds.refute_a4_11_4_M30258` |
| `q = 4` | `A_4(11, 5)` | `6,241` | **`6,214`** | `-27` | No | `QarySubspaceBounds.refute_a4_11_5_M6215` |
| `q = 4` | `A_4(12, 3)` | `419,430` | **`416,591`** | `-2,839` | No | `QarySubspaceBounds.refute_a4_12_3_M416592` |
| `q = 4` | `A_4(12, 4)` | `109,226` | **`108,516`** | `-710` | No | `QarySubspaceBounds.refute_a4_12_4_M108517` |
| `q = 4` | `A_4(12, 5)` | `20,852` | **`20,773`** | `-79` | No | `QarySubspaceBounds.refute_a4_12_5_M20774` |
| `q = 4` | `A_4(12, 8)` | `240` | **`233`** | `-7` | Yes (`A_4(11,8)<=60`) | `QarySubspaceBounds.refute_a4_12_8_M234` |
| `q = 5` | `A_5(7, 3)` | `2,291` | **`2,239`** | `-52` | No | `QarySubspaceBounds.refute_a5_7_3_M2240` |
| `q = 5` | `A_5(8, 3)` | `9,672` | **`9,588`** | `-84` | No | `QarySubspaceBounds.refute_a5_8_3_M9589` |
| `q = 5` | `A_5(8, 4)` | `2,291` | **`2,239`** | `-52` | No | `QarySubspaceBounds.refute_a5_8_4_M2240` |
| `q = 5` | `A_5(9, 3)` | `44,642` | **`43,588`** | `-1,054` | No | `QarySubspaceBounds.refute_a5_9_3_M43589` |
| `q = 5` | `A_5(9, 4)` | `9,672` | **`9,581`** | `-91` | No | `QarySubspaceBounds.refute_a5_9_4_M9582` |
| `q = 5` | `A_5(10, 3)` | `217,013` | **`210,110`** | `-6,903` | No | `QarySubspaceBounds.refute_a5_10_3_M210111` |
| `q = 5` | `A_5(10, 4)` | `44,642` | **`43,582`** | `-1,060` | No | `QarySubspaceBounds.refute_a5_10_4_M43583` |
| `q = 5` | `A_5(11, 3)` | `1,085,053` | **`1,052,868`** | `-32,185` | No | `QarySubspaceBounds.refute_a5_11_3_M1052869` |
| `q = 5` | `A_5(11, 4)` | `217,013` | **`210,130`** | `-6,883` | No (`210,110` punct.) | `QarySubspaceBounds.refute_a5_11_4_M210131` |
| `q = 5` | `A_5(11, 5)` | `44,379` | **`43,582`** | `-797` | No | `QarySubspaceBounds.refute_a5_11_5_M43583` |

### 3. Real-World Use
- **Coding-theory table maintainers** can audit all 35 rational Farkas certificates in `20 ms` or replay every Lean 4 theorem in `19 s`.
- **Storage and communications engineers** get sharper non-binary block-code capacity ceilings for `q = 3, 4, 5` modulation alphabets.
- **Formal-methods researchers** can reuse the `Init`-only `F_4` character-averaging library and exact-integer `farkas_cert_sound` kernel in [QarySubspaceBounds.lean](QarySubspaceBounds.lean).

---

## Layer 1: Prior Art Split & Exact Scope Caveats

### Credited Prior Art vs. New Result
- **Credited Prior Art:**
  - **Delsarte (1973):** Association-scheme linear programming bound via Krawtchouk positivity (yielding `A_4(6, 3) <= 179`).
  - **Litjens, Polak, and Schrijver (2017):** Semidefinite programming bound `A_4(6, 3) <= 176` in Brouwer's quaternary table.
  - **Brouwer's Online Code Tables:** Published reference ceilings in `ternary-1.html`, `quaternary-1.html`, and `5ary-1.html` (snapshot December 2026).
  - **Tseng and Yu (`arXiv:2612.18146`, Dec 2026):** Introduced integer-projection linear programming cuts for binary (`q = 2`) codes.
  - **Kapralov (Nov 2026):** Proved `A_4(9, 7) = 18` in Brouwer's quaternary table.
  - **Katsutoshi Hashimoto (`10.5281/zenodo.24912279`, 7 Dec 2026):** Published exact rational SDP and cutting-plane upper bounds for non-binary codes.
  - **Craig Vander Galien (`10.5281/zenodo.25161089`, Dec 2026; v1.8 `10.5281/zenodo.25506338`):** Published non-binary Hamming upper bounds overlapping `34` of our `35` Brouwer entries.
- **Exact Calibration vs. Vander Galien (v1.0 and v1.1):**
  - `PRF-006` is **strictly tighter on `14` entries**: `A_3(9,3) <= 921`, `A_3(11,3) <= 6,990`, `A_3(14,3) <= 153,430`, `A_4(7,3) <= 585`, `A_4(8,3) <= 2,251`, `A_4(10,3) <= 30,257`, `A_4(11,4) <= 30,257`, `A_4(11,5) <= 6,214`, `A_4(12,5) <= 20,773`, `A_4(12,8) <= 233`, `A_5(8,3) <= 9,588`, `A_5(8,4) <= 2,239`, `A_5(9,3) <= 43,588`, and `A_5(9,4) <= 9,581`.
  - `PRF-006` covers **`1` entry absent from Vander Galien**: `A_3(10,4) <= 887`.
  - `PRF-006` **ties `9` entries** (including `A_4(6,3) <= 172`, `A_3(10,3) <= 2,755`, `A_3(14,8) <= 234`, `A_3(15,9) <= 164`, `A_3(16,5) <= 77,196`, `A_3(16,9) <= 448`, `A_4(11,3) <= 108,516`, `A_4(12,4) <= 108,516`, and `A_5(7,3) <= 2,239`).
  - **Vander Galien is tighter on `11` entries:** `A_3(12,5)<=1,545`, `A_3(15,3)<=434,718`, `A_4(8,4)<=583`, `A_4(9,3)<=8,970`, `A_4(9,4)<=2,245`, and `A_4(12,3)<=416,590`. Vander Galien is also tighter on `A_5(10,3)<=210,079`, `A_5(10,4)<=43,556`, `A_5(11,3)<=1,050,395`, `A_5(11,4)<=210,000`, and `A_5(11,5)<=43,399`.
- **New Result:** We prove `35` pure-kernel `Init`-only Lean 4.34.0 bounds via monomial-averaged `F_q`-linear subspace cuts (`R_b`, `P_b`, `MDS`, `HEX_6_3`). This includes `14` bounds tighter than Vander Galien, `1` unique entry (`A_3(10,4)<=887`), and a concrete `F_4^6` proof of `A_4(6,3)<=172`.

### Exact Scope & Limitations (Zero Overclaim)
1. **Hamming metric only (not Grassmannian subspace codes):** All 35 bounds are upper bounds on classical Hamming-metric `q`-ary block codes `A_q(n, d)` in `F_q^n`. Linear subspaces `W` are used solely as coset-projection test domains.
2. **Layer A vs. Layer B scope:** `QarySubspaceBounds.a4_6_3_le_172` proves `A_4(6, 3) <= 172` directly for concrete `List (Fin 6 → F4)` codes with zero distance-distribution axioms. All 35 `refute_a*` theorems prove `False` from `QaryCodeDist q n d M` via `QarySubspaceBounds.farkas_cert_sound`.
3. **Excluded trivial shortening corollaries:** Bounds `A_4(10, 7) <= 72`, `A_4(11, 7) <= 288`, and `A_4(12, 7) <= 1152` follow directly from Kapralov's `A_4(9, 7) = 18`. We exclude all three from our 35-bound count.
4. **External-capacity disclosure:** Exactly 3 of the 35 theorems (`refute_a3_10_4_M888`, `refute_a4_9_3_M9015`, `refute_a4_12_8_M234`) take one explicit `CapHolds` hypothesis. Note that `A_4(8, 3) <= 2340` used by `A_4(9, 3)` is already superseded by our own zero-external `refute_a4_8_3_M2252` (`<= 2251`).
5. **Puncturing note on `A_5(11, 4)`:** `refute_a5_11_4_M210131` proves `A_5(11, 4) <= 210,130` directly with zero external assumptions. Puncturing `A_5(11, 4)` implies `A_5(11, 4) <= A_5(10, 3) <= 210,110`.

---

## Layer 2: Independent Audit Summary

See [`AUDIT.md`](AUDIT.md) for the complete adversarial verification log, prior-art ledger, positive control tests, and negative control rejections.

---

## Layer 3: How to Verify Every Claim

Verify the full repository from scratch:
```bash
python3 verify_all.py
```

Or verify `PRF-006` directly:
```bash
lean gems/006_qary_subspace_code_bounds/QarySubspaceBounds.lean
python3 gems/006_qary_subspace_code_bounds/verify.py
```
