# Grade-A Proof Package Standard & Release Checklist (`PRF-007+`)

Use this template and checklist for every new breakthrough promoted into `public_proofs/`.

## Writing Rules (ASD-STE100 + Mailroom `public_doc` Profile)
- **Canonical Attribution:** Always attribute public proof packages, `README.md`, `AUDIT.md`, and companion LaTeX/PDF papers to `Drillable (AI-Assisted Research Report)` (and set `pdfauthor={Drillable}, pdfcreator={Drillable}, pdfproducer={Drillable}` in LaTeX `hyperref`). Never put personal bylines (`Jared`) or author metadata placeholders in public docs or PDFs (enforced by `bin/mailroom check --profile public_doc|pdf` and `bin/mailroom check-pdf`).
- Keep sentences short (target 10-18 words; hard maximum 25 words in both `README.md` and `AUDIT.md`).
- Use active voice (`The solver proves...`, `The verifier checks...`).
- Ban em-dashes and en-dashes outside fenced code blocks (use periods, commas, colons, or `-`).
- Use one consistent term per concept. State exact numbers, exact assumptions, and exact scope limits. Zero hype.

## Mandatory Package Checklist Before Release
1. **Self-contained Lean 4 kernel proof (`Init`-only Lean `4.34.0`):**
   - `0 sorry`, `0 admit`, `0 native_decide`, `0 ofReduceBool`, `0 custom axioms`, `0 warnings`.
   - Transitive `#print axioms` subset of `{propext, Classical.choice, Quot.sound}`.
   - For files over 1,000 lines or with embedded certificate literals, add a header line-range map. Agents can then read core theory without scanning raw certificate data.
2. **Standalone zero-trust exact verifier (`verify.py`):**
   - Run all primary checks, Lean-to-data parity, negative controls, and `MANIFEST.sha256` verification by default with zero flags. CI runs must match the full check.
   - Pass static Python hygiene (`ast.parse`, zero `TODO/FIXME/HACK/Wait:` markers, at most one `sys.path.insert`).
3. **Practitioner exports & companion certifiers (when applicable):**
   - Ship machine-readable JSON plus drop-in tabular/domain exports (`exports/*.csv`, `exports/*.txt`).
   - Bundle clean, portable C++/Rust/SAT certifiers (`certifiers/` + `Makefile`) for computational lower bounds outside Lean. State the Lean versus external boundary clearly in Layer 1.
4. **Checksums, registry, and dynamic CI:**
   - Generate `MANIFEST.sha256` covering every file in the gem folder (excluding `MANIFEST.sha256` and `VERIFICATION_RECEIPT.json`).
   - Add the gem to `registry.json` with exact `expected_theorems`. Dynamic CI (`.github/workflows/verify.yml`) discovers new gems from `registry.json` automatically.
5. **Pre-push verification gates (all must pass with `0` errors):**
   - `python3 verify_all.py --hygiene-only` (checks leaks across `.md/.json/.py/.lean/.cpp/.h/.csv/.txt`, Python hygiene, README-to-Lean bindings, `<=25w` STE on `README.md` + `AUDIT.md`, and `0` em/en-dashes).
   - `python3 verify_all.py --gem PRF-XXX` (single-gem fast check) and `python3 verify_all.py` (refreshes top-level `VERIFICATION_RECEIPT.json`).

---

## Gem Writeup Template

```markdown
# Gem `<nnn>`: <Plain-English Title>

**Attribution:** Drillable (AI-Assisted Research Report)
- **ID:** `PRF-nnn` | **Domain:** <Domain>
- **Lean 4 Kernel Proof:** [`<File>.lean`](<File>.lean) (`Init`-only Lean `4.34.0`, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only)
- **Standalone Verifier:** [`verify.py`](verify.py) (<exact scope, runtime, and negative controls>)
- **Audit Summary:** [`AUDIT.md`](AUDIT.md) | **Manifest & Receipt:** [`MANIFEST.sha256`](MANIFEST.sha256), [`VERIFICATION_RECEIPT.json`](VERIFICATION_RECEIPT.json)

## Layer 0: Plain English

### 1. The Problem
<3-5 short active sentences explaining the real-world problem and incumbent gap.>

### 2. What We Proved
<Exact formula, table, or theorem names bound to `<File>.lean` + 2-4 short sentences.>

### 3. Real-World Use
- <3 bullets naming exact engineering or research teams and concrete usage.>

## Layer 1: Prior Art Split & Exact Scope Caveats
- **Credited Prior Art:** <exact papers, tables, or commits>
- **New Results:** <exact delta>
- **Exact Scope & Limitations:** <explicit Lean vs. external certifier boundary>

## Layer 2: Independent Audit Summary
See [`AUDIT.md`](AUDIT.md).

## Layer 3: How to Verify Every Claim
```bash
python3 verify_all.py --gem PRF-008
```
```
