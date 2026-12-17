# Grade-A Gem Writeup Template (ASD-STE100 Style)

Use this template for every new breakthrough promoted into `public_proofs/`:

**Writing Rules (ASD-STE100 Simplified Technical English):**
- Keep sentences short (target 10–18 words; maximum 25 words).
- Use active voice (`The auction assigns...`, `The solver proves...`).
- Use one consistent word per technical concept (define it once; do not rotate synonyms).
- State exact numbers, exact assumptions, and exact limits. Zero hype.

---

## Gem #N — <Plain-English Title>

- **Formal Proof / Artifact:** `<path>` (`<compiler/solver>`, `0 sorry`, `<axiom summary>`)
- **Independent Cross-Verifier:** `<path>` (`<exact scope & 0 violations>`)
- **Prior-Art Check:** `<exact baseline / paper / commit compared against>`

### 1. The Problem
<3–5 short active sentences explaining the real-world problem and why existing methods fail.>

### 2. What We Proved
<Exact formula, code, or theorem statement + 2–3 short sentences explaining both sides of the result.>

### 3. Real-World Use
<3 bullet points naming the exact engineering/research teams who can apply this and how.>

### 4. How to Verify Every Claim
```bash
python3 verify_all.py
```
