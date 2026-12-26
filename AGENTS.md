# Agent Guide for `github.com/drillablehq/proofs`

This repository holds machine-verified mathematical proofs and independent cross-verifiers. Use this guide to inspect or verify any gem without wasting context or compute.

## 1. Fast Entry Points
- Read [`registry.json`](registry.json) first. It lists every gem ID (`PRF-001` onward), exact Lean 4 entrypoint, expected theorem count, and verifier script.
- Run the fast static gate before compiling Lean:
  ```bash
  python3 verify_all.py --hygiene-only
  ```
- Verify one specific gem end-to-end (Lean 4 compile, `#print axioms`, README bindings, prose checks, and exact verifier):
  ```bash
  python3 verify_all.py --gem PRF-007
  ```
- Verify the full catalog and refresh [`VERIFICATION_RECEIPT.json`](VERIFICATION_RECEIPT.json):
  ```bash
  python3 verify_all.py
  ```

## 2. Context-Budget Tips
- Inspect a gem's `README.md` and `AUDIT.md` before opening large `.lean` files.
- Check the header line map inside certificate-heavy `.lean` files. For example, `gems/007_qc_ldpc_girth12_lifting/QCLDPCGirth12.lean` puts all core theory before Section 5 and raw BST literals after.
- Prefer structured exports (`records_*.json`, `exports/*.csv`, `exports/*.txt`) when extracting concrete witnesses or tables.

## 3. Trust Model and Scope
- Every `Init`-only Lean 4 proof compiles under Lean `4.34.0` with `0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`, and strictly standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Each gem's `README.md` and `AUDIT.md` separate what the Lean 4 kernel proves from what standalone Python or C++ certifiers check.
- CI (`.github/workflows/verify.yml`) reads `registry.json` dynamically and verifies every gem in parallel.
