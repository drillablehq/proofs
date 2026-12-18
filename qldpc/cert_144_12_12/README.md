# Formal CSS Distance Certificate for `[[144, 12, 12]]` (IBM Gross Code)

This directory contains a self-contained Lean 4 (`v4.34.0`) machine-checked proof of the exact CSS parameters of `codes/144-12-12.json` from `unitaryfoundation/qldpc-challenge` (`checks_sha256`: `26a8abbca98e650185b3a9518cc0eaee51fe42910895375217a626781256b678`).

## What is proved

Theorem `QldpcFormal.Cert144.gross_144_12_12_exact_css_certificate` proves all of the following directly in Lean 4's kernel with no Mathlib dependency, no `sorry`, no `native_decide`, and no `Lean.ofReduceBool`:

1. CSS commutation: `H_X H_Z^T = 0` over GF(2) (`CssCommute HX HZ`).
2. Exact ranks via verified RREF basis witnesses: `rank(H_X) = 66` and `rank(H_Z) = 66`, giving `k = 144 - 66 - 66 = 12`.
3. Exact X-distance `d_X = 12`: every nontrivial X-logical operator has Hamming weight at least 12, and an explicit weight-12 X-logical witness is certified in `ker(H_Z) \ rowSpan(H_X)`.
4. Exact Z-distance `d_Z = 12`: transferred from `d_X >= 12` by a verified bijective X/Z duality permutation (`zxSwap`), paired with an explicit weight-12 Z-logical witness in `ker(H_X) \ rowSpan(H_Z)`.

The lower bound reduction (`QldpcFormal/Core.lean`) proves stabilizer-minimality reduction, even-weight parity from odd column weights (`col_wt = 3`), transitive automorphism anchor reduction (`3` generators plus explicit orbit words sending `0 -> q` for all `q < 144`), and complete soundness of the 6-opcode branch-and-bound refutation verifier (`replayLoop_sound`) against the 19,979-byte `W = 10` refutation stream.

## Axioms and reproduction

```sh
cd qldpc/cert_144_12_12
lake build QldpcFormal.Cert144
python3 scripts/check_binding.py
```

`#print axioms QldpcFormal.Cert144.gross_144_12_12_exact_css_certificate` reports only `[propext, Classical.choice, Quot.sound]`.
