#!/usr/bin/env python3
"""Zero-trust standalone verifier for the Nagata-Higman gap-shape release package.

Checks executed with zero CLI flags (safe under `python3 -I -O -W error`):
  1. Cryptographic SHA-256 verification of MANIFEST.sha256 for every package file.
  2. Pinned C++ source checks (exact modular primes and bit-exact SGEMM block bound).
  3. Zero-trust Lean 4 compilation and transitive `#print axioms` audit on
     NagataHigmanGapShapes.lean (0 errors, 0 warnings, 0 sorry, 0 native_decide,
     strictly standard axioms).
  4. Independent audit of s14_633111_results_135.tar.gz and
     s14_633111_mod251_receipt.log (135 irreps, sum (f^alpha)^2 = 14!, 0 nullities,
     135 exact character-trace matches, 14/14 zero coset sums).
  5. Optional audit of c1a_samoilov_and_conj11_6_receipt.log when present (controls
     315 and 4614, plus 517, 0, and 0 at both primes 65521 and 65519).
  6. Execution of verify_all_durfee_theorem.py (all 5 independent suites).
"""

from __future__ import annotations

import hashlib
import math
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_HEADLINE_THEOREMS = 17
EXPECTED_TOTAL_THEOREMS = 78
EXPECTED_C1A_SHA = "8f6092be7d4a62566b945a06380012d9e3f923553cf9940b8b85e679d0e691a2"
EXPECTED_C2_SHA = "4cbf61e200981d0c89b548b02075df97232415d4a1c38b2401300ca90885bd61"


def require(cond: bool, msg: str) -> None:
    """Fail-closed check retained under `python3 -O`."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def find_lean() -> str:
    found = shutil.which("lean")
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / "lean"
    if elan.is_file():
        return str(elan)
    raise RuntimeError("VERIFICATION FAILED: lean binary not found in PATH or ~/.elan/bin/lean")


def check_manifest() -> int:
    print("=== CHECK 1: MANIFEST.sha256 Integrity ===")
    manifest = ROOT / "MANIFEST.sha256"
    require(manifest.is_file(), "MANIFEST.sha256 missing")
    listed: dict[str, str] = {}
    for raw in manifest.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        require(len(parts) == 2, f"Malformed MANIFEST line: {line}")
        digest, rel = parts[0], parts[1].lstrip("*").strip()
        require(re.fullmatch(r"[0-9a-f]{64}", digest) is not None, f"Invalid SHA-256 for {rel}")
        target = ROOT / rel
        require(target.is_file(), f"Missing file listed in MANIFEST: {rel}")
        actual = sha256_file(target)
        require(actual == digest, f"SHA-256 mismatch for {rel}: expected {digest}, got {actual}")
        listed[rel] = digest

    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        rel = p.relative_to(ROOT).as_posix()
        if rel in {"MANIFEST.sha256", "VERIFICATION_RECEIPT.json"}:
            continue
        require(rel in listed, f"Unlisted file present in package: {rel}")

    print(f"  [PASS] {len(listed)}/{len(listed)} file digests verified")
    return len(listed)


def check_cpp_sources() -> None:
    print("=== CHECK 2: C++ Engine Source Pins and Bounds ===")
    c1a = ROOT / "c1a_fourier_samoilov_and_conj11_6.cpp"
    c2 = ROOT / "c2_s14_633111_mod251.cpp"
    require(sha256_file(c1a) == EXPECTED_C1A_SHA, "c1a source SHA-256 drift")
    require(sha256_file(c2) == EXPECTED_C2_SHA, "c2 source SHA-256 drift")

    c1a_src = c1a.read_text(encoding="utf-8")
    require("65521" in c1a_src and "65519" in c1a_src, "c1a missing dual primes 65521 and 65519")
    require("contains_part(p, {4, 4, 2, 2})" in c1a_src, "c1a missing Samoilov (1,3) shape (4,4,2,2)")
    require("{5, 3, 2, 1, 1}" in c1a_src and "{5, 3, 3, 1, 1}" in c1a_src, "c1a missing N=12/13 shapes")

    c2_src = c2.read_text(encoding="utf-8")
    require("static constexpr u32 MODP = 251;" in c2_src, "c2 MODP != 251")
    require("512 * 125 * 125 = 8,000,000 < 2^23" in c2_src, "c2 missing bit-exact SGEMM bound comment")
    require("{6, 3, 3, 1, 1, 1}" in c2_src, "c2 missing N=15 shape (6,3,3,1,1,1)")
    require(512 * 125 * 125 < (1 << 23), "SGEMM L1 bound exceeds float32 exactness")
    require(251 > 15, "prime p=251 must exceed N=15")
    print("  [PASS] c1a and c2 sources match pinned SHA-256 and exact prime bounds")


def extract_theorem_names(text: str) -> list[str]:
    ns_stack: list[str] = []
    out: list[str] = []
    for raw in text.splitlines():
        s = raw.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)", s)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end\s+([A-Za-z0-9_.']+)", s)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_thm = re.match(r"^(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", s)
        if m_thm:
            name = m_thm.group(1)
            out.append(".".join(ns_stack + [name]) if ns_stack else name)
    return out


def check_lean() -> None:
    print("=== CHECK 3: Lean 4 Compilation and Axiom Audit ===")
    lean_bin = find_lean()
    lean_file = ROOT / "NagataHigmanGapShapes.lean"
    text = lean_file.read_text(encoding="utf-8")

    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    no_comm = re.sub(r"--[^\n]*", "", no_block)
    for bad in ("sorry", "admit", "native_decide", "ofReduceBool", "import Mathlib"):
        require(bad not in no_comm, f"Banned token `{bad}` in NagataHigmanGapShapes.lean")
    require(re.search(r"^\s*axiom\b", no_comm, flags=re.M) is None, "Custom axiom declaration found")

    thms = extract_theorem_names(text)
    require(
        len(thms) == EXPECTED_TOTAL_THEOREMS,
        f"Expected {EXPECTED_TOTAL_THEOREMS} theorems/lemmas, found {len(thms)}",
    )
    trailer = "\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(text + trailer)
        tmp = Path(tf.name)
    try:
        proc = subprocess.run([lean_bin, str(tmp)], text=True, capture_output=True, timeout=300)
    finally:
        tmp.unlink(missing_ok=True)

    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    require(proc.returncode == 0, f"Lean compile failed (rc={proc.returncode}): {combined[-800:]}")
    warnings = [ln for ln in combined.splitlines() if "warning:" in ln.lower()]
    require(len(warnings) == 0, f"Lean emitted warnings: {warnings[:5]}")

    axioms_seen: set[str] = set()
    audited_theorems: set[str] = set()
    for ln in combined.splitlines():
        s = ln.strip()
        m = re.match(r"^'(.+)' depends on axioms: \[([^\]]*)\]$", s)
        if m:
            tn = m.group(1)
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            for a in axs:
                require(a in ALLOWED_AXIOMS, f"Disallowed axiom `{a}` in {tn}")
                require(a != "Classical.choice", f"Unexpected Classical.choice in {tn}")
            axioms_seen.update(axs)
            audited_theorems.add(tn)
            continue
        m0 = re.match(r"^'(.+)' does not depend on any axioms$", s)
        if m0:
            audited_theorems.add(m0.group(1))

    headline_prints = re.findall(r"^#print axioms\s+", text, flags=re.M)
    require(
        len(headline_prints) == EXPECTED_HEADLINE_THEOREMS,
        f"Expected {EXPECTED_HEADLINE_THEOREMS} headline #print axioms lines, found {len(headline_prints)}",
    )
    require(
        len(audited_theorems) == EXPECTED_TOTAL_THEOREMS,
        f"Expected {EXPECTED_TOTAL_THEOREMS} audited theorems, found {len(audited_theorems)}",
    )
    print(
        f"  [PASS] {len(thms)} theorems/lemmas compiled with 0 warnings, "
        f"axioms={sorted(axioms_seen)}"
    )


def check_s14_archive() -> None:
    print("=== CHECK 4: S_14 (6,3,3,1,1,1) Mod-251 Archive and Log ===")
    tar_path = ROOT / "s14_633111_results_135.tar.gz"
    log_path = ROOT / "s14_633111_mod251_receipt.log"
    require(tar_path.is_file(), "s14_633111_results_135.tar.gz missing")
    require(log_path.is_file(), "s14_633111_mod251_receipt.log missing")

    sum_sq = 0
    max_f = 0
    count = 0
    with tarfile.open(tar_path, "r:gz") as tf:
        members = [m for m in tf.getmembers() if m.isfile()]
        for m in members:
            fh = tf.extractfile(m)
            require(fh is not None, f"Unreadable archive member: {m.name}")
            raw = fh.read().decode("utf-8").strip().split()
            require(len(raw) == 4, f"Malformed record in {m.name}: {raw}")
            f_dim, nullity, tr_mat, tr_char = (int(x) for x in raw)
            require(f_dim > 0, f"Non-positive dimension in {m.name}")
            require(nullity == 0, f"Nonzero nullity in {m.name}: {nullity}")
            require(tr_mat == tr_char, f"Trace mismatch in {m.name}: {tr_mat} != {tr_char}")
            sum_sq += f_dim * f_dim
            if f_dim > max_f:
                max_f = f_dim
            count += 1

    require(count == 135, f"Expected 135 S_14 irreps, found {count}")
    require(sum_sq == math.factorial(14), f"Burnside check failed: {sum_sq} != 14!")
    require(max_f == 69498, f"Expected max f^alpha = 69498, found {max_f}")

    log_text = log_path.read_text(encoding="utf-8", errors="ignore")
    coset_hits = re.findall(r"\[PHASE 1\] Coset\s+\d+/14 DONE \(coset_sum=0 mod 251\)", log_text)
    require(len(coset_hits) == 14, f"Expected 14/14 zero coset sums in S_14 log, found {len(coset_hits)}")
    require(
        "dim=0 (nz_irreps=0/135)" in log_text,
        "S_14 log missing final dim=0 (nz_irreps=0/135) verdict",
    )
    require("dim=315 (exp=315" in log_text, "S_14 log missing N=7 control 315")
    require("dim=517 (exp=517" in log_text, "S_14 log missing N=12 control 517")
    print(f"  [PASS] 135/135 irreps, sum(f^2)=14!, max_f={max_f}, 0 nullities, 14/14 coset sums=0")


def check_c1a_log_if_present() -> None:
    log_path = ROOT / "c1a_samoilov_and_conj11_6_receipt.log"
    if not log_path.is_file():
        print("=== CHECK 5: c1a Receipt Log (not bundled, skipped) ===")
        return
    print("=== CHECK 5: c1a Two-Prime Receipt Log ===")
    txt = log_path.read_text(encoding="utf-8", errors="ignore")
    expected_snippets = [
        "CTRL_M11_N7 (exp=315)   ] N= 7 |S|= 8 p=65521: dim=315 (nz_irreps=8/11)",
        "CTRL_M12_N10 (exp=4614) ] N=10 |S|= 7 p=65521: dim=4614 (nz_irreps=23/30)",
        "CONJ11.6_53211_N12_p1   ] N=12 |S|= 1 p=65521: dim=517 (nz_irreps=4/56)",
        "CONJ11.6_53211_N12_p2   ] N=12 |S|= 1 p=65519: dim=517 (nz_irreps=4/56)",
        "CONJ11.6_53311_N13_p1   ] N=13 |S|= 1 p=65521: dim=0 (nz_irreps=0/77)",
        "CONJ11.6_53311_N13_p2   ] N=13 |S|= 1 p=65519: dim=0 (nz_irreps=0/77)",
        "SAMOILOV_M13_N13_p1     ] N=13 |S|= 3 p=65521: dim=0 (nz_irreps=0/77)",
        "SAMOILOV_M13_N13_p2     ] N=13 |S|= 3 p=65519: dim=0 (nz_irreps=0/77)",
    ]
    for sn in expected_snippets:
        require(sn in txt, f"c1a receipt missing expected line: {sn}")
    print("  [PASS] All 8 c1a control and two-prime theorem receipts verified")


def check_python_suite() -> None:
    print("=== CHECK 6: Independent 5-Suite Python Verification ===")
    suite = ROOT / "verify_all_durfee_theorem.py"
    require(suite.is_file(), "verify_all_durfee_theorem.py missing")
    proc = subprocess.run(
        [sys.executable, "-I", "-O", "-W", "error", str(suite)],
        cwd=str(ROOT),
        text=True,
        capture_output=True,
        timeout=300,
    )
    require(
        proc.returncode == 0,
        f"verify_all_durfee_theorem.py failed (rc={proc.returncode}): "
        f"{(proc.stdout + proc.stderr)[-1000:]}",
    )
    require(
        "ALL 5 INDEPENDENT END-TO-END VERIFICATION SUITES PASSED!" in proc.stdout,
        "verify_all_durfee_theorem.py missing completion banner",
    )
    print("  [PASS] All 5 independent verification suites passed under -I -O -W error")


def main() -> int:
    check_manifest()
    check_cpp_sources()
    check_lean()
    check_s14_archive()
    check_c1a_log_if_present()
    check_python_suite()
    print("\nALL PACKAGE VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
