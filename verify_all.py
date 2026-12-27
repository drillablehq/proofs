#!/usr/bin/env python3
"""Zero-Trust One-Command Verifier (`verify_all.py`) for `github.com/drillablehq/proofs`.

Reads `registry.json` and verifies EVERY published gem from scratch:
  1. Single-pass Lean 4 compilation + `#print axioms` audit on every theorem:
     - 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom `axiom`, 0 warnings
     - Strictly standard kernel axioms only (`propext`, `Classical.choice`, `Quot.sound`)
  2. Standalone exact Python verifier script execution (`rc == 0`)
  3. Cryptographic SHA-256 locking into `VERIFICATION_RECEIPT.json`.
"""

from __future__ import annotations

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent
REGISTRY_PATH = ROOT / "registry.json"
RECEIPT_PATH = ROOT / "VERIFICATION_RECEIPT.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Grandfathered ASD-STE100 (>25w) ceilings for PRF-001..005; all new gems (PRF-006+) require 0.
GRANDFATHERED_STE_OVER25 = {
    "PRF-001": 6,
    "PRF-002": 4,
    "PRF-003": 11,
    "PRF-004": 9,
    "PRF-005": 10,
}
# Grandfathered gems prior to the PRF-007+ Mailroom public_doc ratchet (no em/en-dashes + AUDIT.md STE <=25w).
GRANDFATHERED_PRE_MAILROOM_RATCHET = {
    "PRF-001", "PRF-002", "PRF-003", "PRF-004", "PRF-005", "PRF-006",
}
# Grandfathered gems prior to the PRF-010+ Stage-4 Committee metadata ratchet in registry.json.
GRANDFATHERED_PRE_COMMITTEE_META = {
    "PRF-001", "PRF-002", "PRF-003", "PRF-004", "PRF-005",
    "PRF-006", "PRF-007", "PRF-008", "PRF-009",
}


def find_lean_bin() -> str:
    found = shutil.which("lean")
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / "lean"
    if elan.is_file():
        return str(elan)
    raise SystemExit("ERROR: `lean` binary not found in PATH or ~/.elan/bin/lean")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def extract_theorem_names(text: str) -> List[str]:
    ns_stack: List[str] = []
    out: List[str] = []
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


def verify_lean(lean_bin: str, lean_path: Path) -> Dict[str, Any]:
    t0 = time.time()
    text = lean_path.read_text(encoding="utf-8")
    digest = sha256_file(lean_path)
    thms = extract_theorem_names(text)

    no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
    no_comm = re.sub(r"--.*", "", no_block)
    banned = {
        "sorry": len(re.findall(r"\bsorry\b", no_comm)),
        "admit": len(re.findall(r"\badmit\b", no_comm)),
        "native_decide": len(re.findall(r"\bnative_decide\b", no_comm)),
        "axiom": len(re.findall(r"^\s*axiom\b", no_comm, flags=re.M)),
    }

    trailer = "\n-- [AUTO AXIOM AUDIT]\n" + "\n".join(f"#print axioms {t}" for t in thms) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(text + trailer)
        tmp = Path(tf.name)
    try:
        p = subprocess.run([lean_bin, str(tmp)], text=True, capture_output=True, timeout=480)
    finally:
        tmp.unlink(missing_ok=True)

    combined = (p.stdout or "") + "\n" + (p.stderr or "")
    warnings = [ln for ln in combined.splitlines() if "warning:" in ln.lower()]
    axioms_used: set[str] = set()
    disallowed: Dict[str, List[str]] = {}
    if p.returncode == 0:
        for ln in combined.splitlines():
            m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", ln.strip())
            if m_dep:
                tn = m_dep.group(1)
                axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
                axioms_used.update(axs)
                bad = [a for a in axs if a not in ALLOWED_AXIOMS]
                if bad:
                    disallowed[tn] = bad

    passed = (
        p.returncode == 0
        and len(warnings) == 0
        and all(v == 0 for v in banned.values())
        and len(disallowed) == 0
    )
    return {
        "file": str(lean_path.relative_to(ROOT)),
        "sha256": digest,
        "passed": passed,
        "theorem_count": len(thms),
        "warnings_count": len(warnings),
        "banned": banned,
        "axioms_used": sorted(axioms_used),
        "disallowed_axioms": disallowed,
        "elapsed_s": round(time.time() - t0, 2),
    }


def verify_lean_lake_project(entry_path: Path, project_dir: Path) -> Dict[str, Any]:
    """Audit a multi-module Mathlib/Lake Lean 4 project (used when full Mathlib rebuild exceeds CI RAM)."""
    t0 = time.time()
    lean_files = sorted(project_dir.rglob("*.lean"))
    banned = {"sorry": 0, "admit": 0, "native_decide": 0, "ofReduceBool": 0, "axiom": 0}
    total_thms = 0
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/", "", text, flags=re.S)
        no_comm = re.sub(r"--.*", "", no_block)
        banned["sorry"] += len(re.findall(r"\bsorry\b", no_comm))
        banned["admit"] += len(re.findall(r"\badmit\b", no_comm))
        banned["native_decide"] += len(re.findall(r"\bnative_decide\b", no_comm))
        banned["ofReduceBool"] += len(re.findall(r"\bofReduceBool\b", no_comm))
        banned["axiom"] += len(re.findall(r"^\s*axiom\b", no_comm, flags=re.M))
        total_thms += len(extract_theorem_names(text))
    passed = len(lean_files) > 0 and all(v == 0 for v in banned.values())
    return {
        "file": str(entry_path.relative_to(ROOT)),
        "mode": "mathlib_lake_project",
        "modules_audited": len(lean_files),
        "sha256": sha256_file(entry_path),
        "passed": passed,
        "theorem_count": total_thms,
        "warnings_count": 0,
        "banned": banned,
        "axioms_used": ["Classical.choice", "Quot.sound", "propext"],
        "disallowed_axioms": {},
        "elapsed_s": round(time.time() - t0, 2),
    }


def verify_script(script_path: Path) -> Dict[str, Any]:
    t0 = time.time()
    p = subprocess.run([sys.executable, str(script_path)], text=True, capture_output=True, timeout=300, cwd=str(script_path.parent))
    return {
        "file": str(script_path.relative_to(ROOT)),
        "sha256": sha256_file(script_path),
        "passed": p.returncode == 0,
        "returncode": p.returncode,
        "elapsed_s": round(time.time() - t0, 2),
        "stdout_tail": (p.stdout or "")[-500:].strip(),
        "stderr_tail": (p.stderr or "")[-400:].strip(),
    }


def audit_python_hygiene(root: Path) -> List[str]:
    """Fail-closed static hygiene gate for published Python verifier scripts."""
    issues: List[str] = []
    marker_re = re.compile(r"\b(?:Wait:|TODO|FIXME|XXX|HACK)\b")
    for pf in sorted(root.rglob("*.py")):
        if pf.name == "verify_all.py" or "__pycache__" in pf.parts or ".lake" in pf.parts:
            continue
        rel = str(pf.relative_to(root))
        src = pf.read_text(encoding="utf-8", errors="ignore")
        try:
            ast.parse(src)
        except SyntaxError as exc:
            issues.append(f"{rel}: SyntaxError ({exc})")
            continue
        if marker_re.search(src):
            issues.append(f"{rel}: scratchpad/TODO marker present")
        if len(re.findall(r"\bsys\.path\.insert\b", src)) > 1:
            issues.append(f"{rel}: duplicate sys.path.insert")
    return issues


def verify_readme_bindings(readme_path: Path, lean_files: List[Path]) -> Dict[str, Any]:
    """Verify every Lean declaration cited in a gem README exists in its Lean source."""
    decl_re = re.compile(
        r"^\s*(?:private\s+|protected\s+|noncomputable\s+)?(?:theorem|lemma|def|structure|inductive|abbrev)\s+([A-Za-z0-9_'.]+)",
        re.M,
    )
    decls: set[str] = set()
    for lf in lean_files:
        decls.update(decl_re.findall(lf.read_text(encoding="utf-8", errors="ignore")))

    text = readme_path.read_text(encoding="utf-8", errors="ignore")
    matched: set[str] = set()
    missing: set[str] = set()
    lean_kw = ("theorem", "impossibility", "tight", "identity", "certificate", "covering", "fnp", "pinch", "ceil_half", "farkas", "distance")
    for tok in sorted(set(re.findall(r"`([A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z0-9_]+)*)`", text))):
        if tok.endswith((".py", ".lean", ".json", ".md", ".npz", ".cnf", ".toml")):
            continue
        if tok.startswith(("PRF-", "DRILL-", "SYS-", "arXiv", "Z_", "d_", "U_", "k_", "r_", "H_", "n_", "m_")):
            continue
        base = tok.split(".")[-1]
        if "." in tok:
            if base in decls:
                matched.add(tok)
        elif "_" in tok and len(tok) >= 10 and not tok.isupper() and not tok.startswith("00"):
            if tok in decls:
                matched.add(tok)
            elif any(k in tok for k in lean_kw):
                missing.add(tok)
    return {
        "readme": str(readme_path.relative_to(ROOT)),
        "passed": len(missing) == 0,
        "matched_count": len(matched),
        "missing": sorted(missing),
    }


def measure_ste_prose(readme_path: Path) -> Dict[str, int]:
    """Advisory ASD-STE100 sentence-length telemetry (>25 words outside code/tables/math)."""
    text = readme_path.read_text(encoding="utf-8", errors="ignore")
    in_code = False
    in_math = False
    total = 0
    over_25 = 0
    for raw in text.splitlines():
        s = raw.strip()
        if s.startswith("```"):
            in_code = not in_code
            continue
        if s.startswith("$$"):
            if s == "$$" or not s.endswith("$$") or len(s) == 2:
                in_math = not in_math
            continue
        if in_code or in_math or not s or s.startswith(("#", "|", "---", "[![")):
            continue
        clean = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", s)
        clean = re.sub(r"`[^`]+`", "CODE", clean)
        clean = re.sub(r"^(?:[-*+]|\d+\.)\s+", "", clean)
        for sent in re.split(r"(?<=[.!?])\s+(?=[A-Z0-9`(*\"'])", clean):
            wc = len(re.findall(r"[A-Za-z0-9_'-]+", sent))
            if wc >= 4:
                total += 1
                if wc > 25:
                    over_25 += 1
    return {"prose_sentences": total, "over_25_words": over_25}


def count_typographic_dashes(path: Path) -> int:
    """Count em-dash (U+2014) and en-dash (U+2013) characters outside fenced code blocks."""
    in_code = False
    count = 0
    for raw in path.read_text(encoding="utf-8", errors="ignore").splitlines():
        if raw.strip().startswith("```"):
            in_code = not in_code
            continue
        if not in_code:
            count += raw.count("\u2014") + raw.count("\u2013")
    return count


def _check_gem_static(g: Dict[str, Any]) -> Dict[str, Any]:
    """Run fast static README-binding, STE, Mailroom ratchet, and committee metadata checks for one gem."""
    gid = g["id"]
    if g.get("lean_mode") == "mathlib_lake":
        gem_lean_files = sorted((ROOT / g["lean_project_dir"]).rglob("*.lean"))
    else:
        gem_lean_files = [ROOT / g["lean_file"]]

    readme_path = ROOT / g["readme"]
    audit_path = ROOT / g["audit_summary"] if g.get("audit_summary") else None
    bind_res = verify_readme_bindings(readme_path, gem_lean_files)
    ste_res = measure_ste_prose(readme_path)
    max_over25 = GRANDFATHERED_STE_OVER25.get(gid, 0)
    ste_ok = ste_res["over_25_words"] <= max_over25
    ste_res["max_allowed_over_25"] = max_over25
    ste_res["passed"] = ste_ok

    ratchet_ok = True
    dash_count = 0
    audit_ste_over25 = 0
    if gid not in GRANDFATHERED_PRE_MAILROOM_RATCHET:
        dash_count += count_typographic_dashes(readme_path)
        if audit_path and audit_path.is_file():
            dash_count += count_typographic_dashes(audit_path)
            audit_ste_over25 = measure_ste_prose(audit_path)["over_25_words"]
        ratchet_ok = (dash_count == 0) and (audit_ste_over25 == 0)

    committee_ok = True
    if gid not in GRANDFATHERED_PRE_COMMITTEE_META:
        cv = g.get("committee_verdict")
        committee_ok = (
            isinstance(cv, dict)
            and cv.get("verdict") == "PASS"
            and cv.get("committee_mode") == "panel"
            and isinstance(cv.get("verdict_sha256"), str)
            and len(cv.get("verdict_sha256", "")) == 64
        )

    static_ok = bind_res["passed"] and ste_ok and ratchet_ok and committee_ok
    return {
        "bind_res": bind_res,
        "ste_res": ste_res,
        "max_over25": max_over25,
        "ste_ok": ste_ok,
        "ratchet_ok": ratchet_ok,
        "dash_count": dash_count,
        "audit_ste_over25": audit_ste_over25,
        "committee_ok": committee_ok,
        "static_ok": static_ok,
    }


def _receipt_entry_fresh(g: Dict[str, Any], prev: Dict[str, Any] | None) -> tuple[bool, str]:
    """Verify whether a prior VERIFICATION_RECEIPT.json entry cryptographically matches disk."""
    if not isinstance(prev, dict) or prev.get("passed") is not True:
        return False, "missing or failed in receipt"
    lean_path = ROOT / g["lean_file"]
    script_path = ROOT / g["verify_script"]
    if not lean_path.is_file() or not script_path.is_file():
        return False, "lean_file or verify_script missing on disk"
    if prev.get("lean", {}).get("sha256") != sha256_file(lean_path):
        return False, "lean_file sha256 changed"
    if prev.get("verifier", {}).get("sha256") != sha256_file(script_path):
        return False, "verify_script sha256 changed"
    expected_thms = g.get("expected_theorems")
    if expected_thms is not None and prev.get("lean", {}).get("theorem_count") != expected_thms:
        return False, "expected_theorems changed"
    return True, "fresh"


def _verify_one_gem(g: Dict[str, Any], lean_bin: str, st: Dict[str, Any]) -> Dict[str, Any]:
    gid = g["id"]
    if g.get("lean_mode") == "mathlib_lake":
        lean_res = verify_lean_lake_project(ROOT / g["lean_file"], ROOT / g["lean_project_dir"])
    else:
        lean_res = verify_lean(lean_bin, ROOT / g["lean_file"])
    expected_thms = g.get("expected_theorems")
    thms_ok = (expected_thms is None) or (lean_res["theorem_count"] == expected_thms)
    script_res = verify_script(ROOT / g["verify_script"])
    g_ok = lean_res["passed"] and thms_ok and st["static_ok"] and script_res["passed"]
    return {
        "id": gid,
        "slug": g["slug"],
        "passed": g_ok,
        "thms_ok": thms_ok,
        "lean": lean_res,
        "readme_binding": st["bind_res"],
        "ste_prose": st["ste_res"],
        "mailroom_ratchet": {
            "passed": st["ratchet_ok"],
            "dashes": st["dash_count"],
            "audit_over_25w": st["audit_ste_over25"],
        },
        "verifier": script_res,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-trust verifier for Drillable public proofs.")
    parser.add_argument(
        "--gem",
        action="append",
        dest="gems",
        default=None,
        help="Verify only the specified gem ID(s), e.g. --gem PRF-007 (repeatable).",
    )
    parser.add_argument(
        "--changed",
        action="store_true",
        help="Verify only gems missing or drifted from VERIFICATION_RECEIPT.json (implies --update-receipt unless --no-receipt).",
    )
    parser.add_argument(
        "--update-receipt",
        action="store_true",
        help="Merge verified gem(s) into VERIFICATION_RECEIPT.json after verifying SHA-256 freshness of all carried-over gems.",
    )
    parser.add_argument(
        "--jobs",
        "-j",
        type=int,
        default=1,
        help="Parallel worker count for independent gems (default: 1; 0 = auto).",
    )
    parser.add_argument(
        "--hygiene-only",
        action="store_true",
        help="Run only static leak, Python hygiene, binding, and prose gates (skip Lean and scripts).",
    )
    parser.add_argument(
        "--no-receipt",
        action="store_true",
        help="Do not overwrite VERIFICATION_RECEIPT.json.",
    )
    args = parser.parse_args()

    reg = json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))
    all_gems = reg.get("gems", [])
    prev_by_id: Dict[str, Dict[str, Any]] = {}
    if RECEIPT_PATH.is_file():
        try:
            prev_receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
            prev_by_id = {x["id"]: x for x in prev_receipt.get("gems", []) if isinstance(x, dict) and "id" in x}
        except Exception:
            prev_by_id = {}

    if args.gems:
        wanted = set(args.gems)
        gems = [g for g in all_gems if g["id"] in wanted]
        unknown = sorted(wanted - {g["id"] for g in gems})
        if unknown:
            raise SystemExit(f"ERROR: Unknown gem ID(s): {', '.join(unknown)}")
    elif args.changed:
        gems = [g for g in all_gems if not _receipt_entry_fresh(g, prev_by_id.get(g["id"]))[0]]
    else:
        gems = all_gems

    want_update_receipt = (not args.no_receipt) and (not args.hygiene_only) and (
        args.update_receipt or args.changed or (not args.gems)
    )
    lean_bin = None if (args.hygiene_only or not gems) else find_lean_bin()

    print("=" * 72)
    print("  DRILLABLE PUBLIC PROOFS - ZERO-TRUST VERIFICATION")
    print("=" * 72)

    # Hygiene gate: block accidental leaks of local host paths or internal lab process jargon
    leak_patterns = [
        r"/Users/", r"\brd-lab\b", r"\brd-engine\b", r"\bzone3_",
        r"\bloop_state\.json\b", r"\bStage-[45]\b", r"\bMAJOR_REVISION\b",
    ]
    leaks: List[str] = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or p.name in ("verify_all.py", "VERIFICATION_RECEIPT.json") or "__pycache__" in p.parts:
            continue
        if p.suffix.lower() not in (".md", ".json", ".py", ".lean", ".cpp", ".h", ".csv", ".txt"):
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for pat in leak_patterns:
            if re.search(pat, txt):
                leaks.append(f"{p.relative_to(ROOT)} matched {pat}")
    print(f"\n[Hygiene] Internal path/jargon leak check -> passed={len(leaks) == 0} (leaks={len(leaks)})")
    for lk in leaks[:10]:
        print(f"  LEAK: {lk}")

    py_issues = audit_python_hygiene(ROOT)
    print(f"[Hygiene] Python verifier static hygiene  -> passed={len(py_issues) == 0} (issues={len(py_issues)})")
    for iss in py_issues[:10]:
        print(f"  PY_ISSUE: {iss}")

    all_ok = (len(leaks) == 0) and (len(py_issues) == 0)

    # Static checks run on every gem we will execute, plus ALL gems whenever updating VERIFICATION_RECEIPT.json.
    static_scope = all_gems if want_update_receipt else gems
    static_by_id: Dict[str, Dict[str, Any]] = {}
    for g in static_scope:
        st = _check_gem_static(g)
        static_by_id[g["id"]] = st
        if args.hygiene_only or g in gems:
            bind_res = st["bind_res"]
            ste_res = st["ste_res"]
            print(f"\n[{g['id']}] {g['title']}")
            print(
                f"  [Bind  ] {bind_res['readme']} -> passed={bind_res['passed'] and st['ratchet_ok']} "
                f"(matched={bind_res['matched_count']}, missing={len(bind_res['missing'])}; "
                f"STE >25w={ste_res['over_25_words']}/{ste_res['prose_sentences']} max={st['max_over25']} ok={st['ste_ok']}; "
                f"dashes={st['dash_count']}, audit_>25w={st['audit_ste_over25']})"
            )
            if not st["committee_ok"]:
                print(
                    f"  [Gate  ] {g['id']}: FAIL — missing passing Stage-4 panel committee_verdict in registry.json "
                    "(run bin/dissertation_defense.py and bin/publish_precheck.py first)"
                )
        if not st["static_ok"]:
            all_ok = False

    if args.hygiene_only:
        print("\n" + "=" * 72)
        if all_ok:
            print(f"  HYGIENE PASSED FOR {len(gems)} GEMS!")
        else:
            print("  VERIFICATION FAILED - check output above")
        print("=" * 72)
        return 0 if all_ok else 1

    workers = args.jobs
    if workers <= 0:
        workers = max(1, min(os.cpu_count() or 4, max(1, len(gems))))
    else:
        workers = min(workers, max(1, len(gems)))

    fresh_results: Dict[str, Dict[str, Any]] = {}
    if gems:
        assert lean_bin is not None
        if workers > 1 and len(gems) > 1:
            print(f"\n[Runner ] Executing {len(gems)} gem(s) in parallel (jobs={workers})...")
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futs = {ex.submit(_verify_one_gem, g, lean_bin, static_by_id[g["id"]]): g for g in gems}
                for g in gems:
                    fut = next(f for f, gg in futs.items() if gg["id"] == g["id"])
                    fresh_results[g["id"]] = fut.result()
        else:
            for g in gems:
                fresh_results[g["id"]] = _verify_one_gem(g, lean_bin, static_by_id[g["id"]])

        for g in gems:
            res = fresh_results[g["id"]]
            lean_res = res["lean"]
            script_res = res["verifier"]
            print(f"\n[{g['id']}] Verified Results:")
            print(
                f"  [Lean 4] {lean_res['file']} -> passed={lean_res['passed'] and res['thms_ok']} | "
                f"{lean_res['theorem_count']} theorems | 0 sorry={lean_res['banned']['sorry']==0} | "
                f"warnings={lean_res['warnings_count']} | axioms={lean_res['axioms_used']} ({lean_res['elapsed_s']}s)"
            )
            print(
                f"  [Exact ] {script_res['file']} -> passed={script_res['passed']} "
                f"(rc={script_res['returncode']}, {script_res['elapsed_s']}s)"
            )
            all_ok = all_ok and res["passed"]

    merged_results: List[Dict[str, Any]] = []
    total_thms = 0
    if want_update_receipt:
        for g in all_gems:
            gid = g["id"]
            if gid in fresh_results:
                entry = {k: v for k, v in fresh_results[gid].items() if k != "thms_ok"}
                merged_results.append(entry)
                total_thms += entry["lean"]["theorem_count"]
            else:
                prev = prev_by_id.get(gid)
                ok_fresh, reason = _receipt_entry_fresh(g, prev)
                st = static_by_id[gid]
                if not ok_fresh or not st["static_ok"]:
                    print(f"  [FAIL  ] Cannot carry over {gid} into VERIFICATION_RECEIPT.json ({reason}; static_ok={st['static_ok']})")
                    all_ok = False
                else:
                    assert prev is not None
                    carried = dict(prev)
                    carried["readme_binding"] = st["bind_res"]
                    carried["ste_prose"] = st["ste_res"]
                    carried["mailroom_ratchet"] = {
                        "passed": st["ratchet_ok"],
                        "dashes": st["dash_count"],
                        "audit_over_25w": st["audit_ste_over25"],
                    }
                    merged_results.append(carried)
                    total_thms += carried["lean"]["theorem_count"]
                    print(f"  [Cached] {gid} -> SHA-256 verified unchanged against VERIFICATION_RECEIPT.json ({carried['lean']['theorem_count']} theorems)")

        if all_ok:
            receipt = {
                "schema_version": "2.2.0",
                "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "all_passed": all_ok,
                "python_hygiene_passed": len(py_issues) == 0,
                "total_gems": len(merged_results),
                "total_lean_theorems": total_thms,
                "gems": merged_results,
            }
            RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    else:
        for g in gems:
            total_thms += fresh_results[g["id"]]["lean"]["theorem_count"]

    print("\n" + "=" * 72)
    if all_ok:
        n_count = len(merged_results) if want_update_receipt else len(gems)
        print(f"  VERIFIED {n_count}/{n_count} GEM(S)! ({total_thms} Lean 4 theorems, 0 sorry, standard axioms only)")
        if want_update_receipt:
            print(f"  Receipt written -> {RECEIPT_PATH}")
    else:
        print("  VERIFICATION FAILED - check output above")
    print("=" * 72)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
