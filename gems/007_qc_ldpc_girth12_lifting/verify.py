#!/usr/bin/env python3
"""Zero-Dependency Standalone Verifier for PRF-007: Regular (3, L) Girth-12 QC-LDPC Records (L = 4..36).

Requires ONLY Python 3.9+ standard library (`argparse`, `collections`, `datetime`, `hashlib`,
`json`, `pathlib`, `re`, `sys`, `time`).

Verification suite:
  1. Validates `records_girth12_L4_to_L36.json` schema, canonical shift ranges [0, N - 1],
     Moore bound M(L) = 4*L^2 - 6*L + 3, Moore ratios, and exact Table III / Tanner deltas.
  2. Verifies exact girth == 12 on all 30/30 explicit new/improved/beyond-Table-III shift
     matrices (L = 6..36, excluding L = 8) and all 3/3 reference optimality witnesses
     (L = 4, 5, 8) using exact bipartite Tanner graph BFS over all L shift-0 variable roots.
  3. Cross-checks full all-vertex bipartite BFS (all (L + 3) * N vertices, no shift-invariance
     shortcut) on L = 4 (N = 73), L = 5 (N = 151), and L = 6 (N = 247).
  4. Cross-checks all 33/33 shift matrices against the exact Lean 4 certificate constants in
     `QCLDPCGirth12.lean` (`row1`, `m`, `N`, `L`, and Eisenstein identity `row2[c] = m*row1[c] mod N`).
  5. Runs adversarial negative controls (fail-closed):
       - 33/33 duplicated-column corruptions must return exact girth == 4
       - 1/1 out-of-range negative shift control must be rejected
       - 1/1 single-entry +1 mutation control on (3, 6) N = 247 must return girth < 12
       - 1/1 modulus-reduction N - 1 control on (3, 6) N = 246 must return girth < 12
  6. By default, runs `verify_gh28.py` (Chevalley 3D4(2) construction & Z_13 quotient) and
     verifies `MANIFEST.sha256` SHA-256 checksums. Optional flags:
       --skip-gh28       Skip `verify_gh28.py`
       --skip-manifest   Skip `MANIFEST.sha256` verification
       --write-receipt   Write `VERIFICATION_RECEIPT.json` alongside this script
"""

from __future__ import annotations

import argparse
from collections import deque
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys
import time
from typing import Any


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_shift_matrix_valid(L: int, N: int, row0: list[int], row1: list[int], row2: list[int]) -> tuple[bool, str]:
    if L < 4 or N < 4 * L * L - 6 * L + 3:
        return False, f"Invalid (L={L}, N={N}): below Moore bound"
    if len(row0) != L or len(row1) != L or len(row2) != L:
        return False, f"Row length mismatch at L={L}"
    for rname, row in (("row0", row0), ("row1", row1), ("row2", row2)):
        for x in row:
            if not isinstance(x, int) or isinstance(x, bool):
                return False, f"Non-integer shift in {rname} at L={L}"
            if x < 0 or x >= N:
                return False, f"Out-of-range shift {x} in {rname} for N={N}"
    if any(x != 0 for x in row0):
        return False, f"Non-canonical row0 at L={L}: expected all zeros"
    return True, "OK"


def _bfs_from_root(
    root: int,
    max_expand_depth: int,
    L: int,
    N: int,
    nv: int,
    p0: list[int],
    p1: list[int],
    p2: list[int],
    stamp: list[int],
    dist: list[int],
    par: list[int],
    gen: int,
    best: int,
) -> int:
    stamp[root] = gen
    dist[root] = 0
    par[root] = -1
    q = deque([root])
    n2 = nv + N
    n3 = nv + 2 * N

    while q:
        u = q.popleft()
        du = dist[u]
        if du > max_expand_depth or 2 * du >= best:
            continue
        nd = du + 1
        pu = par[u]
        if u < nv:
            c = u // N
            s = u - c * N
            # Row 0 (shift 0), Row 1, Row 2
            s0 = s + p0[c]
            if s0 >= N:
                s0 -= N
            s1 = s + p1[c]
            if s1 >= N:
                s1 -= N
            s2 = s + p2[c]
            if s2 >= N:
                s2 -= N
            for v in (nv + s0, n2 + s1, n3 + s2):
                if v == pu:
                    continue
                if stamp[v] == gen:
                    cand = nd + dist[v]
                    if cand < best:
                        best = cand
                        if best <= 4:
                            return 4
                else:
                    stamp[v] = gen
                    dist[v] = nd
                    par[v] = u
                    if nd <= max_expand_depth and 2 * nd < best:
                        q.append(v)
        else:
            off = u - nv
            if off < N:
                s = off
                pr = p0
            elif off < 2 * N:
                s = off - N
                pr = p1
            else:
                s = off - 2 * N
                pr = p2
            base = 0
            for c in range(L):
                t = s - pr[c]
                if t < 0:
                    t += N
                v = base + t
                base += N
                if v == pu:
                    continue
                if stamp[v] == gen:
                    cand = nd + dist[v]
                    if cand < best:
                        best = cand
                        if best <= 4:
                            return 4
                else:
                    stamp[v] = gen
                    dist[v] = nd
                    par[v] = u
                    if nd <= max_expand_depth and 2 * nd < best:
                        q.append(v)
    return best


def verify_girth_tanner_bfs(
    L: int,
    N: int,
    row0: list[int],
    row1: list[int],
    row2: list[int],
    full_all_vertices: bool = False,
) -> int:
    """Compute exact girth capped at 14 for a 3 x L QC-LDPC Tanner graph lifted by Z_N.

    Every even cycle of length 2k <= 10 in a bipartite graph contains a variable node,
    and by Z_N shift automorphism a shift copy passes through a shift-0 variable node
    (c, 0). Expanding BFS up to depth 4 (discovering depth-5 antipodal vertices) from
    every shift-0 variable root (c, 0) detects every cycle of length 4, 6, 8, or 10.
    If no cycle <= 10 exists (proving g >= 12), a second pass expands depth 5 to witness
    exact girth 12 (or confirm g >= 14). Setting `full_all_vertices=True` scans every
    vertex in the (L + 3) * N bipartite graph without using shift invariance.
    """
    nv = L * N
    tot = nv + 3 * N
    stamp = [0] * tot
    dist = [0] * tot
    par = [0] * tot
    gen = 0
    best = 14

    if full_all_vertices:
        for root in range(tot):
            gen += 1
            best = _bfs_from_root(root, 5, L, N, nv, row0, row1, row2, stamp, dist, par, gen, best)
            if best <= 4:
                return 4
        return best

    # Pass 1: exact girth <= 10 detection over all L shift-0 variable roots (depth <= 4 expansion).
    var_roots = [c * N for c in range(L)]
    for root in var_roots:
        gen += 1
        best = _bfs_from_root(root, 4, L, N, nv, row0, row1, row2, stamp, dist, par, gen, best)
        if best <= 4:
            return 4

    if best < 12:
        return best

    # Pass 2: g >= 12 is already proved; expand depth 5 to certify a 12-cycle witness.
    for root in var_roots:
        gen += 1
        best = _bfs_from_root(root, 5, L, N, nv, row0, row1, row2, stamp, dist, par, gen, best)
        if best <= 12:
            return best
    return best


def verify_lean_crosscheck(bundle_dir: Path, by_L: dict[int, dict[str, Any]]) -> int:
    """Verify every (L, N, row1, row2) in JSON matches the Lean 4 certificate constants."""
    lean_path = bundle_dir / "QCLDPCGirth12.lean"
    if not lean_path.is_file():
        return 0
    text = lean_path.read_text(encoding="utf-8")

    # Parse all `def cert_L<L>_N<N> : EisensteinCert where` blocks
    cert_pat = re.compile(
        r"def cert_L(\d+)_N(\d+) : EisensteinCert where\n"
        r"  N := (\d+)\n"
        r"  L := (\d+)\n"
        r"  m := (\d+)\n"
        r"  row1 := \[([^\]]+)\]",
        re.M,
    )
    found: dict[int, tuple[int, int, list[int]]] = {}
    for m_obj in cert_pat.finditer(text):
        L_name, N_name, N_val, L_val, m_val, r1_str = m_obj.groups()
        L_i, N_i, m_i = int(L_val), int(N_val), int(m_val)
        assert int(L_name) == L_i and int(N_name) == N_i
        row1 = [int(tok.strip()) for tok in r1_str.split(",") if tok.strip()]
        found[L_i] = (N_i, m_i, row1)

    # Also parse L = 35 column-deletion witness (`def row1_L35_N139503` + theorem header `m`)
    m35_row = re.search(r"def row1_L35_N(\d+) : List Nat := \[([^\]]+)\]", text)
    m35_thm = re.search(r"theorem exact_girth12_L35_N(\d+) :\s*\n\s*ExactGirth12 (\d+) 35 \(eisensteinP \2 35 (\d+)", text)
    assert m35_row and m35_thm, "Missing L=35 column-deletion Lean witness in QCLDPCGirth12.lean"
    N35 = int(m35_row.group(1))
    assert int(m35_thm.group(1)) == N35 and int(m35_thm.group(2)) == N35
    m35 = int(m35_thm.group(3))
    row1_35 = [int(tok.strip()) for tok in m35_row.group(2).split(",") if tok.strip()]
    found[35] = (N35, m35, row1_35)

    assert sorted(found.keys()) == list(range(4, 37)), f"Lean certs incomplete: {sorted(found.keys())}"
    for L in range(4, 37):
        rec = by_L[L]
        N_lean, m_lean, r1_lean = found[L]
        assert N_lean == int(rec["N"]), f"Lean/JSON N mismatch at L={L}"
        assert r1_lean == rec["row1"], f"Lean/JSON row1 mismatch at L={L}"
        assert (m_lean * m_lean + 1) % N_lean == m_lean % N_lean, f"Eisenstein root check failed at L={L}"
        r2_from_lean = [(m_lean * x) % N_lean for x in r1_lean]
        assert r2_from_lean == rec["row2"], f"Lean/JSON row2 mismatch at L={L}"
    return len(found)


def verify_manifest(bundle_dir: Path) -> tuple[int, list[str]]:
    manifest_path = bundle_dir / "MANIFEST.sha256"
    if not manifest_path.is_file():
        return 0, ["MANIFEST.sha256 missing"]
    checked = 0
    errors: list[str] = []
    for raw in manifest_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            errors.append(f"Malformed manifest line: {line}")
            continue
        expected_sha, rel_name = parts
        target = bundle_dir / rel_name
        if not target.is_file():
            errors.append(f"Missing file in manifest: {rel_name}")
            continue
        actual_sha = sha256_file(target)
        if actual_sha != expected_sha:
            errors.append(f"SHA-256 mismatch on {rel_name}: expected {expected_sha}, got {actual_sha}")
        checked += 1
    return checked, errors


def check_metadata_arithmetic(entry: dict[str, Any]) -> None:
    L = int(entry["L"])
    N = int(entry["N"])
    M = 4 * L * L - 6 * L + 3
    if entry["moore_bound"] != M:
        raise ValueError(f"Moore bound mismatch at L={L}: {entry['moore_bound']} != {M}")
    if entry["moore_ratio"] != round(N / M, 4):
        raise ValueError(f"Moore ratio mismatch at L={L}: {entry['moore_ratio']} != {round(N / M, 4)}")
    tb = entry.get("table_iii_2022_N")
    if tb is not None and "gain_vs_table_iii" in entry:
        if entry["gain_vs_table_iii"] != N - tb:
            raise ValueError(f"Table III delta mismatch at L={L}")
        if entry["gain_vs_table_iii_pct"] != round(100.0 * (N - tb) / tb, 2):
            raise ValueError(f"Table III pct mismatch at L={L}")
    tp = entry.get("tanner_prime_N")
    if tp is not None:
        if entry["gain_vs_tanner_prime"] != N - tp:
            raise ValueError(f"Tanner prime delta mismatch at L={L}")
        if entry["gain_vs_tanner_prime_pct"] != round(100.0 * (N - tp) / tp, 2):
            raise ValueError(f"Tanner prime pct mismatch at L={L}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify PRF-007 QC-LDPC girth-12 records.")
    parser.add_argument("--data", type=Path, default=Path(__file__).resolve().parent / "records_girth12_L4_to_L36.json")
    parser.add_argument("--check-manifest", action="store_true", help="Verify MANIFEST.sha256 (enabled by default).")
    parser.add_argument("--skip-manifest", action="store_true", help="Skip MANIFEST.sha256 verification.")
    parser.add_argument("--include-gh28", action="store_true", help="Run verify_gh28.py (enabled by default).")
    parser.add_argument("--skip-gh28", action="store_true", help="Skip verify_gh28.py.")
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    run_manifest = not args.skip_manifest
    run_gh28 = not args.skip_gh28

    bundle_dir = Path(__file__).resolve().parent
    data_path = args.data.resolve()
    data_sha = sha256_file(data_path)
    payload = json.loads(data_path.read_text(encoding="utf-8"))

    records = payload["records"]
    opt_witnesses = payload["optimality_witnesses"]
    assert len(records) == 30, f"Expected 30 records, got {len(records)}"
    assert len(opt_witnesses) == 3, f"Expected 3 reference optima witnesses, got {len(opt_witnesses)}"

    all_L = sorted([int(r["L"]) for r in records] + [int(w["L"]) for w in opt_witnesses])
    assert all_L == list(range(4, 37)), f"Expected contiguous L=4..36, got {all_L}"

    t0 = time.perf_counter()
    print("=" * 78)
    print("  PRF-007: REGULAR (3, L) GIRTH-12 QC-LDPC STANDALONE VERIFIER (L = 4..36)")
    print("=" * 78)
    print(f"  Archive: {data_path.name} | SHA-256: {data_sha}")

    dup_neg_ok = 0
    for label, entries in (("REC", records), ("OPT", opt_witnesses)):
        for rec in entries:
            L = int(rec["L"])
            N = int(rec["N"])
            row0, row1, row2 = rec["row0"], rec["row1"], rec["row2"]
            ok, msg = check_shift_matrix_valid(L, N, row0, row1, row2)
            assert ok, f"Invalid matrix {label} L={L}: {msg}"
            check_metadata_arithmetic(rec)

            g = verify_girth_tanner_bfs(L, N, row0, row1, row2, full_all_vertices=False)
            assert g == 12, f"FAIL on {label} (3,{L}) N={N}: expected girth 12, got {g}"

            r1_bad = list(row1)
            r2_bad = list(row2)
            r1_bad[1] = r1_bad[0]
            r2_bad[1] = r2_bad[0]
            g_bad = verify_girth_tanner_bfs(L, N, row0, r1_bad, r2_bad, full_all_vertices=False)
            assert g_bad == 4, f"Negative control failed on {label} (3,{L}): got {g_bad}"
            dup_neg_ok += 1

            tb = rec.get("table_iii_2022_N")
            if label == "OPT":
                ref_s = f"OPT ref ({rec['optimality_scope']})"
            elif tb is not None:
                ref_s = f"< {tb} (gain {N - tb:+d}, {100.0 * (N - tb) / tb:+.1f}%)"
            else:
                ref_s = "(open/beyond Table III)"
            print(
                f"  [{label}] (3,{L:2d}) N={N:6d} M={rec['moore_bound']:4d} "
                f"rho={rec['moore_ratio']:5.2f} | g={g} neg={g_bad} | {ref_s}"
            )

    # Full all-vertex BFS cross-check (no shift-invariance shortcut) on L = 4, 5, 6.
    by_L = {int(x["L"]): x for x in records + opt_witnesses}
    full_bfs_checked = 0
    for L_chk in (4, 5, 6):
        rec = by_L[L_chk]
        g_full = verify_girth_tanner_bfs(
            L_chk, int(rec["N"]), rec["row0"], rec["row1"], rec["row2"], full_all_vertices=True
        )
        assert g_full == 12, f"Full all-vertex BFS mismatch at L={L_chk}: got {g_full}"
        full_bfs_checked += 1

    # Cross-check JSON archive against Lean 4 certificate constants.
    lean_checked = verify_lean_crosscheck(bundle_dir, by_L)

    # Additional fail-closed negative controls.
    extra_neg_ok = 0
    r6 = by_L[6]
    bad_range_ok, _ = check_shift_matrix_valid(
        6, int(r6["N"]), r6["row0"], [-1] + list(r6["row1"][1:]), r6["row2"]
    )
    assert not bad_range_ok, "Out-of-range shift control was not rejected"
    extra_neg_ok += 1

    r1_mut = list(r6["row1"])
    r1_mut[2] = (r1_mut[2] + 1) % int(r6["N"])
    g_mut = verify_girth_tanner_bfs(6, int(r6["N"]), r6["row0"], r1_mut, r6["row2"])
    assert g_mut < 12, f"Single-entry mutation control failed: got girth {g_mut}"
    extra_neg_ok += 1

    N_red = int(r6["N"]) - 1
    g_red = verify_girth_tanner_bfs(
        6, N_red, [0] * 6, [x % N_red for x in r6["row1"]], [x % N_red for x in r6["row2"]]
    )
    assert g_red < 12, f"Modulus-reduction control failed: got girth {g_red}"
    extra_neg_ok += 1

    dt_ldpc = time.perf_counter() - t0
    print("-" * 78)
    print(
        f"  VERIFIED {len(records)}/{len(records)} EXPLICIT RECORDS + "
        f"{len(opt_witnesses)}/{len(opt_witnesses)} OPTIMA WITNESSES "
        f"(33/33 consecutive L=4..36, exact girth=12, 0 discrepancies) in {dt_ldpc:.2f}s"
    )
    print(f"  Full all-vertex BFS cross-check (L=4,5,6): {full_bfs_checked}/3 PASS")
    if lean_checked:
        print(f"  Lean 4 QCLDPCGirth12.lean matrix cross-check: {lean_checked}/33 PASS")
    print(f"  Negative controls: {dup_neg_ok}/33 duplicated-col (g=4), {extra_neg_ok}/3 extra corruptions rejected (g<12 / range error)")

    gh28_receipt: dict[str, Any] | None = None
    if run_gh28:
        sys.path.insert(0, str(bundle_dir))
        import verify_gh28  # type: ignore

        print("-" * 78)
        gh28_receipt = verify_gh28.run_verification()

    manifest_checked = 0
    if run_manifest:
        manifest_checked, m_errs = verify_manifest(bundle_dir)
        if m_errs:
            for e in m_errs:
                print(f"  MANIFEST ERROR: {e}")
            return 1
        print(f"  MANIFEST.sha256 verified: {manifest_checked}/{manifest_checked} files OK")

    if args.write_receipt:
        receipt = {
            "schema_version": "1.0.0",
            "id": "PRF-007",
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "python_version": sys.version.split()[0],
            "all_passed": True,
            "verifier_script": "verify.py",
            "verifier_sha256": sha256_file(Path(__file__).resolve()),
            "archive_file": data_path.name,
            "archive_sha256": data_sha,
            "records_verified": len(records),
            "opt_witnesses_verified": len(opt_witnesses),
            "consecutive_rows_verified": "L=4..36 (33/33)",
            "full_all_vertex_bfs_crosschecks": full_bfs_checked,
            "lean_matrix_crosschecks": lean_checked,
            "duplicated_col_negative_controls_passed": dup_neg_ok,
            "extra_negative_controls_passed": extra_neg_ok,
            "ldpc_elapsed_s": round(dt_ldpc, 2),
            "gh28_verification": gh28_receipt,
            "manifest_files_checked": manifest_checked if run_manifest else None,
        }
        rpath = bundle_dir / "VERIFICATION_RECEIPT.json"
        rpath.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"  Receipt written -> {rpath.name}")

    print("=" * 78)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
