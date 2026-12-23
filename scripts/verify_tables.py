#!/usr/bin/env python3
"""
Zero-float generator and cross-verifier for the summary tables of the Erdős Problem #616 paper.

Writes:
  results/erdos616_summary.json

Also prints exact LaTeX table rows so no numerical table entry is transcribed by hand.
"""
from __future__ import annotations

import json
from pathlib import Path


def L_j(r: int, k: int, j: int) -> int:
    return (j + 2) * r - (j * j + j - 1) * k - j - 1


def V_star(r: int, k: int) -> int:
    mx = 3 * r - 3
    for j in range(2, r + 1):
        val = L_j(r, k, j)
        if val > mx:
            mx = val
    return mx


def v1_exact(r: int) -> int:
    assert r >= 3
    return ((r + 2) ** 2) // 4


def v2_exact(r: int) -> int:
    assert r >= 3
    if r == 3:
        return 6
    return max(3 * r - 3, ((r + 5) ** 2) // 8 - 1)


def eht91_lower(r: int) -> int:
    best = 1
    for c in range(1, r + 1):
        if r >= 5 * c + 1 + (c - 1) // 3:
            best = c + 1
    return best


def eht91_upper(r: int) -> int:
    return (r + 4) // 5


def main() -> None:
    # Verify agreement between closed-form formulas and V_star(r, k)
    for r in range(3, 151):
        assert V_star(r, 1) == v1_exact(r), (r, V_star(r, 1), v1_exact(r))
        assert V_star(r, 2) == v2_exact(r), (r, V_star(r, 2), v2_exact(r))

    # Verify Lean 4 audited declaration count matches scripts/verify_axioms.lean
    repo_root = Path(__file__).resolve().parent.parent
    ax_lines = [
        ln.strip()
        for ln in (repo_root / "scripts" / "verify_axioms.lean").read_text(encoding="utf-8").splitlines()
        if ln.strip().startswith("#print axioms")
    ]
    audited_lean_declarations = len(ax_lines)
    assert audited_lean_declarations == 26, f"Expected 26 audited declarations, got {audited_lean_declarations}"

    # Table 1: phase thresholds for representative uniformities r
    sample_rs = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 25]
    v1_v2_table = []
    for r in sample_rs:
        v3 = V_star(r, 3)
        v1_v2_table.append(
            {
                "r": r,
                "three_r_minus_3": 3 * r - 3,
                "v1": v1_exact(r),
                "v2": v2_exact(r),
                "v3_star": v3,
                "v3_exact_by_thm": r >= 13,
            }
        )

    # Table 2: compact interval table for t(r) over 3 <= r <= 35
    intervals = [
        (3, 5, "t = 1"),
        (6, 10, "K_4^{(3)} + tails"),
        (11, 15, "K_7^{(5)} + tails"),
        (16, 20, "K_{10}^{(7)} + tails"),
        (21, 21, "K_{10}^{(7)} + tails"),
        (22, 25, "K_{13}^{(9)} + tails"),
        (26, 26, "K_{13}^{(9)} + tails"),
        (27, 30, "K_{16}^{(11)} + tails"),
        (31, 31, "K_{16}^{(11)} + tails"),
        (32, 35, "K_{19}^{(13)} + tails"),
    ]
    t_r_table = []
    for lo, hi, witness in intervals:
        lbs = {eht91_lower(r) for r in range(lo, hi + 1)}
        ubs = {eht91_upper(r) for r in range(lo, hi + 1)}
        assert len(lbs) == 1 and len(ubs) == 1, (lo, hi, lbs, ubs)
        lb = next(iter(lbs))
        ub = next(iter(ubs))
        t_r_table.append(
            {
                "r_lo": lo,
                "r_hi": hi,
                "label": str(lo) if lo == hi else f"{lo}--{hi}",
                "lower_bound": lb,
                "upper_bound": ub,
                "exact": lb == ub,
                "lower_witness": witness,
            }
        )

    # Also verify exact counts for open values in [3, 44]
    open_3_to_44 = [r for r in range(3, 45) if eht91_lower(r) < eht91_upper(r)]
    assert open_3_to_44 == [21, 26, 31, 36, 37, 41, 42], open_3_to_44

    # Verify cyclic difference sets for PG(2,2) and PG(2,3)
    for q, base in [(2, [0, 1, 3]), (3, [0, 1, 3, 9])]:
        n = q * q + q + 1
        diffs = [(a - b) % n for a in base for b in base if a != b]
        assert sorted(diffs) == list(range(1, n)), (q, diffs)

    summary = {
        "domain": "erdos_616_transversals_2026",
        "audited_lean_declarations": audited_lean_declarations,
        "v1_v2_table": v1_v2_table,
        "t_r_table": t_r_table,
        "open_values_3_to_44": open_3_to_44,
        "r21_sat_probe": {
            "p": 9,
            "m": 14,
            "d": 5,
            "k4_max_inter": 1,
            "status": "UNSAT",
            "iterations": 13,
            "elapsed_s": 8.84,
        },
    }

    out_path = repo_root / "results" / "erdos616_summary.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    print("\n--- Table 1 LaTeX rows ---")
    for row in v1_v2_table:
        mark = "" if row["v3_exact_by_thm"] else "\\textsuperscript{*}"
        print(
            f"${row['r']}$ & ${row['three_r_minus_3']}$ & ${row['v1']}$ & ${row['v2']}$ & "
            f"${row['v3_star']}${mark} \\\\"
        )
    print("\n--- Table 2 LaTeX rows ---")
    for row in t_r_table:
        val = f"${row['lower_bound']}$" if row["exact"] else f"$[{row['lower_bound']}, {row['upper_bound']}]$"
        ex = "Yes" if row["exact"] else "No"
        print(f"${row['label']}$ & {val} & {ex} & ${row['lower_witness']}$ \\\\")


if __name__ == "__main__":
    main()
