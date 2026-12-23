# Erdős Problem 616: Phase Thresholds and Monotonicity for Local Transversals in Uniform Hypergraphs (Lean 4 Formalization)

[![Zenodo Preprint](https://img.shields.io/badge/Zenodo%20Preprint-10.5281%2Fzenodo.25547820-blue)](https://doi.org/10.5281/zenodo.25547820)
[![Zenodo Software](https://img.shields.io/badge/Zenodo%20Software-10.5281%2Fzenodo.25547808-blue)](https://doi.org/10.5281/zenodo.25547808)

Pure-kernel **Lean 4 (`v4.36.0` + Mathlib `v4.36.0`)** formalization and accompanying LaTeX manuscript (*"Phase thresholds and monotonicity for local transversals in uniform hypergraphs"*) for **Erdős Problem 616** ([erdosproblems.com/616](https://www.erdosproblems.com/616)), originally introduced by Erdős, Hajnal, and Tuza (`[EHT91]`, *J. Combin. Theory Ser. A* 58 (1991), 78–84).

## Main Formalized Results (`26` audited declarations, `0 sorry`, `0 native_decide`, `0 custom axioms`)

For integers `r ≥ 1` and `v ≥ 0`, let `h(r, v) := localTransversalBound r v 1` denote the least `b` (or `⊤`) such that every finite `r`-uniform hypergraph whose induced subhypergraphs on at most `v` vertices admit a `1`-transversal has a global transversal of size at most `b`, and let `t(r) := h(r, 3 * r - 3)`.

1. **Preliminaries & Monotonicity (`Erdos616/Basic.lean`, `Erdos616/Monotonicity.lean`)**
   - `localTransversalBound_eq_top_of_lt_two_mul`: `h(r, v) = ⊤` for `r ≥ 1` and `v < 2 * r`.
   - `pairwise_inter_nonempty`, `three_helly`, `inter_card_gt_of_no_transversal`: pairwise intersection, three-Helly lemma for `r ≥ 3, v ≥ 3 * r - 3`, and intersection lower bound `|e₁ ∩ e₂| ≥ k + 1`.
   - `localTransversalBound_step_four`: private-vertex lift proving `h(r, v) ≤ h(r + 1, v + 4)` for `r ≥ 3, v ≥ 3 * r - 3`.
   - `erdos616_mono`, `erdos616_mono_le`: `t(r) ≤ t(r + 1)` for all `r ≥ 3`.

2. **Exact Helly Threshold & Projective-Plane Cliffs (`Erdos616/PhaseThresholds.lean`)**
   - `helly_threshold_iff`: `h(r, v) = 1 ↔ (r + 2)^2 / 4 ≤ v` for all `r ≥ 3`.
   - `three_le_localTransversalBound_three_mul_sub_four`: `3 ≤ h(r, 3 * r - 4)` for all `r ≥ 3` (via Fano plane `PG(2, 2)`).
   - `four_le_localTransversalBound_three_mul_sub_four`: `4 ≤ h(r, 3 * r - 4)` for all `r ≥ 4` (via `PG(2, 3)`).

3. **Exact Two-Parameter Phase Thresholds (`Erdos616/PhaseThresholds.lean`, `Erdos616/BoundsAndExactValues.lean`)**
   - `localTransversalBound_le_of_master`: general upper bound `h(r, v) ≤ k` whenever `v ≥ 3 * r - 3` and `(j + 2) * r ≤ (j^2 + j - 1) * k + v + j + 1` for all `j ≥ 2`.
   - `complete_core_lower_bound`, `general_complete_core_lower_bound`: matching disjoint-tail complete-core lower bounds.
   - `exact_phase_threshold_iff`: unconditional exact threshold for all `k ≥ 1` and `r ≥ max(3, 2 * k^2 - 2 * k + 1)`.
   - `two_transversal_threshold_iff`: `h(r, v) ≤ 2 ↔ max(3 * r - 3, (r + 5)^2 / 8 - 1) ≤ v` for all `r ≥ 4`.

4. **Specialization to Erdős Problem 616 (`Erdos616/BoundsAndExactValues.lean`)**
   - `eht91_lower_bound`, `eht91_upper_bound`: `[EHT91]` bounds for all `r ≥ 3`.
   - `t_eq_one` through `t_eq_five`, `t_21_bounds`: exact values for all `r ∈ [3, 25] \ {21}` and `4 ≤ t(21) ≤ 5`.
   - `core_uniformity_ge_two_mul_add_one`: complement-uniformity lower bound `m - d ≥ 2 * k + 1`.

## Verification Commands

```bash
lake build
lake env lean scripts/verify_axioms.lean
python scripts/verify_tables.py
```

Every audited declaration depends exclusively on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` occurrences of `sorryAx` or `Lean.ofReduceBool` (`native_decide`).
