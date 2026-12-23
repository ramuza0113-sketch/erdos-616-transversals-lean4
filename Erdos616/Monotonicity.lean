module

public import Erdos616.Basic

@[expose] public section

namespace Erdos616

/-- Step-monotonicity via private-vertex lift: adjoining a distinct fresh vertex to every edge
raises uniformity from `r` to `r + 1` and increases the minimum union of any non-concurrent
subfamily by at least `4` (since by 3-Helly every non-concurrent subfamily has at least `4` edges). -/
theorem localTransversalBound_step_four {r v : ℕ} (hr : 3 ≤ r) (hv : 3 * r - 3 ≤ v) :
    localTransversalBound r v 1 ≤ localTransversalBound (r + 1) (v + 4) 1 := by
  refine le_iInf₂ fun b hb ↦ iInf₂_le b fun n H hu hl ↦ ?_
  classical
  let eList := H.toList
  have hnodup : eList.Nodup := Finset.nodup_toList H
  have hmem_eList : ∀ e, e ∈ eList ↔ e ∈ H := fun _ ↦ Finset.mem_toList
  let m := eList.length
  let N := n + m
  let inlEmb : Fin n ↪ Fin N := Fin.castLEEmb (Nat.le_add_right n m)
  let auxV (i : Fin m) : Fin N := ⟨n + i.val, Nat.add_lt_add_left i.isLt n⟩
  let liftIdx (i : Fin m) : Finset (Fin N) :=
    insert (auxV i) ((eList.get i).map inlEmb)
  let H' : Finset (Finset (Fin N)) := Finset.univ.image liftIdx
  have haux_not_inl : ∀ (i : Fin m) (e : Finset (Fin n)), auxV i ∉ e.map inlEmb := by
    intro i e hmem
    rcases Finset.mem_map.mp hmem with ⟨x, _, hx⟩
    have hvx : x.val = n + i.val := by
      simpa [inlEmb, auxV] using congrArg Fin.val hx
    have := x.isLt
    omega
  have haux_inj : Function.Injective auxV := by
    intro i j hij
    apply Fin.ext
    have : n + i.val = n + j.val := congrArg Fin.val hij
    omega
  have hu' : IsUniform H' (r + 1) := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨i, _, rfl⟩
    simp only [liftIdx]
    rw [Finset.card_insert_of_notMem (haux_not_inl i (eList.get i)), Finset.card_map]
    have hi : eList.get i ∈ H := (hmem_eList _).mp (List.get_mem eList i)
    rw [hu _ hi]
  have hl' : LocallyBounded H' (v + 4) 1 := by
    rw [locallyBounded_one_iff]
    intro E' hE'H' hne' hcard'
    let idxs : Finset (Fin m) := Finset.univ.filter fun i ↦ liftIdx i ∈ E'
    have hE'_eq : E' = idxs.image liftIdx := by
      ext e'
      simp only [Finset.mem_image, idxs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he'
        rcases Finset.mem_image.mp (hE'H' he') with ⟨i, _, rfl⟩
        exact ⟨i, he', rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    let E : Finset (Finset (Fin n)) := idxs.image fun i ↦ eList.get i
    have hEH : E ⊆ H := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact (hmem_eList _).mp (List.get_mem eList i)
    have hne : E.Nonempty := by
      obtain ⟨e', he'⟩ := hne'
      rw [hE'_eq] at he'
      rcases Finset.mem_image.mp he' with ⟨i, hi, rfl⟩
      exact ⟨eList.get i, Finset.mem_image_of_mem _ hi⟩
    have hE_card_eq : E.card = idxs.card := by
      refine Finset.card_image_of_injOn fun i _ j _ hij ↦ ?_
      exact List.nodup_iff_injective_get.mp hnodup hij
    have h_union_eq : (E'.biUnion id).card = (E.biUnion id).card + idxs.card := by
      let oldPart : Finset (Fin N) := (E.biUnion id).map inlEmb
      let newPart : Finset (Fin N) := idxs.image auxV
      have hpart : E'.biUnion id = oldPart ∪ newPart := by
        ext x
        simp only [Finset.mem_biUnion, id_eq, hE'_eq, Finset.mem_image, Finset.mem_union,
          oldPart, newPart, Finset.mem_map, E]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
          simp only [liftIdx, Finset.mem_insert, Finset.mem_map] at hx
          rcases hx with rfl | ⟨y, hy, rfl⟩
          · exact Or.inr ⟨i, hi, rfl⟩
          · exact Or.inl ⟨y, ⟨eList.get i, ⟨i, hi, rfl⟩, hy⟩, rfl⟩
        · rintro (⟨y, ⟨_, ⟨i, hi, rfl⟩, hy⟩, rfl⟩ | ⟨i, hi, rfl⟩)
          · refine ⟨liftIdx i, ⟨i, hi, rfl⟩, ?_⟩
            exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hy)
          · exact ⟨liftIdx i, ⟨i, hi, rfl⟩, Finset.mem_insert_self _ _⟩
      have hdisj : Disjoint oldPart newPart := by
        refine Finset.disjoint_left.mpr fun x hxo hxn ↦ ?_
        rcases Finset.mem_map.mp hxo with ⟨y, _, rfl⟩
        rcases Finset.mem_image.mp hxn with ⟨i, _, hi⟩
        have hvx : n + i.val = y.val := by
          simpa [inlEmb, auxV] using congrArg Fin.val hi
        have := y.isLt
        omega
      rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map,
        Finset.card_image_of_injective _ haux_inj]
    have hconc_of_le3 : E.card ≤ 3 → ∃ x : Fin n, ∀ e ∈ E, x ∈ e := by
      intro hE_le3
      have hE_pos : 1 ≤ E.card := Finset.card_pos.mpr hne
      have hcases : E.card = 1 ∨ E.card = 2 ∨ E.card = 3 := by omega
      rcases hcases with h1 | h2 | h3
      · obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp h1
        have hcard1 : e₁.card = r := hu e₁ (hEH (by rw [he₁]; simp))
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e₁.card)
        exact ⟨x, fun e he ↦ by rw [he₁, Finset.mem_singleton] at he; exact he ▸ hx⟩
      · obtain ⟨e₁, e₂, _, he12⟩ := Finset.card_eq_two.mp h2
        obtain ⟨x, hx⟩ := pairwise_inter_nonempty hu hl (by omega)
          (hEH (show e₁ ∈ E by rw [he12]; simp)) (hEH (show e₂ ∈ E by rw [he12]; simp))
        refine ⟨x, fun e he ↦ ?_⟩
        rw [he12] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact (Finset.mem_inter.mp hx).1
        · exact (Finset.mem_inter.mp hx).2
      · obtain ⟨e₁, e₂, e₃, _, _, _, he123⟩ := Finset.card_eq_three.mp h3
        obtain ⟨x, hx1, hx2, hx3⟩ := three_helly hr hu hl hv
          (hEH (show e₁ ∈ E by rw [he123]; simp))
          (hEH (show e₂ ∈ E by rw [he123]; simp))
          (hEH (show e₃ ∈ E by rw [he123]; simp))
        refine ⟨x, fun e he ↦ ?_⟩
        rw [he123] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
    have hconc : ∃ x : Fin n, ∀ e ∈ E, x ∈ e := by
      by_cases hE_ge4 : 4 ≤ E.card
      · have hE_union_le : (E.biUnion id).card ≤ v := by
          rw [h_union_eq] at hcard'; omega
        exact (locallyBounded_one_iff H v).mp hl E hEH hne hE_union_le
      · exact hconc_of_le3 (by omega)
    obtain ⟨x, hx⟩ := hconc
    refine ⟨inlEmb x, fun e' he' ↦ ?_⟩
    rw [hE'_eq] at he'
    rcases Finset.mem_image.mp he' with ⟨i, hi, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (hx _ (Finset.mem_image_of_mem _ hi)))
  obtain ⟨S', hS'b, hS'hit⟩ := hb N H' hu' hl'
  have hpick : ∀ i : Fin m, ∃ y : Fin n, y ∈ eList.get i := fun i ↦
    Finset.card_pos.mp (by
      have := hu (eList.get i) ((hmem_eList _).mp (List.get_mem eList i))
      omega)
  choose pickEdge hpick_mem using hpick
  let proj : Fin N → Fin n := fun x ↦
    if hx : x.val < n then ⟨x.val, hx⟩
    else pickEdge ⟨x.val - n, by omega⟩
  refine ⟨S'.image proj, Finset.card_image_le.trans hS'b, fun e heH ↦ ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hmem_eList e).mpr heH)
  have he'_mem : liftIdx i ∈ H' := Finset.mem_image_of_mem liftIdx (Finset.mem_univ i)
  obtain ⟨x, hxS', hxe'⟩ := hS'hit (liftIdx i) he'_mem
  refine ⟨proj x, Finset.mem_image_of_mem proj hxS', ?_⟩
  simp only [liftIdx, Finset.mem_insert, Finset.mem_map] at hxe'
  rcases hxe' with rfl | ⟨y, hy, rfl⟩
  · have hge : ¬ (auxV i).val < n := by dsimp [auxV]; omega
    have hidx : (⟨(auxV i).val - n, by dsimp [auxV]; omega⟩ : Fin m) = i :=
      Fin.ext (by dsimp [auxV]; omega)
    have hdef : proj (auxV i) = pickEdge i := by
      simp only [proj, hge, ↓reduceDIte, hidx]
    rw [hdef, ← hi]
    exact hpick_mem i
  · have hlt : (inlEmb y).val < n := by simp [inlEmb]
    have hdef : proj (inlEmb y) = y := by
      simp only [proj, hlt, ↓reduceDIte]
      exact Fin.ext (by simp [inlEmb])
    rw [hdef, ← hi]
    exact hy

/-- Monotonicity of the Erdős Problem #616 function: `t(r) ≤ t(r + 1)` for all `r ≥ 3`. -/
theorem erdos616_mono {r : ℕ} (hr : 3 ≤ r) : t r ≤ t (r + 1) := by
  unfold t
  have h1 := localTransversalBound_step_four (r := r) (v := 3 * r - 3) hr le_rfl
  have h2 := localTransversalBound_anti_v (r := r + 1) (a := 1)
    (v₁ := 3 * (r + 1) - 3) (v₂ := 3 * r - 3 + 4) (by omega)
  exact h1.trans h2

/-- Multi-step monotonicity: `t(r₁) ≤ t(r₂)` for all `3 ≤ r₁ ≤ r₂`. -/
theorem erdos616_mono_le {r₁ r₂ : ℕ} (hr₁ : 3 ≤ r₁) (h : r₁ ≤ r₂) : t r₁ ≤ t r₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (erdos616_mono (hr₁.trans hm))

end Erdos616
