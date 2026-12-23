module

public import Erdos616.Basic

@[expose] public section

namespace Erdos616

/-- Disjoint-tail core uniformity lower bound:
if a family `C` of `d`-subsets of `Fin m` covers every `k`-subset of `Fin m` (with `d + k ≤ m`)
and contains no three sets whose union is `Fin m`, then `2 * k + 1 ≤ m - d`. -/
theorem core_uniformity_ge_two_mul_add_one {m d k : ℕ}
    (C : Finset (Finset (Fin m)))
    (hunif : ∀ c ∈ C, c.card = d)
    (hcover : ∀ T : Finset (Fin m), T.card = k → ∃ c ∈ C, T ⊆ c)
    (hno3 : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ c₃ ∈ C, c₁ ∪ c₂ ∪ c₃ ≠ Finset.univ)
    (hdm : d + k ≤ m) :
    2 * k + 1 ≤ m - d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T₀, _, hT₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
    (n := k) (by simp; omega)
  obtain ⟨c₁, hc₁, _⟩ := hcover T₀ hT₀
  have hrem1 : k ≤ (Finset.univ \ c₁).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ c₁), Finset.card_univ, Fintype.card_fin,
      hunif c₁ hc₁]
    omega
  obtain ⟨T₁, hT₁sub, hT₁card⟩ := Finset.exists_subset_card_eq hrem1
  obtain ⟨c₂, hc₂, hT₁c₂⟩ := hcover T₁ hT₁card
  have hrem2_le : (Finset.univ \ (c₁ ∪ c₂)).card ≤ k := by
    have hdisj : Disjoint c₁ T₁ :=
      Finset.disjoint_left.mpr fun x hx1 hxT ↦ (Finset.mem_sdiff.mp (hT₁sub hxT)).2 hx1
    have hsub : c₁ ∪ T₁ ⊆ c₁ ∪ c₂ := Finset.union_subset_union_right hT₁c₂
    have hge : d + k ≤ (c₁ ∪ c₂).card := by
      calc d + k = c₁.card + T₁.card := by rw [hunif c₁ hc₁, hT₁card]
        _ = (c₁ ∪ T₁).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (c₁ ∪ c₂).card := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let R := Finset.univ \ (c₁ ∪ c₂)
  have hk_le_m : k ≤ Fintype.card (Fin m) := by simp; omega
  obtain ⟨T₂, hRT₂, hT₂card⟩ := Finset.exists_superset_card_eq hrem2_le hk_le_m
  obtain ⟨c₃, hc₃, hT₂c₃⟩ := hcover T₂ hT₂card
  refine hno3 c₁ hc₁ c₂ hc₂ c₃ hc₃ ?_
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases h12 : x ∈ c₁ ∪ c₂
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
  · exact Or.inr (hT₂c₃ (hRT₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h12⟩)))

/-- General complete-core lower bound with disjoint tails:
given `k ≥ 1`, `1 ≤ p ≤ r`, and `v`, if every `s ≥ 2` and `u ≤ p + k` satisfying
`s * p ≤ (s - 1) * u` obeys `v + 1 ≤ u + s * (r - p)`, then `K_{p+k}^{(p)}` plus disjoint
`(r - p)`-tails certifies `k + 1 ≤ localTransversalBound r v 1`. -/
theorem complete_core_lower_bound {r v k p : ℕ} (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hpr : p ≤ r)
    (hcond : ∀ s u : ℕ, 2 ≤ s → u ≤ p + k → p ≤ u → s * p ≤ (s - 1) * u →
      v + 1 ≤ u + s * (r - p)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ localTransversalBound r v 1 := by
  let m := p + k
  let tail := r - p
  let Aset : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard p
  let AList := Aset.toList
  let numEdges := AList.length
  let n := m + numEdges * tail
  let coreEmb : Fin m ↪ Fin n := Fin.castLEEmb (Nat.le_add_right m (numEdges * tail))
  let tailSet (i : Fin numEdges) : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n ↦
      m + i.val * tail ≤ x.val ∧ x.val < m + (i.val + 1) * tail
  let edge (i : Fin numEdges) : Finset (Fin n) := (AList.get i).map coreEmb ∪ tailSet i
  let H : Finset (Finset (Fin n)) := Finset.univ.image edge
  have htail_card : ∀ i : Fin numEdges, (tailSet i).card = tail := by
    intro i
    let f (j : Fin tail) : Fin n :=
      ⟨m + i.val * tail + j.val, by
        have hi : i.val < numEdges := i.isLt
        have hj : j.val < tail := j.isLt
        have h1 : (i.val + 1) * tail ≤ numEdges * tail :=
          Nat.mul_le_mul_right tail (Nat.succ_le_of_lt hi)
        have h2 : i.val * tail + tail = (i.val + 1) * tail := by ring
        dsimp [n]; omega⟩
    have hf_inj : Function.Injective f := fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega)
    have heq : tailSet i = Finset.univ.image f := by
      ext x
      simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        have h3 : i.val * tail + tail = (i.val + 1) * tail := by ring
        exact ⟨⟨x.val - (m + i.val * tail), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨j, rfl⟩
        have hj : j.val < tail := j.isLt
        have h3 : i.val * tail + tail = (i.val + 1) * tail := by ring
        dsimp [f]; omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcore_disj_tail : ∀ (A : Finset (Fin m)) (j : Fin numEdges),
      Disjoint (A.map coreEmb) (tailSet j) := by
    intro A j
    refine Finset.disjoint_left.mpr fun x hxc hxt ↦ ?_
    rcases Finset.mem_map.mp hxc with ⟨a, _, rfl⟩
    have h1 := (Finset.mem_filter.mp hxt).2.1
    have h2 : (coreEmb a).val = a.val := by simp [coreEmb]
    have h3 : a.val < m := a.isLt
    omega
  have htail_disj : ∀ i j : Fin numEdges, i ≠ j → Disjoint (tailSet i) (tailSet j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.val + 1) * tail ≤ j.val * tail := Nat.mul_le_mul_right tail (Nat.succ_le_of_lt hlt)
      linarith
    · have : (j.val + 1) * tail ≤ i.val * tail := Nat.mul_le_mul_right tail (Nat.succ_le_of_lt hgt)
      linarith
  have hget_card : ∀ i : Fin numEdges, (AList.get i).card = p := by
    intro i
    have hmem : AList.get i ∈ Aset := Finset.mem_toList.mp (List.get_mem AList i)
    exact (Finset.mem_powersetCard.mp hmem).2
  have hu : IsUniform H r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [Finset.card_union_of_disjoint (hcore_disj_tail _ _), Finset.card_map, hget_card i,
      htail_card i]
    dsimp [tail]; omega
  have hl : LocallyBounded H v 1 := by
    rw [locallyBounded_one_iff]
    intro E hEH hne hcard
    let idxs : Finset (Fin numEdges) := Finset.univ.filter fun i ↦ edge i ∈ E
    have hE_eq : E = idxs.image edge := by
      ext e
      simp only [Finset.mem_image, idxs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he
        rcases Finset.mem_image.mp (hEH he) with ⟨i, _, rfl⟩
        exact ⟨i, he, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    by_cases hI : ∃ a : Fin m, ∀ i ∈ idxs, a ∈ AList.get i
    · obtain ⟨a, ha⟩ := hI
      refine ⟨coreEmb a, fun e he ↦ ?_⟩
      rw [hE_eq] at he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (ha i hi))
    · push Not at hI
      let s := idxs.card
      let U : Finset (Fin m) := idxs.biUnion fun i ↦ AList.get i
      have hi₀_ex : ∃ i₀ ∈ idxs, True := by
        obtain ⟨e₀, he₀⟩ := hne
        rw [hE_eq] at he₀
        rcases Finset.mem_image.mp he₀ with ⟨i₀, hi₀, _⟩
        exact ⟨i₀, hi₀, trivial⟩
      obtain ⟨i₀, hi₀, _⟩ := hi₀_ex
      have hpU : p ≤ U.card := by
        calc p = (AList.get i₀).card := (hget_card i₀).symm
          _ ≤ U.card := Finset.card_le_card (Finset.subset_biUnion_of_mem _ hi₀)
      have hU_le_m : U.card ≤ m := (Finset.card_le_univ U).trans (by simp [m])
      have hs_pos : 1 ≤ s := Finset.card_pos.mpr ⟨i₀, hi₀⟩
      have hU_lb : U.card ≤ s * U.card - s * p := by
        have hsum_eq : ∑ i ∈ idxs, (U \ AList.get i).card = s * U.card - s * p := by
          have h1 : ∀ i ∈ idxs, (U \ AList.get i).card = U.card - p := fun i hi ↦ by
            rw [Finset.card_sdiff_of_subset (Finset.subset_biUnion_of_mem _ hi), hget_card i]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Nat.mul_sub_left_distrib]
        have hcov : U ⊆ idxs.biUnion fun i ↦ U \ AList.get i := by
          intro a ha
          obtain ⟨i, hi, hnot⟩ := hI a
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr ⟨ha, hnot⟩⟩
        calc U.card ≤ (idxs.biUnion fun i ↦ U \ AList.get i).card := Finset.card_le_card hcov
          _ ≤ ∑ i ∈ idxs, (U \ AList.get i).card := Finset.card_biUnion_le
          _ = s * U.card - s * p := hsum_eq
      have hs_ge2 : 2 ≤ s := by
        by_contra hlt
        have hs1 : s = 1 := by omega
        rw [hs1] at hU_lb
        omega
      have hU_ge : s * p ≤ (s - 1) * U.card := by
        have h1 : U.card + s * p ≤ s * U.card := by
          have : s * p ≤ s * U.card := Nat.mul_le_mul_left s hpU
          omega
        have h2 : s * U.card - U.card = (s - 1) * U.card := by
          rw [Nat.sub_mul, one_mul]
        omega
      have hunion_eq : (E.biUnion id).card = U.card + s * tail := by
        let corePart : Finset (Fin n) := U.map coreEmb
        let tailPart : Finset (Fin n) := idxs.biUnion tailSet
        have hpart : E.biUnion id = corePart ∪ tailPart := by
          ext x
          simp only [Finset.mem_biUnion, id_eq, hE_eq, Finset.mem_image, Finset.mem_union,
            corePart, tailPart, edge, Finset.mem_map, U]
          constructor
          · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
            simp only [Finset.mem_union, Finset.mem_map] at hx
            rcases hx with ⟨a, ha, rfl⟩ | hx
            · exact Or.inl ⟨a, ⟨i, hi, ha⟩, rfl⟩
            · exact Or.inr ⟨i, hi, hx⟩
          · rintro (⟨a, ⟨i, hi, ha⟩, rfl⟩ | ⟨i, hi, hx⟩)
            · exact ⟨edge i, ⟨i, hi, rfl⟩, Finset.mem_union_left _ (Finset.mem_map_of_mem _ ha)⟩
            · exact ⟨edge i, ⟨i, hi, rfl⟩, Finset.mem_union_right _ hx⟩
        have hdisj : Disjoint corePart tailPart := by
          refine Finset.disjoint_left.mpr fun x hxc hxt ↦ ?_
          rcases Finset.mem_map.mp hxc with ⟨a, _, rfl⟩
          rcases Finset.mem_biUnion.mp hxt with ⟨j, _, hxj⟩
          have h1 := (Finset.mem_filter.mp hxj).2.1
          have h2 : (coreEmb a).val = a.val := by simp [coreEmb]
          have h3 : a.val < m := a.isLt
          omega
        have htail_sum : tailPart.card = s * tail := by
          rw [Finset.card_biUnion (fun i _ j _ hij ↦ htail_disj i j hij)]
          simp [htail_card, s]
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, htail_sum]
      have hge := hcond s U.card hs_ge2 hU_le_m hpU hU_ge
      rw [hunion_eq] at hcard
      dsimp [tail] at hcard
      omega
  refine le_localTransversalBound_of_witness H hu hl ?_
  intro b' hb' ⟨S, hSb, hShit⟩
  have hS_le : S.card ≤ k := by omega
  have hpick : ∀ i : Fin numEdges, ∃ a : Fin m, a ∈ AList.get i := fun i ↦
    Finset.card_pos.mp (by rw [hget_card i]; omega)
  choose pickCore hpick_mem using hpick
  let toCore (x : Fin n) : Fin m :=
    if hx : x.val < m then ⟨x.val, hx⟩
    else if hidx : (x.val - m) / tail < numEdges then
      pickCore ⟨(x.val - m) / tail, hidx⟩
    else ⟨0, by omega⟩
  let T : Finset (Fin m) := S.image toCore
  have hT_le : T.card ≤ k := Finset.card_image_le.trans hS_le
  have hrem : p ≤ (Finset.univ \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
    dsimp [m]; omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hrem
  have hA_mem : A ∈ AList :=
    Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hA_mem
  obtain ⟨x, hxS, hxe⟩ := hShit (edge i) (Finset.mem_image_of_mem edge (Finset.mem_univ i))
  rcases Finset.mem_union.mp hxe with hxc | hxt
  · rcases Finset.mem_map.mp hxc with ⟨a, ha, rfl⟩
    have hlt : (coreEmb a).val < m := by simp [coreEmb]
    have hto : toCore (coreEmb a) = a := by
      simp only [toCore, hlt, ↓reduceDIte]
      exact Fin.ext (by simp [coreEmb])
    have haT : a ∈ T := hto ▸ Finset.mem_image_of_mem toCore hxS
    rw [hi] at ha
    exact (Finset.mem_sdiff.mp (hAsub ha)).2 haT
  · have h1 := (Finset.mem_filter.mp hxt).2.1
    have h2 := (Finset.mem_filter.mp hxt).2.2
    have ht_pos : 0 < tail := by
      by_contra h0
      have ht0 : tail = 0 := by omega
      rw [ht0] at h1 h2; omega
    have hdiv : (x.val - m) / tail = i.val := by
      have ha : i.val * tail ≤ x.val - m := by omega
      have hb : x.val - m < (i.val + 1) * tail := by
        have : (i.val + 1) * tail = i.val * tail + tail := by ring
        omega
      exact Nat.div_eq_of_lt_le ha hb
    have hge : ¬ x.val < m := by omega
    have hidx_lt : (x.val - m) / tail < numEdges := by rw [hdiv]; exact i.isLt
    have hidx_eq : (⟨(x.val - m) / tail, hidx_lt⟩ : Fin numEdges) = i := Fin.ext hdiv
    have hto : toCore x = pickCore i := by
      simp only [toCore, hge, ↓reduceDIte, hidx_lt, hidx_eq]
    have hmemA : toCore x ∈ A := by
      rw [hto, ← hi]; exact hpick_mem i
    have hmemT : toCore x ∈ T := Finset.mem_image_of_mem toCore hxS
    exact (Finset.mem_sdiff.mp (hAsub hmemA)).2 hmemT

/-- The Erdős–Hajnal–Tuza (1991) lower-bound construction `K_{3c+1}^{(2c+1)}` plus disjoint tails
proves `c + 1 ≤ t(r)` for all `c ≥ 1` and `r ≥ 5*c + 1 + (c - 1) / 3`. -/
theorem eht91_lower_bound {c r : ℕ} (hc : 1 ≤ c) (hr : 5 * c + 1 + (c - 1) / 3 ≤ r) :
    ((c + 1 : ℕ) : ℕ∞) ≤ t r := by
  unfold t
  refine complete_core_lower_bound (k := c) (p := 2 * c + 1) hc (by omega) (by omega) ?_
  intro s u hs hu hpU hge
  have hs_cases : s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s := by omega
  rcases hs_cases with rfl | rfl | rfl | hs5
  · omega
  · omega
  · omega
  · have h5t : 5 * (r - (2 * c + 1)) ≤ s * (r - (2 * c + 1)) :=
      Nat.mul_le_mul_right _ hs5
    omega

/-- Master two-parameter upper bound theorem:
for all `r ≥ 3`, `k ≥ 1`, and `v ≥ 3 * r - 3`, if
`(j + 2) * r ≤ (j ^ 2 + j - 1) * k + v + j + 1` for every `j ≥ 2`,
then `localTransversalBound r v 1 ≤ k`. -/
theorem localTransversalBound_le_of_master {r v k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k)
    (hv : 3 * r - 3 ≤ v)
    (hmaster : ∀ j : ℕ, 2 ≤ j → (j + 2) * r ≤ (j ^ 2 + j - 1) * k + v + j + 1) :
    localTransversalBound r v 1 ≤ (k : ℕ∞) := by
  refine iInf₂_le_of_le k ?_ le_rfl
  intro n H hu hl
  by_contra hno
  -- H has at least two edges (since a single edge gives a transversal of size 1 ≤ k).
  have hH_card_ge2 : 2 ≤ H.card := by
    by_contra hlt
    have hcases : H.card = 0 ∨ H.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hno
      exact hno ⟨∅, by simp, fun e he ↦ by simp at he⟩
    · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
      have hce : e₀.card = r := hu e₀ (by rw [he₀]; simp)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e₀.card)
      exact hno ⟨{x}, by simp [hk], fun e he ↦ by
        simp only [he₀, Finset.coe_singleton, Set.mem_singleton_iff] at he
        exact ⟨x, Finset.mem_singleton_self x, he ▸ hx⟩⟩
  -- Pick a pair (e₁, e₂) of distinct edges minimizing |e₁ ∩ e₂|.
  let pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (H ×ˢ H).filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
    exact ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁, he₂⟩, hne⟩⟩
  obtain ⟨⟨e₁, e₂⟩, hpair_mem, hpair_min⟩ :=
    pairs.exists_min_image (fun p ↦ (p.1 ∩ p.2).card) hpairs_ne
  obtain ⟨hprod, hne12⟩ := Finset.mem_filter.mp hpair_mem
  obtain ⟨he₁, he₂⟩ := Finset.mem_product.mp hprod
  let I := e₁ ∩ e₂
  let m := I.card
  have hm_ge : k + 1 ≤ m := inter_card_gt_of_no_transversal hr hu hl hv hno he₁ he₂
  have hm_le_r : m ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans (hu e₁ he₁).le
  -- Cover I by j = ⌈m / k⌉ ≥ 2 subsets T_0, ..., T_{j-1} ⊆ I, each of exact size k.
  let j := (m + k - 1) / k
  have hj_ge2 : 2 ≤ j := by
    have : 2 * k ≤ m + k - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hjt_ge_m : m ≤ j * k := by
    have h1 := Nat.div_add_mod (m + k - 1) k
    have h2 := Nat.mod_lt (m + k - 1) (by omega : 0 < k)
    have h3 : (m + k - 1) / k * k = k * ((m + k - 1) / k) := mul_comm _ _
    dsimp [j]; omega
  have hjm_lb : (j - 1) * k + 1 ≤ m := by
    have h1 : j * k ≤ m + k - 1 := Nat.div_mul_le_self (m + k - 1) k
    have h2 : (j - 1) * k + k = j * k := by
      calc (j - 1) * k + k = (j - 1 + 1) * k := by ring
        _ = j * k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    omega
  let IList := I.toList
  have hIL_len : IList.length = m := Finset.length_toList I
  have hIL_nd : IList.Nodup := Finset.nodup_toList I
  let start (l : Fin j) : ℕ := min (l.val * k) (m - k)
  let T (l : Fin j) : Finset (Fin n) := ((IList.drop (start l)).take k).toFinset
  have hT_sub : ∀ l : Fin j, T l ⊆ I := by
    intro l x hx
    have hx1 : x ∈ (IList.drop (start l)).take k := List.mem_toFinset.mp hx
    have hx2 : x ∈ IList.drop (start l) := List.mem_of_mem_take hx1
    have hx3 : x ∈ IList := List.mem_of_mem_drop hx2
    exact Finset.mem_toList.mp hx3
  have hT_card : ∀ l : Fin j, (T l).card = k := by
    intro l
    have hs_le : start l + k ≤ IList.length := by dsimp [start]; rw [hIL_len]; omega
    have hnd : ((IList.drop (start l)).take k).Nodup :=
      (hIL_nd.drop).take
    rw [List.toFinset_card_of_nodup hnd, List.length_take, List.length_drop]
    omega
  have hT_cover : ∀ x ∈ I, ∃ l : Fin j, x ∈ T l := by
    intro x hx
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hx)
    rw [hIL_len] at hidx_lt
    let lval := min (idx / k) (j - 1)
    let l : Fin j := ⟨lval, by omega⟩
    have hrange : start l ≤ idx ∧ idx < start l + k := by
      dsimp [start, l, lval]
      by_cases hlast : idx / k ≤ j - 1
      · have hmin1 : min (idx / k) (j - 1) = idx / k := min_eq_left hlast
        rw [hmin1]
        have hdm := Nat.div_add_mod idx k
        have hmod := Nat.mod_lt idx (by omega : 0 < k)
        have hle1 : idx / k * k ≤ idx := by
          rw [mul_comm]; omega
        have hlt1 : idx < idx / k * k + k := by
          rw [mul_comm]; omega
        have hmin2 : min (idx / k * k) (m - k) ≤ idx := (min_le_left _ _).trans hle1
        constructor
        · exact hmin2
        · by_cases hcmp : idx / k * k ≤ m - k
          · rw [min_eq_left hcmp]; exact hlt1
          · rw [min_eq_right (le_of_not_ge hcmp)]; omega
      · have hmin1 : min (idx / k) (j - 1) = j - 1 := min_eq_right (le_of_not_ge hlast)
        rw [hmin1]
        have hbig : m - k ≤ (j - 1) * k := by
          have h2 : (j - 1) * k + k = j * k := by
            calc (j - 1) * k + k = (j - 1 + 1) * k := by ring
              _ = j * k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
          omega
        rw [min_eq_right hbig]
        have : j * k ≤ idx := by
          have hq : j ≤ idx / k := by omega
          have hdm := Nat.div_mul_le_self idx k
          have hmul : j * k ≤ idx / k * k := Nat.mul_le_mul_right k hq
          exact hmul.trans hdm
        omega
    refine ⟨l, List.mem_toFinset.mpr ?_⟩
    have hlen_drop : (IList.drop (start l)).length = m - start l := by
      rw [List.length_drop, hIL_len]
    have hlen_take : ((IList.drop (start l)).take k).length = k := by
      rw [List.length_take, hlen_drop]
      have hs : start l ≤ m - k := min_le_right _ _
      exact min_eq_left (by omega)
    have hoff_lt : idx - start l < ((IList.drop (start l)).take k).length := by
      rw [hlen_take]; omega
    have hget : ((IList.drop (start l)).take k)[idx - start l]'hoff_lt = x := by
      rw [List.getElem_take, List.getElem_drop]
      have heq_idx : start l + (idx - start l) = idx := by omega
      simpa [heq_idx] using hidx_eq
    exact hget ▸ List.getElem_mem hoff_lt
  -- For each l : Fin j, choose F l ∈ H disjoint from T l.
  have hF_ex : ∀ l : Fin j, ∃ f ∈ H, Disjoint (T l) f := by
    intro l
    by_contra hnone
    push Not at hnone
    apply hno
    refine ⟨T l, (hT_card l).le, fun e he ↦ ?_⟩
    obtain ⟨x, hxT, hxe⟩ := Finset.not_disjoint_iff.mp (hnone e he)
    exact ⟨x, hxT, hxe⟩
  choose F hF_mem hF_disj using hF_ex
  -- Each F l is distinct from e₁ and e₂ (since T l ⊆ e₁ ∩ e₂ is nonempty).
  have hF_ne1 : ∀ l : Fin j, F l ≠ e₁ := by
    intro l heq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hT_card l]; omega : 0 < (T l).card)
    exact Finset.disjoint_left.mp (hF_disj l) hx (heq ▸ (Finset.mem_inter.mp (hT_sub l hx)).1)
  have hF_ne2 : ∀ l : Fin j, F l ≠ e₂ := by
    intro l heq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hT_card l]; omega : 0 < (T l).card)
    exact Finset.disjoint_left.mp (hF_disj l) hx (heq ▸ (Finset.mem_inter.mp (hT_sub l hx)).2)
  -- Each F l adds at most r - (m + k) vertices outside e₁ ∪ e₂.
  have hF_out_le : ∀ l : Fin j, m + k ≤ r ∧ (F l \ (e₁ ∪ e₂)).card ≤ r - m - k := by
    intro l
    have h1 : m ≤ (F l ∩ e₁).card := by
      have hm_mem : (F l, e₁) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hF_mem l, he₁⟩, hF_ne1 l⟩
      exact hpair_min _ hm_mem
    have h2 : m ≤ (F l ∩ e₂).card := by
      have hm_mem : (F l, e₂) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hF_mem l, he₂⟩, hF_ne2 l⟩
      exact hpair_min _ hm_mem
    have h12 : (F l ∩ I).card ≤ m - k := by
      have hsub : F l ∩ I ⊆ I \ T l := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxF, hxI⟩
        exact Finset.mem_sdiff.mpr ⟨hxI, fun hxT ↦ Finset.disjoint_left.mp (hF_disj l) hxT hxF⟩
      calc (F l ∩ I).card ≤ (I \ T l).card := Finset.card_le_card hsub
        _ = m - k := by rw [Finset.card_sdiff_of_subset (hT_sub l), hT_card l]
    have hinc : (F l ∩ (e₁ ∪ e₂)).card + (F l ∩ I).card = (F l ∩ e₁).card + (F l ∩ e₂).card := by
      have hu_eq : F l ∩ (e₁ ∪ e₂) = (F l ∩ e₁) ∪ (F l ∩ e₂) := Finset.inter_union_distrib_left _ _ _
      have hi_eq : F l ∩ I = (F l ∩ e₁) ∩ (F l ∩ e₂) := by
        ext x; simp [I, and_left_comm]
      rw [hu_eq, hi_eq, Finset.card_union_add_card_inter]
    have hsplit : (F l \ (e₁ ∪ e₂)).card + (F l ∩ (e₁ ∪ e₂)).card = r := by
      rw [Finset.card_sdiff_add_card_inter, hu (F l) (hF_mem l)]
    have hmk_le_r : m + k ≤ r := by omega
    exact ⟨hmk_le_r, by omega⟩
  -- Build non-concurrent subfamily E = {e₁, e₂} ∪ {F l | l : Fin j}.
  let E : Finset (Finset (Fin n)) := insert e₁ (insert e₂ (Finset.univ.image F))
  have hEH : E ⊆ H := by
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with rfl | rfl | ⟨l, rfl⟩
    · exact he₁
    · exact he₂
    · exact hF_mem l
  have hE_ne : E.Nonempty := ⟨e₁, Finset.mem_insert_self _ _⟩
  have hE_no : ∀ x : Fin n, ¬ ∀ e ∈ E, x ∈ e := by
    intro x hx
    have hxI : x ∈ I := Finset.mem_inter.mpr
      ⟨hx e₁ (Finset.mem_insert_self _ _),
       hx e₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
    obtain ⟨l, hlT⟩ := hT_cover x hxI
    have hxF : x ∈ F l := hx (F l) (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem F (Finset.mem_univ l))))
    exact Finset.disjoint_left.mp (hF_disj l) hlT hxF
  have hunion_gt : v + 1 ≤ (E.biUnion id).card := union_card_gt_of_empty_inter hl hEH hE_ne hE_no
  -- Upper bound |E.biUnion id| ≤ (2*r - m) + j*(r - m - k).
  have hpart : E.biUnion id ⊆ (e₁ ∪ e₂) ∪ Finset.univ.biUnion (fun l : Fin j ↦ F l \ (e₁ ∪ e₂)) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    by_cases hx12 : x ∈ e₁ ∪ e₂
    · exact Finset.mem_union_left _ hx12
    · refine Finset.mem_union_right _ ?_
      simp only [E, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
      rcases he with rfl | rfl | ⟨l, rfl⟩
      · exact (hx12 (Finset.mem_union_left _ hxe)).elim
      · exact (hx12 (Finset.mem_union_right _ hxe)).elim
      · exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, Finset.mem_sdiff.mpr ⟨hxe, hx12⟩⟩
  have h12_card : (e₁ ∪ e₂).card = 2 * r - m := by
    have := Finset.card_union_add_card_inter e₁ e₂
    rw [hu e₁ he₁, hu e₂ he₂] at this
    dsimp [m, I] at this ⊢; omega
  have htail_sum : (Finset.univ.biUnion (fun l : Fin j ↦ F l \ (e₁ ∪ e₂))).card ≤ j * (r - m - k) := by
    calc (Finset.univ.biUnion (fun l : Fin j ↦ F l \ (e₁ ∪ e₂))).card
        ≤ ∑ l : Fin j, (F l \ (e₁ ∪ e₂)).card := Finset.card_biUnion_le
      _ ≤ ∑ _l : Fin j, (r - m - k) := Finset.sum_le_sum fun l _ ↦ (hF_out_le l).2
      _ = j * (r - m - k) := by simp
  have hmk_le_r : m + k ≤ r := (hF_out_le ⟨0, by omega⟩).1
  have hupper_m : (E.biUnion id).card + (j + 1) * m + j * k ≤ (j + 2) * r := by
    have hle1 : (E.biUnion id).card ≤ (e₁ ∪ e₂).card + j * (r - m - k) :=
      (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left htail_sum _))
    rw [h12_card] at hle1
    zify [show m ≤ 2 * r by omega, show m ≤ r by omega, show k ≤ r - m by omega] at hle1 ⊢
    nlinarith
  have hm_z : ((j - 1) * k + 1 : ℕ) ≤ m := hjm_lb
  have hbound : (j + 2) * r ≤ (j ^ 2 + j - 1) * k + v + j + 1 := hmaster j hj_ge2
  zify [show 1 ≤ j by omega, show 1 ≤ j ^ 2 + j by nlinarith] at hupper_m hm_z hbound hunion_gt
  nlinarith

/-- The Erdős–Hajnal–Tuza (1991) Theorem 3 upper bound: `t(r) ≤ ⌈r / 5⌉` for all `r ≥ 3`. -/
theorem eht91_upper_bound {r : ℕ} (hr : 3 ≤ r) : t r ≤ (((r + 4) / 5 : ℕ) : ℕ∞) := by
  unfold t
  let k := (r + 4) / 5
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hr_le : r ≤ 5 * k := by dsimp [k]; omega
  refine localTransversalBound_le_of_master hr hk_pos le_rfl ?_
  intro j hj
  have hsq : (0 : ℤ) ≤ ((j : ℤ) - 2) ^ 2 * (k : ℤ) := by positivity
  change (j + 2) * r ≤ (j ^ 2 + j - 1) * k + (3 * r - 3) + j + 1
  zify [show 3 ≤ 3 * r by omega, show 1 ≤ j ^ 2 + j by nlinarith] at hr_le ⊢
  nlinarith

theorem t_eq_one {r : ℕ} (h1 : 3 ≤ r) (h2 : r ≤ 5) : t r = 1 := by
  have hup := eht91_upper_bound h1
  have hup1 : t r ≤ 1 := hup.trans (by exact_mod_cast (by omega : (r + 4) / 5 ≤ 1))
  have hlo1 : (1 : ℕ∞) ≤ t r := by
    refine le_iInf₂ fun b hb ↦ ?_
    by_contra hlt
    have hb0 : b = 0 := Nat.lt_one_iff.mp (by exact_mod_cast lt_of_not_ge hlt)
    subst hb0
    let H : Finset (Finset (Fin r)) := {Finset.univ}
    have hu : IsUniform H r := fun e he ↦ by rw [Finset.mem_singleton.mp he]; simp
    have hl : LocallyBounded H (3 * r - 3) 1 := by
      rw [locallyBounded_one_iff]
      intro E hEH _ _
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by simp; omega : 0 < (Finset.univ : Finset (Fin r)).card)
      exact ⟨x, fun e he ↦ by rw [Finset.mem_singleton.mp (hEH he)]; exact hx⟩
    obtain ⟨S, hS0, hShit⟩ := hb r H hu hl
    obtain ⟨x, hxS, _⟩ := hShit Finset.univ (by simp [H])
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS0)] at hxS
    exact (Finset.notMem_empty x hxS).elim
  exact le_antisymm hup1 hlo1

theorem t_eq_two {r : ℕ} (h1 : 6 ≤ r) (h2 : r ≤ 10) : t r = 2 := by
  exact le_antisymm
    ((eht91_upper_bound (by omega)).trans (by exact_mod_cast (by omega : (r + 4) / 5 ≤ 2)))
    (eht91_lower_bound (c := 1) (by omega) (by omega))

theorem t_eq_three {r : ℕ} (h1 : 11 ≤ r) (h2 : r ≤ 15) : t r = 3 := by
  exact le_antisymm
    ((eht91_upper_bound (by omega)).trans (by exact_mod_cast (by omega : (r + 4) / 5 ≤ 3)))
    (eht91_lower_bound (c := 2) (by omega) (by omega))

theorem t_eq_four {r : ℕ} (h1 : 16 ≤ r) (h2 : r ≤ 20) : t r = 4 := by
  exact le_antisymm
    ((eht91_upper_bound (by omega)).trans (by exact_mod_cast (by omega : (r + 4) / 5 ≤ 4)))
    (eht91_lower_bound (c := 3) (by omega) (by omega))

theorem t_eq_five {r : ℕ} (h1 : 22 ≤ r) (h2 : r ≤ 25) : t r = 5 := by
  exact le_antisymm
    ((eht91_upper_bound (by omega)).trans (by exact_mod_cast (by omega : (r + 4) / 5 ≤ 5)))
    (eht91_lower_bound (c := 4) (by omega) (by omega))

theorem t_21_bounds : (4 : ℕ∞) ≤ t 21 ∧ t 21 ≤ 5 :=
  ⟨eht91_lower_bound (c := 3) (by omega) (by omega),
   (eht91_upper_bound (by omega)).trans (by decide)⟩

end Erdos616
