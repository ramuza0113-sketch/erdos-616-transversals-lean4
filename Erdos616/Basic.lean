module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Tactic

@[expose] public section

namespace Erdos616

/-- A family of finite sets admits a transversal of cardinality at most `k`. -/
def HasFiniteTransversal {V : Type*} (F : Set (Finset V)) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ F, ∃ v ∈ S, v ∈ e

/-- Every edge has exactly `r` vertices. -/
def IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

/-- The subhypergraph induced on a vertex set `S`. -/
def hypergraphInduce {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (S : Finset V) :
    Finset (Finset V) :=
  H.filter (· ⊆ S)

/-- Local transversal property: every induced subhypergraph on at most `v` vertices
admits a transversal of size at most `a`. -/
def LocallyBounded {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (v a : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ v → HasFiniteTransversal (hypergraphInduce H S : Set (Finset V)) a

/-- Exact definition matching `Hypergraph.localTransversalBound` in `formal-conjectures`. -/
noncomputable def localTransversalBound (r v a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∀ (n : ℕ) (H : Finset (Finset (Fin n))), IsUniform H r →
    LocallyBounded H v a → HasFiniteTransversal (H : Set (Finset (Fin n))) b), (b : ℕ∞)

/-- The Erdős Problem #616 function `t(r) := localTransversalBound r (3 * r - 3) 1`. -/
noncomputable def t (r : ℕ) : ℕ∞ :=
  localTransversalBound r (3 * r - 3) 1

/-- Lower-bound witness rule for `localTransversalBound`. -/
theorem le_localTransversalBound_of_witness {r v a b n : ℕ}
    (H : Finset (Finset (Fin n))) (hu : IsUniform H r) (hl : LocallyBounded H v a)
    (hno : ∀ b' < b, ¬ HasFiniteTransversal (H : Set (Finset (Fin n))) b') :
    (b : ℕ∞) ≤ localTransversalBound r v a := by
  refine le_iInf₂ fun b' hb' ↦ ?_
  by_contra hlt
  have hlt' : b' < b := by exact_mod_cast lt_of_not_ge hlt
  exact hno b' hlt' (hb' n H hu hl)

/-- Anti-monotonicity of `localTransversalBound` in the local vertex threshold `v`. -/
theorem localTransversalBound_anti_v {r v₁ v₂ a : ℕ} (hv : v₁ ≤ v₂) :
    localTransversalBound r v₂ a ≤ localTransversalBound r v₁ a := by
  refine le_iInf₂ fun b hb ↦ iInf₂_le b fun n H hu hl ↦ ?_
  exact hb n H hu fun S hSv ↦ hl S (hSv.trans hv)

/-- Equivalence of `LocallyBounded H v 1` with the nonempty-subfamily common-vertex condition. -/
theorem locallyBounded_one_iff {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (v : ℕ) :
    LocallyBounded H v 1 ↔
      ∀ E ⊆ H, E.Nonempty → (E.biUnion id).card ≤ v → ∃ x : V, ∀ e ∈ E, x ∈ e := by
  constructor
  · intro hl E hEH hne hcard
    obtain ⟨S, hS1, hShit⟩ := hl (E.biUnion id) hcard
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨x, hxS, _⟩ := hShit e₀ (Finset.mem_filter.mpr
      ⟨hEH he₀, Finset.subset_biUnion_of_mem id he₀⟩)
    have hSeq : S = {x} := by
      have hneS : S.Nonempty := ⟨x, hxS⟩
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (le_antisymm hS1 (Finset.card_pos.mpr hneS))
      have : x = y := by simpa [hy] using hxS
      exact this ▸ hy
    refine ⟨x, fun e heE ↦ ?_⟩
    obtain ⟨z, hzS, hze⟩ := hShit e (Finset.mem_filter.mpr
      ⟨hEH heE, Finset.subset_biUnion_of_mem id heE⟩)
    rw [hSeq, Finset.mem_singleton] at hzS
    exact hzS ▸ hze
  · intro h S hSv
    by_cases hne : (hypergraphInduce H S).Nonempty
    · have hsub : (hypergraphInduce H S).biUnion id ⊆ S := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
        exact (Finset.mem_filter.mp he).2 hxe
      obtain ⟨x, hx⟩ := h (hypergraphInduce H S) (Finset.filter_subset _ H) hne
        ((Finset.card_le_card hsub).trans hSv)
      exact ⟨{x}, by simp, fun e he ↦ ⟨x, Finset.mem_singleton_self x, hx e he⟩⟩
    · refine ⟨∅, by simp, fun e he ↦ ?_⟩
      exact (hne ⟨e, he⟩).elim

/-- Any non-concurrent nonempty subfamily of a locally `(v, 1)` hypergraph spans at least `v + 1` vertices. -/
theorem union_card_gt_of_empty_inter {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {v : ℕ}
    (hl : LocallyBounded H v 1) {E : Finset (Finset V)} (hEH : E ⊆ H) (hne : E.Nonempty)
    (hno : ∀ x : V, ¬ ∀ e ∈ E, x ∈ e) :
    v + 1 ≤ (E.biUnion id).card := by
  by_contra hlt
  push Not at hlt
  have hle : (E.biUnion id).card ≤ v := by omega
  obtain ⟨x, hx⟩ := (locallyBounded_one_iff H v).mp hl E hEH hne hle
  exact hno x hx

/-- For any `r ≥ 3` and `v < 2 * r`, `localTransversalBound r v 1 = ⊤` (no finite bound exists). -/
theorem localTransversalBound_eq_top_of_lt_two_mul {r v : ℕ} (hr : 1 ≤ r) (hv : v < 2 * r) :
    localTransversalBound r v 1 = ⊤ := by
  refine eq_top_iff.mpr (le_iInf₂ fun b hb ↦ ?_)
  exfalso
  let m := b + 1
  let n := m * r
  let edge (i : Fin m) : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n ↦ i.val * r ≤ x.val ∧ x.val < (i.val + 1) * r
  let H : Finset (Finset (Fin n)) := Finset.univ.image edge
  have hedge_card : ∀ i : Fin m, (edge i).card = r := by
    intro i
    let f (j : Fin r) : Fin n :=
      ⟨i.val * r + j.val, by
        have hi : i.val < m := i.isLt
        have hj : j.val < r := j.isLt
        have h1 : (i.val + 1) * r ≤ m * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hi)
        have h2 : i.val * r + r = (i.val + 1) * r := by ring
        dsimp [n]
        omega⟩
    have hf_inj : Function.Injective f := fun a c h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega)
    have heq : edge i = Finset.univ.image f := by
      ext x
      simp only [edge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        have h3 : i.val * r + r = (i.val + 1) * r := by ring
        exact ⟨⟨x.val - i.val * r, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨j, rfl⟩
        have hj : j.val < r := j.isLt
        have h3 : i.val * r + r = (i.val + 1) * r := by ring
        dsimp [f]
        omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hedge_disj : ∀ i j : Fin m, i ≠ j → Disjoint (edge i) (edge j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    simp only [edge, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.val + 1) * r ≤ j.val * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hlt)
      linarith
    · have : (j.val + 1) * r ≤ i.val * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hgt)
      linarith
  have hu : IsUniform H r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hedge_card i
  have hl : LocallyBounded H v 1 := by
    rw [locallyBounded_one_iff]
    intro E hEH hne hcard
    by_cases hE1 : E.card = 1
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hE1
      have hcard_e : e.card = r := hu e (hEH (Finset.mem_singleton_self e))
      have hne_e : e.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne_e
      exact ⟨x, by simpa using hx⟩
    · have h2 : 2 ≤ E.card := by
        have := Finset.card_pos.mpr hne
        omega
      obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
      rcases Finset.mem_image.mp (hEH he₁) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (hEH he₂) with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hne12 (by rw [h])
      have hsub : edge i ∪ edge j ⊆ E.biUnion id :=
        Finset.union_subset (Finset.subset_biUnion_of_mem id he₁)
          (Finset.subset_biUnion_of_mem id he₂)
      have hunion_card : (edge i ∪ edge j).card = 2 * r := by
        rw [Finset.card_union_of_disjoint (hedge_disj i j hij), hedge_card i, hedge_card j]
        ring
      have := Finset.card_le_card hsub
      omega
  obtain ⟨S, hSb, hShit⟩ := hb n H hu hl
  have hge : m ≤ S.card := by
    have hinj : ∀ i : Fin m, ∃ x ∈ S, x ∈ edge i := fun i ↦
      hShit (edge i) (Finset.mem_image_of_mem edge (Finset.mem_univ i))
    choose f hfS hfe using hinj
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.mp (hedge_disj i j hne) (hfe i) (hij ▸ hfe j)
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hfS i)
  omega

/-- Pairwise intersection: for `2 * r ≤ v`, every two edges of an `r`-uniform
locally `(v, 1)` hypergraph intersect. -/
theorem pairwise_inter_nonempty {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {r v : ℕ}
    (hu : IsUniform H r) (hl : LocallyBounded H v 1) (hv : 2 * r ≤ v)
    {e₁ e₂ : Finset V} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) :
    (e₁ ∩ e₂).Nonempty := by
  have hsub : ({e₁, e₂} : Finset (Finset V)) ⊆ H := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact h₁
    · exact (Finset.mem_singleton.mp he') ▸ h₂
  have hunion : (({e₁, e₂} : Finset (Finset V)).biUnion id).card ≤ v := by
    have heq : ({e₁, e₂} : Finset (Finset V)).biUnion id = e₁ ∪ e₂ := by ext x; simp
    rw [heq]
    calc (e₁ ∪ e₂).card ≤ e₁.card + e₂.card := Finset.card_union_le e₁ e₂
      _ = 2 * r := by rw [hu e₁ h₁, hu e₂ h₂]; ring
      _ ≤ v := hv
  obtain ⟨x, hx⟩ := (locallyBounded_one_iff H v).mp hl {e₁, e₂} hsub ⟨e₁, by simp⟩ hunion
  exact ⟨x, Finset.mem_inter.mpr ⟨hx e₁ (by simp), hx e₂ (by simp)⟩⟩

/-- Three-Helly lemma: for `3 ≤ r` and `3 * r - 3 ≤ v`, every three edges of an `r`-uniform
locally `(v, 1)` hypergraph share a common vertex. -/
theorem three_helly {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {r v : ℕ}
    (hr : 3 ≤ r) (hu : IsUniform H r) (hl : LocallyBounded H v 1) (hv : 3 * r - 3 ≤ v)
    {e₁ e₂ e₃ : Finset V} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) (h₃ : e₃ ∈ H) :
    ∃ x : V, x ∈ e₁ ∧ x ∈ e₂ ∧ x ∈ e₃ := by
  have hv2 : 2 * r ≤ v := by omega
  obtain ⟨a, ha⟩ := pairwise_inter_nonempty hu hl hv2 h₁ h₂
  obtain ⟨b, hb⟩ := pairwise_inter_nonempty hu hl hv2 h₁ h₃
  obtain ⟨c, hc⟩ := pairwise_inter_nonempty hu hl hv2 h₂ h₃
  by_cases ha3 : a ∈ e₃
  · exact ⟨a, (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2, ha3⟩
  by_cases hb2 : b ∈ e₂
  · exact ⟨b, (Finset.mem_inter.mp hb).1, hb2, (Finset.mem_inter.mp hb).2⟩
  by_cases hc1 : c ∈ e₁
  · exact ⟨c, hc1, (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩
  have hsub : ({e₁, e₂, e₃} : Finset (Finset V)) ⊆ H := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have heq : ({e₁, e₂, e₃} : Finset (Finset V)).biUnion id = e₁ ∪ e₂ ∪ e₃ := by
    ext x; simp
  have hab : a ≠ b := fun h ↦ ha3 (h ▸ (Finset.mem_inter.mp hb).2)
  have hac : a ≠ c := fun h ↦ ha3 (h ▸ (Finset.mem_inter.mp hc).2)
  have hbc : b ≠ c := fun h ↦ hb2 (h ▸ (Finset.mem_inter.mp hc).1)
  have hunion : (e₁ ∪ e₂ ∪ e₃).card ≤ 3 * r - 3 := by
    have h12 : (e₁ ∪ e₂).card ≤ 2 * r - 1 := by
      have := Finset.card_union_add_card_inter e₁ e₂
      have hpos : 1 ≤ (e₁ ∩ e₂).card := Finset.card_pos.mpr ⟨a, ha⟩
      rw [hu e₁ h₁, hu e₂ h₂] at this
      omega
    have h123 : ((e₁ ∪ e₂) ∩ e₃).card ≥ 2 := by
      have hb_in : b ∈ (e₁ ∪ e₂) ∩ e₃ :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hb).1,
          (Finset.mem_inter.mp hb).2⟩
      have hc_in : c ∈ (e₁ ∪ e₂) ∩ e₃ :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hc).1,
          (Finset.mem_inter.mp hc).2⟩
      exact Finset.one_lt_card.mpr ⟨b, hb_in, c, hc_in, hbc⟩
    have := Finset.card_union_add_card_inter (e₁ ∪ e₂) e₃
    rw [hu e₃ h₃] at this
    omega
  obtain ⟨x, hx⟩ := (locallyBounded_one_iff H v).mp hl {e₁, e₂, e₃} hsub ⟨e₁, by simp⟩
    (by rw [heq]; omega)
  exact ⟨x, hx e₁ (by simp), hx e₂ (by simp), hx e₃ (by simp)⟩

/-- Minimum-pair lemma: if `H` is `r`-uniform, locally `(v, 1)` with `v ≥ 3*r - 3`,
and has no transversal of size at most `k`, then every two edges intersect in at least `k + 1` vertices. -/
theorem inter_card_gt_of_no_transversal {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
    {r v k : ℕ} (hr : 3 ≤ r) (hu : IsUniform H r) (hl : LocallyBounded H v 1)
    (hv : 3 * r - 3 ≤ v) (hno : ¬ HasFiniteTransversal (H : Set (Finset V)) k)
    {e₁ e₂ : Finset V} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) :
    k + 1 ≤ (e₁ ∩ e₂).card := by
  by_contra hlt
  push Not at hlt
  apply hno
  refine ⟨e₁ ∩ e₂, by omega, fun e he ↦ ?_⟩
  obtain ⟨x, hx1, hx2, hx3⟩ := three_helly hr hu hl hv h₁ h₂ he
  exact ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩, hx3⟩

end Erdos616
