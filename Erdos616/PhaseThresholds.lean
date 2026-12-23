module

public import Erdos616.Basic
public import Erdos616.BoundsAndExactValues

@[expose] public section

namespace Erdos616

/-- Upper bound for the exact Helly threshold: for all `r ≥ 3` and `v ≥ (r + 2)^2 / 4`,
every `r`-uniform locally `(v, 1)` hypergraph has transversal number at most `1`. -/
theorem localTransversalBound_le_one_of_ge_quad {r v : ℕ} (hr : 3 ≤ r)
    (hv : (r + 2) ^ 2 / 4 ≤ v) :
    localTransversalBound r v 1 ≤ 1 := by
  refine iInf₂_le_of_le 1 ?_ le_rfl
  intro n H hu hl
  by_contra hno
  let bad : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter fun E ↦ E.Nonempty ∧ ∀ x : Fin n, ¬ ∀ e ∈ E, x ∈ e
  have hbad_ne : bad.Nonempty := by
    refine ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, ?_, ?_⟩⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hno ⟨∅, by simp, fun e he ↦ by simp [hemp] at he⟩
    · intro x hx
      exact hno ⟨{x}, by simp, fun e he ↦ ⟨x, Finset.mem_singleton_self x, hx e he⟩⟩
  obtain ⟨E, hE_mem, hE_min⟩ := bad.exists_min_image Finset.card hbad_ne
  obtain ⟨hE_pow, hE_ne, hE_no⟩ := Finset.mem_filter.mp hE_mem
  have hEH : E ⊆ H := Finset.mem_powerset.mp hE_pow
  let k := E.card
  have hpriv : ∀ e ∈ E, ∃ x : Fin n, x ∉ e ∧ ∀ f ∈ E, f ≠ e → x ∈ f := by
    intro e he
    have herase_ne : (E.erase e).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hEeq : E = {e} := by
        ext f
        constructor
        · intro hf
          by_contra hne
          have hne' : f ≠ e := by simpa [Finset.mem_singleton] using hne
          have : f ∈ E.erase e := Finset.mem_erase.mpr ⟨hne', hf⟩
          simp [hemp] at this
        · intro hf
          exact (Finset.mem_singleton.mp hf) ▸ he
      have hce : e.card = r := hu e (hEH he)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      exact hE_no x fun f hf ↦ by rw [hEeq, Finset.mem_singleton] at hf; exact hf ▸ hx
    have hnot_bad : E.erase e ∉ bad := fun hb ↦ by
      have hle := hE_min _ hb
      have hlt := Finset.card_erase_lt_of_mem he
      omega
    have hconc : ∃ x : Fin n, ∀ f ∈ E.erase e, x ∈ f := by
      by_contra hno'
      exact hnot_bad (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset e E).trans hEH),
          herase_ne, fun x hx ↦ hno' ⟨x, hx⟩⟩)
    obtain ⟨x, hx⟩ := hconc
    have hx_not_e : x ∉ e := fun hxe ↦ hE_no x fun f hf ↦ by
      by_cases hfe : f = e
      · exact hfe ▸ hxe
      · exact hx f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
    exact ⟨x, hx_not_e, fun f hf hfe ↦ hx f (Finset.mem_erase.mpr ⟨hfe, hf⟩)⟩
  choose px hpx_not hpx_in using fun e : E ↦ hpriv e.val e.property
  have hpx_inj : Function.Injective px := by
    intro e₁ e₂ heq
    by_contra hne
    have hval_ne : e₁.val ≠ e₂.val := fun h ↦ hne (Subtype.ext h)
    have h1 : px e₁ ∈ e₂.val := hpx_in e₁ e₂.val e₂.property hval_ne.symm
    exact hpx_not e₂ (heq ▸ h1)
  let P : Finset (Fin n) := Finset.univ.image px
  have hP_card : P.card = k := by
    rw [Finset.card_image_of_injective _ hpx_inj, Finset.card_univ, Fintype.card_coe]
  have htail_le : ∀ e : E, (e.val \ P).card ≤ r - (k - 1) := by
    intro e
    have hsub : P.erase (px e) ⊆ e.val := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hneq, hxP⟩
      rcases Finset.mem_image.mp hxP with ⟨f, _, rfl⟩
      have hne : e.val ≠ f.val := fun h ↦ hneq (by congr 1; exact Subtype.ext h.symm)
      exact hpx_in f e.val e.property hne
    have h1 : k - 1 ≤ (e.val ∩ P).card := by
      have : P.erase (px e) ⊆ e.val ∩ P := Finset.subset_inter hsub (Finset.erase_subset _ P)
      calc k - 1 = (P.erase (px e)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem px (Finset.mem_univ e)), hP_card]
        _ ≤ (e.val ∩ P).card := Finset.card_le_card this
    have h2 : (e.val \ P).card + (e.val ∩ P).card = e.val.card := Finset.card_sdiff_add_card_inter _ _
    rw [hu e.val (hEH e.property)] at h2
    omega
  have hk_le : k ≤ r + 1 := by
    obtain ⟨e₀, he₀⟩ := hE_ne
    let e : E := ⟨e₀, he₀⟩
    have hsub : P.erase (px e) ⊆ e₀ := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hneq, hxP⟩
      rcases Finset.mem_image.mp hxP with ⟨f, _, rfl⟩
      have hne : e₀ ≠ f.val := fun h ↦ hneq (by congr 1; exact Subtype.ext h.symm)
      exact hpx_in f e₀ he₀ hne
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem px (Finset.mem_univ e)),
      hP_card, hu e₀ (hEH he₀)] at hle
    omega
  have hunion_le : (E.biUnion id).card ≤ k * (r + 2 - k) := by
    have hpart : E.biUnion id ⊆ P ∪ E.biUnion (fun e ↦ e \ P) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
      by_cases hxP : x ∈ P
      · exact Finset.mem_union_left _ hxP
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_sdiff.mpr ⟨hxe, hxP⟩⟩)
    have hsum : (E.biUnion (fun e ↦ e \ P)).card ≤ k * (r - (k - 1)) := by
      calc (E.biUnion (fun e ↦ e \ P)).card
          ≤ ∑ e ∈ E, (e \ P).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ E, (r - (k - 1)) := by
            have := Finset.sum_le_sum (s := E.attach) (f := fun e ↦ (e.val \ P).card)
              (g := fun _ ↦ r - (k - 1)) (fun e _ ↦ htail_le e)
            rw [Finset.sum_attach E (fun e ↦ (e \ P).card)] at this
            simpa [Finset.sum_attach] using this
        _ = k * (r - (k - 1)) := by simp [k]
    have hle := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
    have hmul : k + k * (r - (k - 1)) = k * (r + 2 - k) := by
      have h1 : 1 + (r - (k - 1)) = r + 2 - k := by
        have hk_pos : 1 ≤ E.card := Finset.card_pos.mpr hE_ne
        have hk_le' : E.card ≤ r + 1 := hk_le
        dsimp only [k]
        omega
      calc k + k * (r - (k - 1)) = k * (1 + (r - (k - 1))) := by ring
        _ = k * (r + 2 - k) := by rw [h1]
    omega
  have hquad : k * (r + 2 - k) ≤ (r + 2) ^ 2 / 4 := by
    have h4 : 4 * (k * (r + 2 - k)) ≤ (r + 2) ^ 2 := by
      have hle' : k ≤ r + 2 := by omega
      zify [hle']
      nlinarith [sq_nonneg ((r + 2 : ℤ) - 2 * k)]
    omega
  have hgt := union_card_gt_of_empty_inter hl hEH hE_ne hE_no
  omega

/-- Lower bound for the exact Helly threshold: for all `r ≥ 3` and `v < (r + 2)^2 / 4`,
the binomial-dual simplex family on `k = (r + 2) / 2` core vertices plus disjoint tails
gives `2 ≤ localTransversalBound r v 1`. -/
theorem two_le_localTransversalBound_of_lt_quad {r v : ℕ} (hr : 3 ≤ r)
    (hv : v < (r + 2) ^ 2 / 4) :
    (2 : ℕ∞) ≤ localTransversalBound r v 1 := by
  let k := (r + 2) / 2
  have hk_ge2 : 2 ≤ k := by omega
  have hk_le : k - 1 ≤ r := by omega
  have hk_union : k * (r + 2 - k) = (r + 2) ^ 2 / 4 := by
    dsimp [k]
    by_cases he : (r + 2) % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, r + 2 = 2 * m := ⟨(r + 2) / 2, by omega⟩
      rw [hm]
      have h1 : 2 * m / 2 = m := by omega
      have h2 : (2 * m) ^ 2 / 4 = m * m := by
        have : (2 * m) ^ 2 = 4 * (m * m) := by ring
        omega
      rw [h1, h2, show 2 * m - m = m by omega]
    · obtain ⟨m, hm⟩ : ∃ m, r + 2 = 2 * m + 1 := ⟨(r + 2) / 2, by omega⟩
      rw [hm]
      have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m + 1) ^ 2 / 4 = m * (m + 1) := by
        have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
        omega
      rw [h1, h2, show 2 * m + 1 - m = m + 1 by omega]
  let tail := r - (k - 1)
  let n := k + k * tail
  have hn_eq : n = (r + 2) ^ 2 / 4 := by
    dsimp [n, tail]
    have h1 : 1 + (r - (k - 1)) = r + 2 - k := by omega
    calc k + k * (r - (k - 1)) = k * (1 + (r - (k - 1))) := by ring
      _ = k * (r + 2 - k) := by rw [h1]
      _ = (r + 2) ^ 2 / 4 := hk_union
  let core (i : Fin k) : Finset (Fin n) :=
    (Finset.univ.erase i).image fun j : Fin k ↦ ⟨j.val, by have := j.isLt; omega⟩
  let tailSet (i : Fin k) : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n ↦
      k + i.val * tail ≤ x.val ∧ x.val < k + (i.val + 1) * tail
  let edge (i : Fin k) : Finset (Fin n) := core i ∪ tailSet i
  let H : Finset (Finset (Fin n)) := Finset.univ.image edge
  have hcore_card : ∀ i : Fin k, (core i).card = k - 1 := by
    intro i
    have hinj : Function.Injective (fun j : Fin k ↦ (⟨j.val, by have := j.isLt; omega⟩ : Fin n)) :=
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have htail_card : ∀ i : Fin k, (tailSet i).card = tail := by
    intro i
    let f (j : Fin tail) : Fin n :=
      ⟨k + i.val * tail + j.val, by
        have hi : i.val < k := i.isLt
        have hj : j.val < tail := j.isLt
        have h1 : (i.val + 1) * tail ≤ k * tail := Nat.mul_le_mul_right tail (Nat.succ_le_of_lt hi)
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
        exact ⟨⟨x.val - (k + i.val * tail), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨j, rfl⟩
        have hj : j.val < tail := j.isLt
        have h3 : i.val * tail + tail = (i.val + 1) * tail := by ring
        dsimp [f]; omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcore_disj_tail : ∀ i j : Fin k, Disjoint (core i) (tailSet j) := by
    intro i j
    refine Finset.disjoint_left.mpr fun x hxc hxt ↦ ?_
    rcases Finset.mem_image.mp hxc with ⟨a, _, rfl⟩
    have h1 := (Finset.mem_filter.mp hxt).2.1
    have h2 : a.val < k := a.isLt
    dsimp only at h1 ⊢
    omega
  have hu : IsUniform H r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [Finset.card_union_of_disjoint (hcore_disj_tail i i), hcore_card i, htail_card i]
    dsimp [tail]; omega
  have hl : LocallyBounded H v 1 := by
    rw [locallyBounded_one_iff]
    intro E hEH _ hcard
    by_cases hfull : ∀ i : Fin k, edge i ∈ E
    · have hE_all : E = H := by
        ext e
        constructor
        · exact fun h ↦ hEH h
        · intro he
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          exact hfull i
      have huniv : H.biUnion id = Finset.univ := by
        ext x
        simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
        by_cases hxk : x.val < k
        · let a : Fin k := ⟨x.val, hxk⟩
          let i : Fin k := ⟨(x.val + 1) % k, Nat.mod_lt _ (by omega)⟩
          have hai : a ≠ i := by
            intro h
            have hval := congrArg Fin.val h
            dsimp only [a, i] at hval
            have hxlt : x.val < k := hxk
            by_cases hlast : x.val + 1 = k
            · rw [hlast, Nat.mod_self] at hval; omega
            · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < k)] at hval; omega
          refine ⟨edge i, Finset.mem_image_of_mem edge (Finset.mem_univ i),
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩, Fin.ext rfl⟩)⟩
        · have ht_pos : 0 < tail := by dsimp [tail]; omega
          let idx := (x.val - k) / tail
          have hidx_lt : idx < k := by
            have := x.isLt
            have : x.val - k < k * tail := by dsimp [n] at this; omega
            exact Nat.div_lt_of_lt_mul (by linarith)
          let i : Fin k := ⟨idx, hidx_lt⟩
          refine ⟨edge i, Finset.mem_image_of_mem edge (Finset.mem_univ i),
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_, ?_⟩)⟩
          · dsimp [i, idx]
            have := Nat.div_mul_le_self (x.val - k) tail
            omega
          · dsimp only [i, idx]
            have hdm := Nat.div_add_mod (x.val - k) tail
            have hml := Nat.mod_lt (x.val - k) ht_pos
            have hcomm : tail * ((x.val - k) / tail) = (x.val - k) / tail * tail := Nat.mul_comm _ _
            have hmul : ((x.val - k) / tail + 1) * tail = (x.val - k) / tail * tail + tail := by ring
            omega
      rw [hE_all, huniv, Finset.card_univ, Fintype.card_fin, hn_eq] at hcard
      omega
    · push Not at hfull
      obtain ⟨i₀, hi₀⟩ := hfull
      refine ⟨⟨i₀.val, by have := i₀.isLt; omega⟩, fun e he ↦ ?_⟩
      rcases Finset.mem_image.mp (hEH he) with ⟨j, _, rfl⟩
      have hne_ji : j ≠ i₀ := fun h ↦ hi₀ (h ▸ he)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i₀, Finset.mem_erase.mpr ⟨hne_ji.symm, Finset.mem_univ i₀⟩, rfl⟩)
  refine le_localTransversalBound_of_witness H hu hl ?_
  intro b' hb' ⟨S, hSb, hShit⟩
  have hS_le : S.card ≤ 1 := Nat.le_trans hSb (Nat.le_of_lt_succ hb')
  by_cases hemp : S.card = 0
  · rw [Finset.card_eq_zero.mp hemp] at hShit
    obtain ⟨x, hx, _⟩ := hShit (edge ⟨0, by omega⟩)
      (Finset.mem_image_of_mem edge (Finset.mem_univ _))
    exact (Finset.notMem_empty x hx).elim
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    by_cases hxk : x.val < k
    · let i : Fin k := ⟨x.val, hxk⟩
      obtain ⟨y, hyS, hye⟩ := hShit (edge i) (Finset.mem_image_of_mem edge (Finset.mem_univ i))
      rw [Finset.mem_singleton.mp hyS] at hye
      rcases Finset.mem_union.mp hye with hxc | hxt
      · rcases Finset.mem_image.mp hxc with ⟨a, ha, hax⟩
        have hval : a.val = i.val := by simpa [i] using congrArg Fin.val hax
        exact (Finset.mem_erase.mp ha).1 (Fin.ext hval)
      · have h1 := (Finset.mem_filter.mp hxt).2.1
        omega
    · have ht_pos : 0 < tail := by dsimp [tail]; omega
      let idx := (x.val - k) / tail
      have hidx_lt : idx < k := by
        have := x.isLt
        have : x.val - k < k * tail := by dsimp [n] at this; omega
        exact Nat.div_lt_of_lt_mul (by linarith)
      let i : Fin k := ⟨(idx + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hi_ne : i.val ≠ idx := by
        dsimp only [i]
        by_cases hlast : idx + 1 = k
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : idx + 1 < k)]; omega
      obtain ⟨y, hyS, hye⟩ := hShit (edge i) (Finset.mem_image_of_mem edge (Finset.mem_univ i))
      rw [Finset.mem_singleton.mp hyS] at hye
      rcases Finset.mem_union.mp hye with hxc | hxt
      · rcases Finset.mem_image.mp hxc with ⟨a, _, hax⟩
        have hval : a.val = x.val := congrArg Fin.val hax
        have halt : a.val < k := a.isLt
        omega
      · have h1 := (Finset.mem_filter.mp hxt).2.1
        have h2 := (Finset.mem_filter.mp hxt).2.2
        have h3 : (x.val - k) / tail = i.val := by
          have ha : i.val * tail ≤ x.val - k := by omega
          have hb : x.val - k < (i.val + 1) * tail := by
            have : (i.val + 1) * tail = i.val * tail + tail := by ring
            omega
          exact Nat.div_eq_of_lt_le ha hb
        exact hi_ne h3.symm

/-- Exact Helly threshold theorem: for all `r ≥ 3` and `v : ℕ`,
`localTransversalBound r v 1 = 1 ↔ (r + 2)^2 / 4 ≤ v`. -/
theorem helly_threshold_iff {r v : ℕ} (hr : 3 ≤ r) :
    localTransversalBound r v 1 = 1 ↔ (r + 2) ^ 2 / 4 ≤ v := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h2 := two_le_localTransversalBound_of_lt_quad hr hlt
    rw [h] at h2
    exact absurd h2 (by decide)
  · intro hv
    have hle := localTransversalBound_le_one_of_ge_quad hr hv
    have hge : (1 : ℕ∞) ≤ localTransversalBound r v 1 := by
      refine le_iInf₂ fun b hb ↦ ?_
      by_contra hlt
      have hb0 : b = 0 := by
        have hlt' : b < 1 := by exact_mod_cast lt_of_not_ge hlt
        omega
      subst hb0
      let H : Finset (Finset (Fin r)) := {Finset.univ}
      have hu : IsUniform H r := fun e he ↦ by rw [Finset.mem_singleton.mp he]; simp
      have hl : LocallyBounded H v 1 := by
        rw [locallyBounded_one_iff]
        intro E hEH _ _
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by simp; omega : 0 < (Finset.univ : Finset (Fin r)).card)
        exact ⟨x, fun e he ↦ by rw [Finset.mem_singleton.mp (hEH he)]; exact hx⟩
      obtain ⟨S, hS0, hShit⟩ := hb r H hu hl
      obtain ⟨x, hxS, _⟩ := hShit Finset.univ (by simp [H])
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS0)] at hxS
      exact (Finset.notMem_empty x hxS).elim
    exact le_antisymm hle hge

/-- Fano plane lines on `Fin 7` (cyclic difference set `{0, 1, 3} mod 7`). -/
private def fanoLine (i : Fin 7) : Finset (Fin 7) :=
  ({⟨i.val, i.isLt⟩,
    ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩,
    ⟨(i.val + 3) % 7, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 7))

private theorem fanoLine_card : ∀ i : Fin 7, (fanoLine i).card = 3 := by decide
private theorem fano_nonconc_card : ∀ i j k : Fin 7,
    (∀ x : Fin 7, ¬ (x ∈ fanoLine i ∧ x ∈ fanoLine j ∧ x ∈ fanoLine k)) →
    6 ≤ (fanoLine i ∪ fanoLine j ∪ fanoLine k).card := by decide
private theorem fano_pair_inter : ∀ i j : Fin 7, (fanoLine i ∩ fanoLine j).Nonempty := by decide
private theorem fano_no_tau_two :
    ∀ x y : Fin 7, ∃ i : Fin 7, x ∉ fanoLine i ∧ y ∉ fanoLine i := by decide

/-- Projective-plane cliff at `v = 3 * r - 4`: for every `r ≥ 3`, the Fano plane `PG(2, 2)`
plus `r - 3` disjoint tail vertices per line satisfies `LocallyBounded H (3 * r - 4) 1`
and has transversal number `3`. -/
theorem three_le_localTransversalBound_three_mul_sub_four {r : ℕ} (hr : 3 ≤ r) :
    (3 : ℕ∞) ≤ localTransversalBound r (3 * r - 4) 1 := by
  let tail := r - 3
  let n := 7 + 7 * tail
  let coreEmb : Fin 7 ↪ Fin n := Fin.castLEEmb (Nat.le_add_right 7 (7 * tail))
  let tailSet (i : Fin 7) : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n ↦
      7 + i.val * tail ≤ x.val ∧ x.val < 7 + (i.val + 1) * tail
  let edge (i : Fin 7) : Finset (Fin n) := (fanoLine i).map coreEmb ∪ tailSet i
  let H : Finset (Finset (Fin n)) := Finset.univ.image edge
  have htail_card : ∀ i : Fin 7, (tailSet i).card = tail := by
    intro i
    let f (j : Fin tail) : Fin n :=
      ⟨7 + i.val * tail + j.val, by
        have hi : i.val < 7 := i.isLt
        have hj : j.val < tail := j.isLt
        have h1 : (i.val + 1) * tail ≤ 7 * tail := Nat.mul_le_mul_right tail (Nat.succ_le_of_lt hi)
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
        exact ⟨⟨x.val - (7 + i.val * tail), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨j, rfl⟩
        have hj : j.val < tail := j.isLt
        have h3 : i.val * tail + tail = (i.val + 1) * tail := by ring
        dsimp [f]; omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcore_disj : ∀ (i j : Fin 7), Disjoint ((fanoLine i).map coreEmb) (tailSet j) := by
    intro i j
    refine Finset.disjoint_left.mpr fun x hxc hxt ↦ ?_
    rcases Finset.mem_map.mp hxc with ⟨a, _, rfl⟩
    have h1 := (Finset.mem_filter.mp hxt).2.1
    have h2 : (coreEmb a).val = a.val := by simp [coreEmb]
    have h3 : a.val < 7 := a.isLt
    omega
  have htail_disj : ∀ i j : Fin 7, i ≠ j → Disjoint (tailSet i) (tailSet j) := by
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
  have hu : IsUniform H r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [Finset.card_union_of_disjoint (hcore_disj i i), Finset.card_map, fanoLine_card i, htail_card i]
    dsimp [tail]; omega
  have hl : LocallyBounded H (3 * r - 4) 1 := by
    rw [locallyBounded_one_iff]
    intro E hEH hne hcard
    let idxs : Finset (Fin 7) := Finset.univ.filter fun i ↦ edge i ∈ E
    have hE_eq : E = idxs.image edge := by
      ext e
      simp only [Finset.mem_image, idxs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he
        rcases Finset.mem_image.mp (hEH he) with ⟨i, _, rfl⟩
        exact ⟨i, he, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    by_cases hI : ∃ a : Fin 7, ∀ i ∈ idxs, a ∈ fanoLine i
    · obtain ⟨a, ha⟩ := hI
      refine ⟨coreEmb a, fun e he ↦ ?_⟩
      rw [hE_eq] at he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (ha i hi))
    · push Not at hI
      let s := idxs.card
      let U : Finset (Fin 7) := idxs.biUnion fanoLine
      have hs_ge3 : 3 ≤ s := by
        obtain ⟨e₀, he₀⟩ := hne
        rw [hE_eq] at he₀
        rcases Finset.mem_image.mp he₀ with ⟨i₀, hi₀, _⟩
        have hs1 : 1 ≤ s := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        by_contra hlt
        have hcases : s = 1 ∨ s = 2 := by omega
        rcases hcases with h1 | h2
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [fanoLine_card i]; omega : 0 < (fanoLine i).card)
          obtain ⟨j, hj, hnot⟩ := hI a
          rw [hi, Finset.mem_singleton] at hj
          exact hnot (hj ▸ ha)
        · obtain ⟨i, j, _, hij⟩ := Finset.card_eq_two.mp h2
          obtain ⟨a, ha⟩ := fano_pair_inter i j
          obtain ⟨l, hl, hnot⟩ := hI a
          rw [hij] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact hnot (Finset.mem_inter.mp ha).1
          · exact hnot (Finset.mem_inter.mp ha).2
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
          have h3 : a.val < 7 := a.isLt
          omega
        have htail_sum : tailPart.card = s * tail := by
          rw [Finset.card_biUnion (fun i _ j _ hij ↦ htail_disj i j hij)]
          simp [htail_card, s]
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, htail_sum]
      have hU_ge6 : s = 3 → 6 ≤ U.card := by
        intro hs3
        obtain ⟨i, j, k, _, _, _, hijk⟩ := Finset.card_eq_three.mp hs3
        have hnc : ∀ x : Fin 7, ¬ (x ∈ fanoLine i ∧ x ∈ fanoLine j ∧ x ∈ fanoLine k) := by
          intro x ⟨hi, hj, hk⟩
          obtain ⟨l, hl, hnot⟩ := hI x
          rw [hijk] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl <;> exact hnot ‹_›
        have hUeq : U = fanoLine i ∪ fanoLine j ∪ fanoLine k := by
          ext x; simp [U, hijk]
        rw [hUeq]; exact fano_nonconc_card i j k hnc
      have hU_ge3 : 3 ≤ U.card := by
        obtain ⟨i, hi, _⟩ : ∃ i ∈ idxs, True := by
          obtain ⟨e₀, he₀⟩ := hne
          rw [hE_eq] at he₀
          rcases Finset.mem_image.mp he₀ with ⟨i₀, hi₀, _⟩
          exact ⟨i₀, hi₀, trivial⟩
        calc 3 = (fanoLine i).card := (fanoLine_card i).symm
          _ ≤ U.card := Finset.card_le_card (Finset.subset_biUnion_of_mem _ hi)
      rw [hunion_eq] at hcard
      by_cases hs3 : s = 3
      · have hU6 := hU_ge6 hs3
        rw [hs3] at hcard
        dsimp only [tail] at hcard
        omega
      · have hs4 : 4 ≤ s := by omega
        have h4t : 4 * tail ≤ s * tail := Nat.mul_le_mul_right tail hs4
        have hU_ge6' : 6 ≤ U.card := by
          obtain ⟨i, hi, j, hj, hi_ne_j⟩ := Finset.one_lt_card.mp (by omega : 1 < idxs.card)
          have h2lines : (fanoLine i ∪ fanoLine j).card = 5 := by
            have hle : ∀ a b : Fin 7, a ≠ b → (fanoLine a ∪ fanoLine b).card = 5 := by decide
            exact hle i j hi_ne_j
          have hsub2 : fanoLine i ∪ fanoLine j ⊆ U :=
            Finset.union_subset (Finset.subset_biUnion_of_mem _ hi)
              (Finset.subset_biUnion_of_mem _ hj)
          by_contra hlt
          have hU5 : U.card = 5 := by
            have := Finset.card_le_card hsub2; omega
          have hUeq2 : U = fanoLine i ∪ fanoLine j :=
            (Finset.eq_of_subset_of_card_le hsub2 (by rw [h2lines, hU5])).symm
          have hmax2 : ∀ a b : Fin 7, a ≠ b →
              (Finset.univ.filter fun l : Fin 7 ↦ fanoLine l ⊆ fanoLine a ∪ fanoLine b).card ≤ 2 := by
            decide
          have hsub_idx : idxs ⊆ Finset.univ.filter fun l : Fin 7 ↦
              fanoLine l ⊆ fanoLine i ∪ fanoLine j := by
            intro l hl
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
            rw [← hUeq2]; exact Finset.subset_biUnion_of_mem _ hl
          have := (Finset.card_le_card hsub_idx).trans (hmax2 i j hi_ne_j)
          omega
        have htail_eq : tail = r - 3 := rfl
        rw [htail_eq] at hcard h4t
        omega
  refine le_localTransversalBound_of_witness H hu hl ?_
  intro b' hb' ⟨S, hSb, hShit⟩
  have hS_le : S.card ≤ 2 := Nat.le_trans hSb (Nat.le_of_lt_succ hb')
  have hpick : ∀ i : Fin 7, ∃ a : Fin 7, a ∈ fanoLine i := fun i ↦
    Finset.card_pos.mp (by rw [fanoLine_card i]; omega)
  choose pickFano hpick_mem using hpick
  let toCore (x : Fin n) : Fin 7 :=
    if hx : x.val < 7 then ⟨x.val, hx⟩
    else if hidx : (x.val - 7) / tail < 7 then
      pickFano ⟨(x.val - 7) / tail, hidx⟩
    else ⟨0, by omega⟩
  let T : Finset (Fin 7) := S.image toCore
  have hT_le : T.card ≤ 2 := Finset.card_image_le.trans hS_le
  have hmiss : ∃ i : Fin 7, ∀ a ∈ T, a ∉ fanoLine i := by
    by_cases hT0 : T.card = 0
    · exact ⟨0, fun a ha ↦ by rw [Finset.card_eq_zero.mp hT0] at ha; simp at ha⟩
    · by_cases hT1 : T.card = 1
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hT1
        obtain ⟨i, hxi, _⟩ := fano_no_tau_two x x
        exact ⟨i, fun a ha ↦ by rw [hx, Finset.mem_singleton] at ha; exact ha ▸ hxi⟩
      · obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.mp (by omega : T.card = 2)
        obtain ⟨i, hxi, hyi⟩ := fano_no_tau_two x y
        exact ⟨i, fun a ha ↦ by
          rw [hxy] at ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact hxi
          · exact (Finset.mem_singleton.mp ha') ▸ hyi⟩
  obtain ⟨i, hi_miss⟩ := hmiss
  obtain ⟨x, hxS, hxe⟩ := hShit (edge i) (Finset.mem_image_of_mem edge (Finset.mem_univ i))
  rcases Finset.mem_union.mp hxe with hxc | hxt
  · rcases Finset.mem_map.mp hxc with ⟨a, ha, rfl⟩
    have hlt : (coreEmb a).val < 7 := by simp [coreEmb]
    have hto : toCore (coreEmb a) = a := by
      simp only [toCore, hlt, ↓reduceDIte]
      exact Fin.ext (by simp [coreEmb])
    exact hi_miss a (hto ▸ Finset.mem_image_of_mem toCore hxS) ha
  · have h1 := (Finset.mem_filter.mp hxt).2.1
    have h2 := (Finset.mem_filter.mp hxt).2.2
    have ht_pos : 0 < tail := by
      by_contra h0
      have ht0 : tail = 0 := by omega
      rw [ht0] at h1 h2
      omega
    have hdiv : (x.val - 7) / tail = i.val := by
      have ha : i.val * tail ≤ x.val - 7 := by omega
      have hb : x.val - 7 < (i.val + 1) * tail := by
        have : (i.val + 1) * tail = i.val * tail + tail := by ring
        omega
      exact Nat.div_eq_of_lt_le ha hb
    have hge : ¬ x.val < 7 := by omega
    have hidx_lt : (x.val - 7) / tail < 7 := by rw [hdiv]; exact i.isLt
    have hidx_eq : (⟨(x.val - 7) / tail, hidx_lt⟩ : Fin 7) = i := Fin.ext hdiv
    have hto : toCore x = pickFano i := by
      simp only [toCore, hge, ↓reduceDIte, hidx_lt, hidx_eq]
    exact hi_miss (toCore x) (Finset.mem_image_of_mem toCore hxS) (hto ▸ hpick_mem i)

/-- Projective plane `PG(2, 3)` lines on `Fin 13` (cyclic difference set `{0, 1, 3, 9} mod 13`). -/
private def pg23Line (i : Fin 13) : Finset (Fin 13) :=
  ({⟨i.val, i.isLt⟩,
    ⟨(i.val + 1) % 13, Nat.mod_lt _ (by omega)⟩,
    ⟨(i.val + 3) % 13, Nat.mod_lt _ (by omega)⟩,
    ⟨(i.val + 9) % 13, Nat.mod_lt _ (by omega)⟩} : Finset (Fin 13))

private theorem pg23Line_card : ∀ i : Fin 13, (pg23Line i).card = 4 := by decide
private theorem pg23_pair_inter : ∀ i j : Fin 13, (pg23Line i ∩ pg23Line j).Nonempty := by decide
private theorem pg23_pair_inter_unique : ∀ i j : Fin 13, i ≠ j →
    ∀ a b : Fin 13, a ∈ pg23Line i → a ∈ pg23Line j →
      b ∈ pg23Line i → b ∈ pg23Line j → a = b := by decide
private theorem pg23_nonconc_card : ∀ i j k : Fin 13,
    (∀ x : Fin 13, ¬ (x ∈ pg23Line i ∧ x ∈ pg23Line j ∧ x ∈ pg23Line k)) →
    9 ≤ (pg23Line i ∪ pg23Line j ∪ pg23Line k).card := by decide
private theorem pg23_no_tau_three :
    ∀ x y z : Fin 13, ∃ i : Fin 13, x ∉ pg23Line i ∧ y ∉ pg23Line i ∧ z ∉ pg23Line i := by decide

/-- Projective-plane cliff at `v = 3 * r - 4` for `PG(2, 3)`: for every `r ≥ 4`, the
order-3 projective plane `PG(2, 3)` plus `r - 4` disjoint tail vertices per line satisfies
`LocallyBounded H (3 * r - 4) 1` and has transversal number `4`. -/
theorem four_le_localTransversalBound_three_mul_sub_four {r : ℕ} (hr : 4 ≤ r) :
    (4 : ℕ∞) ≤ localTransversalBound r (3 * r - 4) 1 := by
  let tail := r - 4
  let n := 13 + 13 * tail
  let coreEmb : Fin 13 ↪ Fin n := Fin.castLEEmb (Nat.le_add_right 13 (13 * tail))
  let tailSet (i : Fin 13) : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n ↦
      13 + i.val * tail ≤ x.val ∧ x.val < 13 + (i.val + 1) * tail
  let edge (i : Fin 13) : Finset (Fin n) := (pg23Line i).map coreEmb ∪ tailSet i
  let H : Finset (Finset (Fin n)) := Finset.univ.image edge
  have htail_card : ∀ i : Fin 13, (tailSet i).card = tail := by
    intro i
    let f (j : Fin tail) : Fin n :=
      ⟨13 + i.val * tail + j.val, by
        have hi : i.val < 13 := i.isLt
        have hj : j.val < tail := j.isLt
        have h1 : (i.val + 1) * tail ≤ 13 * tail := Nat.mul_le_mul_right tail (Nat.succ_le_of_lt hi)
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
        exact ⟨⟨x.val - (13 + i.val * tail), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨j, rfl⟩
        have hj : j.val < tail := j.isLt
        have h3 : i.val * tail + tail = (i.val + 1) * tail := by ring
        dsimp [f]; omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcore_disj : ∀ (i j : Fin 13), Disjoint ((pg23Line i).map coreEmb) (tailSet j) := by
    intro i j
    refine Finset.disjoint_left.mpr fun x hxc hxt ↦ ?_
    rcases Finset.mem_map.mp hxc with ⟨a, _, rfl⟩
    have h1 := (Finset.mem_filter.mp hxt).2.1
    have h2 : (coreEmb a).val = a.val := by simp [coreEmb]
    have h3 : a.val < 13 := a.isLt
    omega
  have htail_disj : ∀ i j : Fin 13, i ≠ j → Disjoint (tailSet i) (tailSet j) := by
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
  have hu : IsUniform H r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [Finset.card_union_of_disjoint (hcore_disj i i), Finset.card_map, pg23Line_card i, htail_card i]
    dsimp [tail]; omega
  have hl : LocallyBounded H (3 * r - 4) 1 := by
    rw [locallyBounded_one_iff]
    intro E hEH hne hcard
    let idxs : Finset (Fin 13) := Finset.univ.filter fun i ↦ edge i ∈ E
    have hE_eq : E = idxs.image edge := by
      ext e
      simp only [Finset.mem_image, idxs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he
        rcases Finset.mem_image.mp (hEH he) with ⟨i, _, rfl⟩
        exact ⟨i, he, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    by_cases hI : ∃ a : Fin 13, ∀ i ∈ idxs, a ∈ pg23Line i
    · obtain ⟨a, ha⟩ := hI
      refine ⟨coreEmb a, fun e he ↦ ?_⟩
      rw [hE_eq] at he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (ha i hi))
    · push Not at hI
      let s := idxs.card
      let U : Finset (Fin 13) := idxs.biUnion pg23Line
      have hs_ge3 : 3 ≤ s := by
        obtain ⟨e₀, he₀⟩ := hne
        rw [hE_eq] at he₀
        rcases Finset.mem_image.mp he₀ with ⟨i₀, hi₀, _⟩
        have hs1 : 1 ≤ s := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        by_contra hlt
        have hcases : s = 1 ∨ s = 2 := by omega
        rcases hcases with h1 | h2
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [pg23Line_card i]; omega : 0 < (pg23Line i).card)
          obtain ⟨j, hj, hnot⟩ := hI a
          rw [hi, Finset.mem_singleton] at hj
          exact hnot (hj ▸ ha)
        · obtain ⟨i, j, _, hij⟩ := Finset.card_eq_two.mp h2
          obtain ⟨a, ha⟩ := pg23_pair_inter i j
          obtain ⟨l, hl, hnot⟩ := hI a
          rw [hij] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact hnot (Finset.mem_inter.mp ha).1
          · exact hnot (Finset.mem_inter.mp ha).2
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
          have h3 : a.val < 13 := a.isLt
          omega
        have htail_sum : tailPart.card = s * tail := by
          rw [Finset.card_biUnion (fun i _ j _ hij ↦ htail_disj i j hij)]
          simp [htail_card, s]
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, htail_sum]
      have hU_ge9 : 9 ≤ U.card := by
        obtain ⟨i, hi, j, hj, hi_ne_j⟩ := Finset.one_lt_card.mp (by omega : 1 < idxs.card)
        obtain ⟨a, ha⟩ := pg23_pair_inter i j
        obtain ⟨hai, haj⟩ := Finset.mem_inter.mp ha
        obtain ⟨k, hk, hnot⟩ := hI a
        have hnc : ∀ x : Fin 13, ¬ (x ∈ pg23Line i ∧ x ∈ pg23Line j ∧ x ∈ pg23Line k) := by
          intro x ⟨hxi, hxj, hxk⟩
          have hxa : x = a := pg23_pair_inter_unique i j hi_ne_j x a hxi hxj hai haj
          exact hnot (hxa ▸ hxk)
        have hsub : pg23Line i ∪ pg23Line j ∪ pg23Line k ⊆ U :=
          Finset.union_subset
            (Finset.union_subset (Finset.subset_biUnion_of_mem _ hi)
              (Finset.subset_biUnion_of_mem _ hj))
            (Finset.subset_biUnion_of_mem _ hk)
        exact (pg23_nonconc_card i j k hnc).trans (Finset.card_le_card hsub)
      have h3t : 3 * tail ≤ s * tail := Nat.mul_le_mul_right tail hs_ge3
      rw [hunion_eq] at hcard
      have htail_eq : tail = r - 4 := rfl
      rw [htail_eq] at hcard h3t
      omega
  refine le_localTransversalBound_of_witness H hu hl ?_
  intro b' hb' ⟨S, hSb, hShit⟩
  have hS_le : S.card ≤ 3 := Nat.le_trans hSb (Nat.le_of_lt_succ hb')
  have hpick : ∀ i : Fin 13, ∃ a : Fin 13, a ∈ pg23Line i := fun i ↦
    Finset.card_pos.mp (by rw [pg23Line_card i]; omega)
  choose pickLine hpick_mem using hpick
  let toCore (x : Fin n) : Fin 13 :=
    if hx : x.val < 13 then ⟨x.val, hx⟩
    else if hidx : (x.val - 13) / tail < 13 then
      pickLine ⟨(x.val - 13) / tail, hidx⟩
    else ⟨0, by omega⟩
  let T : Finset (Fin 13) := S.image toCore
  have hT_le : T.card ≤ 3 := Finset.card_image_le.trans hS_le
  have hmiss : ∃ i : Fin 13, ∀ a ∈ T, a ∉ pg23Line i := by
    by_cases hT0 : T.card = 0
    · exact ⟨0, fun a ha ↦ by rw [Finset.card_eq_zero.mp hT0] at ha; simp at ha⟩
    · by_cases hT1 : T.card = 1
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hT1
        obtain ⟨i, hxi, _, _⟩ := pg23_no_tau_three x x x
        exact ⟨i, fun a ha ↦ by rw [hx, Finset.mem_singleton] at ha; exact ha ▸ hxi⟩
      · by_cases hT2 : T.card = 2
        · obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.mp hT2
          obtain ⟨i, hxi, hyi, _⟩ := pg23_no_tau_three x y y
          exact ⟨i, fun a ha ↦ by
            rw [hxy] at ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact hxi
            · exact (Finset.mem_singleton.mp ha') ▸ hyi⟩
        · obtain ⟨x, y, z, _, _, _, hxyz⟩ := Finset.card_eq_three.mp (by omega : T.card = 3)
          obtain ⟨i, hxi, hyi, hzi⟩ := pg23_no_tau_three x y z
          exact ⟨i, fun a ha ↦ by
            rw [hxyz] at ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · exact hxi
            · exact hyi
            · exact hzi⟩
  obtain ⟨i, hi_miss⟩ := hmiss
  obtain ⟨x, hxS, hxe⟩ := hShit (edge i) (Finset.mem_image_of_mem edge (Finset.mem_univ i))
  rcases Finset.mem_union.mp hxe with hxc | hxt
  · rcases Finset.mem_map.mp hxc with ⟨a, ha, rfl⟩
    have hlt : (coreEmb a).val < 13 := by simp [coreEmb]
    have hto : toCore (coreEmb a) = a := by
      simp only [toCore, hlt, ↓reduceDIte]
      exact Fin.ext (by simp [coreEmb])
    exact hi_miss a (hto ▸ Finset.mem_image_of_mem toCore hxS) ha
  · have h1 := (Finset.mem_filter.mp hxt).2.1
    have h2 := (Finset.mem_filter.mp hxt).2.2
    have ht_pos : 0 < tail := by
      by_contra h0
      have ht0 : tail = 0 := by omega
      rw [ht0] at h1 h2
      omega
    have hdiv : (x.val - 13) / tail = i.val := by
      have ha : i.val * tail ≤ x.val - 13 := by omega
      have hb : x.val - 13 < (i.val + 1) * tail := by
        have : (i.val + 1) * tail = i.val * tail + tail := by ring
        omega
      exact Nat.div_eq_of_lt_le ha hb
    have hge : ¬ x.val < 13 := by omega
    have hidx_lt : (x.val - 13) / tail < 13 := by rw [hdiv]; exact i.isLt
    have hidx_eq : (⟨(x.val - 13) / tail, hidx_lt⟩ : Fin 13) = i := Fin.ext hdiv
    have hto : toCore x = pickLine i := by
      simp only [toCore, hge, ↓reduceDIte, hidx_lt, hidx_eq]
    exact hi_miss (toCore x) (Finset.mem_image_of_mem toCore hxS) (hto ▸ hpick_mem i)

/-- Helper cast for `m^2 + m - 1` into `ℤ`. -/
private lemma cast_sq_add_sub_one {m : ℕ} (hm : 1 ≤ m) :
    ((m ^ 2 + m - 1 : ℕ) : ℤ) = (m : ℤ) ^ 2 + m - 1 := by
  have h1 : 1 ≤ m ^ 2 + m := by nlinarith
  rw [Nat.cast_sub h1]
  push_cast
  ring

/-- General complete-core lower bound for `K_{(j+1)k+1}^{(jk+1)}` plus disjoint tails:
for `k ≥ 1`, `j ≥ max 2 (k - 1)`, `r ≥ 2 * j * k + 1`, and
`v + j + 1 + (j^2 + j - 1) * k < (j + 2) * r`, we have `k + 1 ≤ localTransversalBound r v 1`. -/
theorem general_complete_core_lower_bound {r v k j : ℕ} (hk : 1 ≤ k)
    (hj2 : 2 ≤ j) (hjk : k - 1 ≤ j) (hr : 2 * j * k + 1 ≤ r)
    (hv : v + j + 1 + (j ^ 2 + j - 1) * k < (j + 2) * r) :
    ((k + 1 : ℕ) : ℕ∞) ≤ localTransversalBound r v 1 := by
  let p := j * k + 1
  have hp_le_r : p ≤ r := by dsimp [p]; nlinarith
  refine complete_core_lower_bound (k := k) (p := p) hk (by omega) hp_le_r ?_
  intro s u hs hu hpU hge
  have hs_ge_j2 : j + 2 ≤ s := by
    by_contra hlt
    have hs_le : s ≤ j + 1 := by omega
    have h1 : s * p ≤ (s - 1) * (p + k) := hge.trans (Nat.mul_le_mul_left (s - 1) hu)
    dsimp only [p] at h1
    have h1z : (s : ℤ) * ((j : ℤ) * k + 1) ≤ ((s : ℤ) - 1) * ((j : ℤ) * k + 1 + k) := by
      have : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
      have hcast : ((s * (j * k + 1) : ℕ) : ℤ) ≤ (((s - 1) * (j * k + 1 + k) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr h1
      push_cast [this] at hcast
      exact hcast
    nlinarith
  have hsub_j : ((j ^ 2 + j - 1 : ℕ) : ℤ) = (j : ℤ) ^ 2 + j - 1 :=
    cast_sq_add_sub_one (by omega)
  by_cases hse : s = j + 2
  · subst hse
    have hu_ge : (j + 1) * k + 1 ≤ u := by
      dsimp only [p] at hge
      have hgez : ((j : ℤ) + 2) * ((j : ℤ) * k + 1) ≤ ((j : ℤ) + 1) * (u : ℤ) := by
        have hcast : (((j + 2) * (j * k + 1) : ℕ) : ℤ) ≤ (((j + 2 - 1) * u : ℕ) : ℤ) :=
          Int.ofNat_le.mpr hge
        have hsub : j + 2 - 1 = j + 1 := by omega
        rw [hsub] at hcast
        push_cast at hcast
        exact hcast
      have hguz : ((j : ℤ) + 1) * k + 1 ≤ (u : ℤ) := by
        by_contra hlt_u
        have hle_u : (u : ℤ) ≤ ((j : ℤ) + 1) * k := by omega
        have hjk_z : (k : ℤ) - 1 ≤ j := by omega
        nlinarith
      exact_mod_cast hguz
    have htail_eq : r - p = r - (j * k + 1) := rfl
    rw [htail_eq]
    have hsub_r : ((r - (j * k + 1) : ℕ) : ℤ) = (r : ℤ) - ((j : ℤ) * k + 1) := by
      rw [Nat.cast_sub (by dsimp only [p] at hp_le_r; exact hp_le_r)]; push_cast; ring
    have hv_z : (v : ℤ) + j + 1 + ((j : ℤ) ^ 2 + j - 1) * k < ((j : ℤ) + 2) * r := by
      have := Int.ofNat_lt.mpr hv
      push_cast [hsub_j] at this
      linarith
    have hu_z : ((j : ℤ) + 1) * k + 1 ≤ u := by exact_mod_cast hu_ge
    have hgoal_z : (v : ℤ) + 1 ≤ (u : ℤ) + ((j : ℤ) + 2) * ((r : ℤ) - ((j : ℤ) * k + 1)) := by
      nlinarith
    have : ((v + 1 : ℕ) : ℤ) ≤ ((u + (j + 2) * (r - (j * k + 1)) : ℕ) : ℤ) := by
      push_cast [hsub_r]; linarith
    exact_mod_cast this
  · have hs_ge_j3 : j + 3 ≤ s := by omega
    have htail_eq : r - p = r - (j * k + 1) := rfl
    have hmult : (j + 3) * (r - (j * k + 1)) ≤ s * (r - (j * k + 1)) := by
      exact Nat.mul_le_mul_right _ hs_ge_j3
    rw [htail_eq]
    have hsub_r : ((r - (j * k + 1) : ℕ) : ℤ) = (r : ℤ) - ((j : ℤ) * k + 1) := by
      rw [Nat.cast_sub (by dsimp only [p] at hp_le_r; exact hp_le_r)]; push_cast; ring
    have hv_z : (v : ℤ) + j + 1 + ((j : ℤ) ^ 2 + j - 1) * k < ((j : ℤ) + 2) * r := by
      have := Int.ofNat_lt.mpr hv
      push_cast [hsub_j] at this
      linarith
    have hpU_z : (j : ℤ) * k + 1 ≤ u := by dsimp only [p] at hpU; exact_mod_cast hpU
    have hr_z : 2 * (j : ℤ) * k + 1 ≤ r := by exact_mod_cast hr
    have hmult_z :
        ((j : ℤ) + 3) * ((r : ℤ) - ((j : ℤ) * k + 1)) ≤
          (s : ℤ) * ((r : ℤ) - ((j : ℤ) * k + 1)) := by
      have := Int.ofNat_le.mpr hmult
      push_cast [hsub_r] at this
      exact this
    have hgoal_z : (v : ℤ) + 1 ≤ (u : ℤ) + (s : ℤ) * ((r : ℤ) - ((j : ℤ) * k + 1)) := by
      nlinarith
    have : ((v + 1 : ℕ) : ℤ) ≤ ((u + s * (r - (j * k + 1)) : ℕ) : ℤ) := by
      push_cast [hsub_r]; linarith
    exact_mod_cast this

/-- Discrete concavity of `L_j(r, k) = (j + 2) * r - (j^2 + j - 1) * k - j - 1`:
if the bound holds at `jstar = max (max 2 (k - 1)) ((r - 1) / (2 * k))`, then it holds for
all `j ≥ max 2 (k - 1)`. -/
private theorem master_ineq_of_jstar {r v k j jstar : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r)
    (hj_ge : max 2 (k - 1) ≤ j)
    (hjs_def : jstar = max (max 2 (k - 1)) ((r - 1) / (2 * k)))
    (hstar : (jstar + 2) * r ≤ (jstar ^ 2 + jstar - 1) * k + v + jstar + 1) :
    (j + 2) * r ≤ (j ^ 2 + j - 1) * k + v + j + 1 := by
  let q := (r - 1) / (2 * k)
  have hq_le : 2 * k * q ≤ r - 1 := Nat.mul_div_le (r - 1) (2 * k)
  have hq_gt : r - 1 < 2 * k * (q + 1) := by
    have hdm := Nat.div_add_mod (r - 1) (2 * k)
    have hml := Nat.mod_lt (r - 1) (by omega : 0 < 2 * k)
    have hmul : 2 * k * (q + 1) = 2 * k * q + 2 * k := by ring
    dsimp only [q] at hmul ⊢
    omega
  have hj2 : 2 ≤ j := le_trans (le_max_left 2 (k - 1)) hj_ge
  have hjs2 : 2 ≤ jstar := by
    rw [hjs_def]
    exact le_trans (le_max_left 2 (k - 1)) (le_max_left _ _)
  have hq_le_js : q ≤ jstar := by rw [hjs_def]; exact le_max_right _ _
  have hjs_z : (jstar : ℤ) = jstar := rfl
  have hdiff : ((j : ℤ) + 2) * r - ((j : ℤ) ^ 2 + j - 1) * k - j - 1 ≤
      ((jstar : ℤ) + 2) * r - ((jstar : ℤ) ^ 2 + jstar - 1) * k - jstar - 1 := by
    have hfact :
        (((jstar : ℤ) + 2) * r - ((jstar : ℤ) ^ 2 + jstar - 1) * k - jstar - 1) -
        (((j : ℤ) + 2) * r - ((j : ℤ) ^ 2 + j - 1) * k - j - 1) =
        ((jstar : ℤ) - j) * ((r : ℤ) - 1 - ((jstar : ℤ) + j + 1) * k) := by ring
    have hq_le_z : 2 * (k : ℤ) * q ≤ (r : ℤ) - 1 := by
      have := Int.ofNat_le.mpr hq_le
      rw [Nat.cast_sub hr1] at this; push_cast at this; linarith
    have hq_gt_z : (r : ℤ) - 1 < 2 * (k : ℤ) * ((q : ℤ) + 1) := by
      have := Int.ofNat_lt.mpr hq_gt
      rw [Nat.cast_sub hr1] at this; push_cast at this; linarith
    rcases le_or_gt j jstar with hle | hgt
    · by_cases heq : j = jstar
      · subst heq; linarith
      · have hj_lt : j < jstar := Nat.lt_of_le_of_ne hle heq
        have hjs_eq : jstar = q := by
          have : max (max 2 (k - 1)) q = q := by
            rcases max_choice (max 2 (k - 1)) q with h | h
            · omega
            · exact h
          rw [hjs_def]; exact this
        have hsum_le : (jstar : ℤ) + j + 1 ≤ 2 * (q : ℤ) := by
          have : jstar + j + 1 ≤ 2 * q := by omega
          exact_mod_cast this
        have hnonneg : 0 ≤ (r : ℤ) - 1 - ((jstar : ℤ) + j + 1) * k := by nlinarith
        have hdj : (0 : ℤ) ≤ (jstar : ℤ) - j := by omega
        nlinarith
    · have hsum_ge : 2 * ((q : ℤ) + 1) ≤ (jstar : ℤ) + j + 1 := by
        have : 2 * (q + 1) ≤ jstar + j + 1 := by omega
        exact_mod_cast this
      have hnonpos : (r : ℤ) - 1 - ((jstar : ℤ) + j + 1) * k ≤ 0 := by nlinarith
      have hdj : (jstar : ℤ) - j ≤ 0 := by omega
      nlinarith
  have hsub_js : ((jstar ^ 2 + jstar - 1 : ℕ) : ℤ) = (jstar : ℤ) ^ 2 + jstar - 1 :=
    cast_sq_add_sub_one (by omega)
  have hsub_j : ((j ^ 2 + j - 1 : ℕ) : ℤ) = (j : ℤ) ^ 2 + j - 1 :=
    cast_sq_add_sub_one (by omega)
  have hstar_z : ((jstar : ℤ) + 2) * r ≤ ((jstar : ℤ) ^ 2 + jstar - 1) * k + v + jstar + 1 := by
    have := Int.ofNat_le.mpr hstar
    push_cast [hsub_js] at this
    linarith
  have hgoal_z : ((j : ℤ) + 2) * r ≤ ((j : ℤ) ^ 2 + j - 1) * k + v + j + 1 := by linarith
  have : ((j + 2) * r : ℤ) ≤ (((j ^ 2 + j - 1) * k + v + j + 1 : ℕ) : ℤ) := by
    push_cast [hsub_j]; linarith
  exact_mod_cast this

/-- Exact two-parameter phase threshold theorem for all `k ≥ 1` and `r ≥ max 3 (2*k^2 - 2*k + 1)`. -/
theorem exact_phase_threshold_iff {r v k : ℕ} (hk : 1 ≤ k)
    (hr : max 3 (2 * k ^ 2 - 2 * k + 1) ≤ r) :
    localTransversalBound r v 1 ≤ (k : ℕ∞) ↔
      3 * r - 3 ≤ v ∧
        ∀ j : ℕ, 2 ≤ j → j ≤ r → (j + 2) * r ≤ (j ^ 2 + j - 1) * k + v + j + 1 := by
  have hr3 : 3 ≤ r := (le_max_left _ _).trans hr
  have hrk : 2 * k ^ 2 - 2 * k + 1 ≤ r := (le_max_right _ _).trans hr
  constructor
  · intro hle
    have hv3 : 3 * r - 3 ≤ v := by
      by_cases hk1 : k = 1
      · subst hk1
        by_contra hlt
        have hq : 3 * r - 3 ≤ (r + 2) ^ 2 / 4 := by
          have : 4 * (3 * r - 3) ≤ (r + 2) ^ 2 := by
            have h1 : 3 ≤ 3 * r := by omega
            have h2 : ((4 * (3 * r - 3) : ℕ) : ℤ) ≤ (((r + 2) ^ 2 : ℕ) : ℤ) := by
              rw [Nat.cast_mul, Nat.cast_sub h1]; push_cast
              nlinarith [sq_nonneg ((r : ℤ) - 4)]
            exact_mod_cast h2
          omega
        have h2 := two_le_localTransversalBound_of_lt_quad hr3 (by omega : v < (r + 2) ^ 2 / 4)
        have : (2 : ℕ∞) ≤ 1 := h2.trans hle
        exact absurd this (by decide)
      · by_cases hk2 : k = 2
        · subst hk2
          by_contra hlt
          have h3 := three_le_localTransversalBound_three_mul_sub_four hr3
          have hanti := localTransversalBound_anti_v (r := r) (a := 1) (v₁ := v) (v₂ := 3 * r - 4) (by omega)
          have : (3 : ℕ∞) ≤ 2 := (h3.trans hanti).trans hle
          exact absurd this (by decide)
        · by_cases hk3 : k = 3
          · subst hk3
            by_contra hlt
            have h4 := four_le_localTransversalBound_three_mul_sub_four (r := r) (by omega)
            have hanti := localTransversalBound_anti_v (r := r) (a := 1) (v₁ := v) (v₂ := 3 * r - 4) (by omega)
            have : (4 : ℕ∞) ≤ 3 := (h4.trans hanti).trans hle
            exact absurd this (by decide)
          · have hk4 : 4 ≤ k := by omega
            have hbig_km : 2 * (k - 1) * k + 1 ≤ r := by
              have hsub_k : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
              have hrk_z : 2 * (k : ℤ) ^ 2 - 2 * k + 1 ≤ r := by
                have := Int.ofNat_le.mpr hrk
                rw [Nat.cast_add, Nat.cast_sub (by nlinarith : 2 * k ≤ 2 * k ^ 2)] at this
                push_cast at this; linarith
              have : ((2 * (k - 1) * k + 1 : ℕ) : ℤ) ≤ r := by
                push_cast [hsub_k]; linarith
              exact_mod_cast this
            have hkm_bound : (k - 1 + 2) * r ≤ ((k - 1) ^ 2 + (k - 1) - 1) * k + v + (k - 1) + 1 := by
              by_contra hlt
              push Not at hlt
              have hlb := general_complete_core_lower_bound (r := r) (v := v) (k := k) (j := k - 1)
                hk (by omega) le_rfl hbig_km (by omega)
              have : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hlb.trans hle
              exact absurd (by exact_mod_cast this : k + 1 ≤ k) (by omega)
            have hsub_km : (((k - 1) ^ 2 + (k - 1) - 1 : ℕ) : ℤ) = ((k : ℤ) - 1) ^ 2 + ((k : ℤ) - 1) - 1 := by
              rw [cast_sq_add_sub_one (by omega)]
              have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
              rw [this]
            have hsub_k : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
            have hrk_z : 2 * (k : ℤ) ^ 2 - 2 * k + 1 ≤ r := by
              have := Int.ofNat_le.mpr hrk
              rw [Nat.cast_add, Nat.cast_sub (by nlinarith : 2 * k ≤ 2 * k ^ 2)] at this
              push_cast at this; linarith
            have hkm_z : ((k : ℤ) + 1) * r ≤ ((k : ℤ) ^ 2 - k - 1) * k + v + k := by
              have := Int.ofNat_le.mpr hkm_bound
              push_cast [hsub_km, hsub_k] at this
              nlinarith
            have hv3_z : (3 : ℤ) * r - 3 ≤ v := by
              have hk4_z : (4 : ℤ) ≤ k := by exact_mod_cast hk4
              have hprod1 : 0 ≤ ((k : ℤ) - 2) * ((r : ℤ) - (2 * (k : ℤ) ^ 2 - 2 * k + 1)) := by nlinarith
              have hprod2 : 0 ≤ ((k : ℤ) - 4) * ((k : ℤ) ^ 2 - k - 1) + (k + 1) := by nlinarith
              nlinarith
            have : ((3 * r - 3 : ℕ) : ℤ) ≤ v := by
              rw [Nat.cast_sub (by omega : 3 ≤ 3 * r)]; push_cast; linarith
            exact_mod_cast this
    refine ⟨hv3, fun j hj2 _hjr ↦ ?_⟩
    let jstar := max (max 2 (k - 1)) ((r - 1) / (2 * k))
    have hjs2 : 2 ≤ jstar := le_trans (le_max_left 2 (k - 1)) (le_max_left _ _)
    have hjsk : k - 1 ≤ jstar := le_trans (le_max_right 2 (k - 1)) (le_max_left _ _)
    have hjs_bound : (jstar + 2) * r ≤ (jstar ^ 2 + jstar - 1) * k + v + jstar + 1 := by
      by_contra hlt
      push Not at hlt
      by_cases hbig : 2 * jstar * k + 1 ≤ r
      · have hlb := general_complete_core_lower_bound (r := r) (v := v) (k := k) (j := jstar)
          hk hjs2 hjsk hbig (by omega)
        have : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hlb.trans hle
        exact absurd (by exact_mod_cast this : k + 1 ≤ k) (by omega)
      · have hq_le : 2 * ((r - 1) / (2 * k)) * k + 1 ≤ r := by
          have := Nat.mul_div_le (r - 1) (2 * k)
          have hcomm : 2 * ((r - 1) / (2 * k)) * k = 2 * k * ((r - 1) / (2 * k)) := by ring
          omega
        have hk_small : k = 1 ∨ k = 2 := by
          by_contra hk3
          have hkge3 : 3 ≤ k := by omega
          have hkm : max 2 (k - 1) = k - 1 := max_eq_right (by omega)
          have hbig_km : 2 * (k - 1) * k + 1 ≤ r := by
            have hsub_k : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
            have hrk_z : 2 * (k : ℤ) ^ 2 - 2 * k + 1 ≤ r := by
              have := Int.ofNat_le.mpr hrk
              rw [Nat.cast_add, Nat.cast_sub (by nlinarith : 2 * k ≤ 2 * k ^ 2)] at this
              push_cast at this; linarith
            have : ((2 * (k - 1) * k + 1 : ℕ) : ℤ) ≤ r := by push_cast [hsub_k]; linarith
            exact_mod_cast this
          have hbig' : 2 * jstar * k + 1 ≤ r := by
            dsimp only [jstar]
            rw [hkm]
            rcases max_choice (k - 1) ((r - 1) / (2 * k)) with h | h <;> rw [h]
            · exact hbig_km
            · exact hq_le
          exact hbig hbig'
        have hjs_eq2 : jstar = 2 := by
          have hkm : max 2 (k - 1) = 2 := max_eq_left (by omega)
          have hdef : jstar = max 2 ((r - 1) / (2 * k)) := by dsimp only [jstar]; rw [hkm]
          rcases max_choice 2 ((r - 1) / (2 * k)) with h | h
          · rw [hdef, h]
          · exfalso; apply hbig; rw [hdef, h]; exact hq_le
        rw [hjs_eq2] at hlt hbig
        rcases hk_small with rfl | rfl <;> omega
    by_cases hj_ge : max 2 (k - 1) ≤ j
    · exact master_ineq_of_jstar hk (by omega) hj_ge rfl hjs_bound
    · -- j < k - 1 (only when k ≥ 4), directly compare L_j with L_{k-1} over ℤ.
      have hkm_bound : (k - 1 + 2) * r ≤ ((k - 1) ^ 2 + (k - 1) - 1) * k + v + (k - 1) + 1 :=
        master_ineq_of_jstar hk (by omega) (max_le (by omega) le_rfl) rfl hjs_bound
      have hsub_km : (((k - 1) ^ 2 + (k - 1) - 1 : ℕ) : ℤ) = ((k : ℤ) - 1) ^ 2 + ((k : ℤ) - 1) - 1 := by
        rw [cast_sq_add_sub_one (by omega)]
        have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        rw [this]
      have hsub_k : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hsub_j : ((j ^ 2 + j - 1 : ℕ) : ℤ) = (j : ℤ) ^ 2 + j - 1 :=
        cast_sq_add_sub_one (by omega)
      have hrk_z : 2 * (k : ℤ) ^ 2 - 2 * k + 1 ≤ r := by
        have := Int.ofNat_le.mpr hrk
        rw [Nat.cast_add, Nat.cast_sub (by nlinarith : 2 * k ≤ 2 * k ^ 2)] at this
        push_cast at this; linarith
      have hkm_z : ((k : ℤ) - 1 + 2) * r ≤ (((k : ℤ) - 1) ^ 2 + ((k : ℤ) - 1) - 1) * k + v + ((k : ℤ) - 1) + 1 := by
        have := Int.ofNat_le.mpr hkm_bound
        push_cast [hsub_km, hsub_k] at this; linarith
      have hj_lt : (j : ℤ) ≤ (k : ℤ) - 2 := by omega
      have hdiff_id :
          (((k : ℤ) - 1 + 2) * r - (((k : ℤ) - 1) ^ 2 + ((k : ℤ) - 1) - 1) * k - ((k : ℤ) - 1) - 1) -
          (((j : ℤ) + 2) * r - ((j : ℤ) ^ 2 + j - 1) * k - j - 1) =
          ((k : ℤ) - 1 - j) * ((r : ℤ) - 1 - ((k : ℤ) + j) * k) := by ring
      have hf1 : 0 ≤ (k : ℤ) - 1 - j := by linarith
      have hf2 : 0 ≤ (r : ℤ) - 1 - ((k : ℤ) + j) * k := by
        have hk_pos : (0 : ℤ) ≤ k := by exact_mod_cast Nat.zero_le k
        have hkj : ((k : ℤ) + j) * k ≤ (2 * (k : ℤ) - 2) * k :=
          mul_le_mul_of_nonneg_right (by linarith) hk_pos
        linarith
      have hnonneg : 0 ≤ ((k : ℤ) - 1 - j) * ((r : ℤ) - 1 - ((k : ℤ) + j) * k) :=
        mul_nonneg hf1 hf2
      have hgoal_z : ((j : ℤ) + 2) * r ≤ ((j : ℤ) ^ 2 + j - 1) * k + v + j + 1 := by linarith
      have : ((j + 2) * r : ℤ) ≤ (((j ^ 2 + j - 1) * k + v + j + 1 : ℕ) : ℤ) := by
        push_cast [hsub_j]; linarith
      exact_mod_cast this
  · rintro ⟨hv3, hall⟩
    refine localTransversalBound_le_of_master hr3 hk hv3 ?_
    intro j hj2
    by_cases hjr : j ≤ r
    · exact hall j hj2 hjr
    · have hj2_z : (2 : ℤ) ≤ j := by exact_mod_cast hj2
      have hle_z : ((j : ℤ) + 2) * r ≤ ((j : ℤ) ^ 2 + j - 1) * k + v + j + 1 := by
        have hk_z : (1 : ℤ) ≤ k := by exact_mod_cast hk
        have hjr_z : (r : ℤ) < j := by exact_mod_cast lt_of_not_ge hjr
        nlinarith [sq_nonneg ((j : ℤ) - 2)]
      have hsub : ((j ^ 2 + j - 1 : ℕ) : ℤ) = (j : ℤ) ^ 2 + j - 1 :=
        cast_sq_add_sub_one (by omega)
      have : ((j + 2) * r : ℤ) ≤ (((j ^ 2 + j - 1) * k + v + j + 1 : ℕ) : ℤ) := by
        push_cast [hsub]; linarith
      exact_mod_cast this

/-- Exact threshold for `localTransversalBound r v 1 ≤ 2` for all `r ≥ 4`. -/
theorem two_transversal_threshold_iff {r v : ℕ} (hr : 4 ≤ r) :
    localTransversalBound r v 1 ≤ 2 ↔ max (3 * r - 3) ((r + 5) ^ 2 / 8 - 1) ≤ v := by
  have hiff_eq : (max (3 * r - 3) ((r + 5) ^ 2 / 8 - 1) ≤ v) ↔
      (3 * r - 3 ≤ v ∧ ∀ j : ℕ, 2 ≤ j → (j + 2) * r ≤ (j ^ 2 + j - 1) * 2 + v + j + 1) := by
    constructor
    · intro h
      have hv3 : 3 * r - 3 ≤ v := (le_max_left _ _).trans h
      have hvq : (r + 5) ^ 2 / 8 - 1 ≤ v := (le_max_right _ _).trans h
      refine ⟨hv3, fun j hj2 ↦ ?_⟩
      -- Exact quadratic completion:
      --   8 * ((j + 2) * r) + 8 + (r - 4 * j - 3)^2 = 8 * ((j^2 + j - 1) * 2 + j + 1) + (r + 5)^2
      have hsub : ((j ^ 2 + j - 1 : ℕ) : ℤ) = (j : ℤ) ^ 2 + j - 1 :=
        cast_sq_add_sub_one (by omega)
      have h8id :
          8 * (((j : ℤ) + 2) * r) + 8 + ((r : ℤ) - 4 * j - 3) ^ 2 =
            8 * (((j : ℤ) ^ 2 + j - 1) * 2 + j + 1) + ((r : ℤ) + 5) ^ 2 := by ring
      have h8z :
          ((8 * ((j + 2) * r) + 8 : ℕ) : ℤ) ≤
            ((8 * ((j ^ 2 + j - 1) * 2 + j + 1) + (r + 5) ^ 2 : ℕ) : ℤ) := by
        push_cast [hsub]
        nlinarith [sq_nonneg ((r : ℤ) - 4 * j - 3)]
      have h8n : 8 * ((j + 2) * r) + 8 ≤ 8 * ((j ^ 2 + j - 1) * 2 + j + 1) + (r + 5) ^ 2 :=
        Nat.cast_le.mp h8z
      omega
    · rintro ⟨hv3, hall⟩
      refine max_le hv3 ?_
      by_cases hr8 : r ≤ 8
      · have hr_cases : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;> omega
      · let j := (r - 1) / 4
        have hj2 : 2 ≤ j := by dsimp [j]; omega
        have hj := hall j hj2
        have hrem : (r + 5) ^ 2 / 8 - 1 + ((j ^ 2 + j - 1) * 2 + j + 1) = (j + 2) * r := by
          have hr_cases : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
          rcases hr_cases with hm | hm | hm | hm
          · obtain ⟨q, hq⟩ : ∃ q, r = 4 * q := ⟨r / 4, by omega⟩
            have hjq : j = q - 1 := by dsimp [j]; omega
            have hq3 : 3 ≤ q := by omega
            rw [hjq, hq]
            have hdiv : (4 * q + 5) ^ 2 / 8 = 2 * q ^ 2 + 5 * q + 3 := by
              have : (4 * q + 5) ^ 2 = (2 * q ^ 2 + 5 * q + 3) * 8 + 1 := by ring
              omega
            rw [hdiv]
            have hsub_qm : (((q - 1) ^ 2 + (q - 1) - 1 : ℕ) : ℤ) = ((q : ℤ) - 1) ^ 2 + ((q : ℤ) - 1) - 1 := by
              rw [cast_sq_add_sub_one (by omega)]
              have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
              rw [this]
            have hsub_q : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
            apply Nat.cast_injective (R := ℤ)
            push_cast [show 1 ≤ 2 * q ^ 2 + 5 * q + 3 by omega, hsub_qm, hsub_q]
            ring
          · obtain ⟨q, hq⟩ : ∃ q, r = 4 * q + 1 := ⟨r / 4, by omega⟩
            have hjq : j = q := by dsimp [j]; omega
            have hq2 : 2 ≤ q := by omega
            rw [hjq, hq]
            have hdiv : (4 * q + 1 + 5) ^ 2 / 8 = 2 * q ^ 2 + 6 * q + 4 := by
              have : (4 * q + 1 + 5) ^ 2 = (2 * q ^ 2 + 6 * q + 4) * 8 + 4 := by ring
              omega
            rw [hdiv]
            have hsub_q : ((q ^ 2 + q - 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 + q - 1 :=
              cast_sq_add_sub_one (by omega)
            apply Nat.cast_injective (R := ℤ)
            push_cast [show 1 ≤ 2 * q ^ 2 + 6 * q + 4 by omega, hsub_q]
            ring
          · obtain ⟨q, hq⟩ : ∃ q, r = 4 * q + 2 := ⟨r / 4, by omega⟩
            have hjq : j = q := by dsimp [j]; omega
            have hq2 : 2 ≤ q := by omega
            rw [hjq, hq]
            have hdiv : (4 * q + 2 + 5) ^ 2 / 8 = 2 * q ^ 2 + 7 * q + 6 := by
              have : (4 * q + 2 + 5) ^ 2 = (2 * q ^ 2 + 7 * q + 6) * 8 + 1 := by ring
              omega
            rw [hdiv]
            have hsub_q : ((q ^ 2 + q - 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 + q - 1 :=
              cast_sq_add_sub_one (by omega)
            apply Nat.cast_injective (R := ℤ)
            push_cast [show 1 ≤ 2 * q ^ 2 + 7 * q + 6 by omega, hsub_q]
            ring
          · obtain ⟨q, hq⟩ : ∃ q, r = 4 * q + 3 := ⟨r / 4, by omega⟩
            have hjq : j = q := by dsimp [j]; omega
            have hq2 : 2 ≤ q := by omega
            rw [hjq, hq]
            have hdiv : (4 * q + 3 + 5) ^ 2 / 8 = 2 * q ^ 2 + 8 * q + 8 := by
              have : (4 * q + 3 + 5) ^ 2 = (2 * q ^ 2 + 8 * q + 8) * 8 + 0 := by ring
              omega
            rw [hdiv]
            have hsub_q : ((q ^ 2 + q - 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 + q - 1 :=
              cast_sq_add_sub_one (by omega)
            apply Nat.cast_injective (R := ℤ)
            push_cast [show 1 ≤ 2 * q ^ 2 + 8 * q + 8 by omega, hsub_q]
            ring
        omega
  rw [hiff_eq]
  constructor
  · intro hle
    have hv3 : 3 * r - 3 ≤ v := by
      by_contra hlt
      have h3 := three_le_localTransversalBound_three_mul_sub_four (r := r) (by omega)
      have hanti := localTransversalBound_anti_v (r := r) (a := 1) (v₁ := v) (v₂ := 3 * r - 4) (by omega)
      have : (3 : ℕ∞) ≤ 2 := (h3.trans hanti).trans hle
      exact absurd this (by decide)
    let jstar := max 2 ((r - 1) / 4)
    have hjs_bound : (jstar + 2) * r ≤ (jstar ^ 2 + jstar - 1) * 2 + v + jstar + 1 := by
      by_cases hr8 : r ≤ 8
      · have hjs2 : jstar = 2 := by dsimp [jstar]; omega
        rw [hjs2]; omega
      · have hjs_eq : jstar = (r - 1) / 4 := by dsimp [jstar]; omega
        have hbig : 4 * jstar + 1 ≤ r := by rw [hjs_eq]; omega
        by_contra hlt
        push Not at hlt
        have hlb := general_complete_core_lower_bound (r := r) (v := v) (k := 2) (j := jstar)
          (by decide) (le_max_left _ _) (by omega) (by omega) (by omega)
        have : (3 : ℕ∞) ≤ 2 := hlb.trans hle
        exact absurd this (by decide)
    refine ⟨hv3, fun j hj2 ↦ ?_⟩
    exact master_ineq_of_jstar (k := 2) (jstar := jstar) (by decide) (by omega)
      (by simpa using hj2) (by simp [jstar]) hjs_bound
  · rintro ⟨hv3, hall⟩
    exact localTransversalBound_le_of_master (by omega : 3 ≤ r) (by decide : 1 ≤ 2) hv3 hall

end Erdos616
