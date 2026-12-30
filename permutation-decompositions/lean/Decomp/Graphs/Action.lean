module

public import Mathlib
public import Decomp.Statement

@[expose] public section

/-!
# The symmetric group on the `k`-subsets of a `v`-set

`dis X Y = |X \ Y|` is the exchange distance of two `k`-subsets. The symmetric group is transitive on the pairs at a given
distance, and the average of a function over the group is its average over these pairs.
-/

namespace Decomp.Graphs

open Finset

variable {v k : ℕ}

/-- The exchange distance. -/
def dis (X Y : Subsets v k) : ℕ := (X.1 \ Y.1).card

/-- The image of a subset under a permutation of the points. -/
def act (σ : Equiv.Perm (Fin v)) (X : Subsets v k) : Subsets v k :=
  ⟨X.1.map σ.toEmbedding, by rw [card_map, X.2]⟩

lemma mem_act (σ : Equiv.Perm (Fin v)) (X : Subsets v k) (i : Fin v) : σ i ∈ (act σ X).1 ↔ i ∈ X.1 := by
  simp [act]

lemma mem_act' (σ : Equiv.Perm (Fin v)) (X : Subsets v k) (i : Fin v) : i ∈ (act σ X).1 ↔ σ.symm i ∈ X.1 := by
  have h := mem_act σ X (σ.symm i)
  rwa [Equiv.apply_symm_apply] at h

lemma act_mul (σ τ : Equiv.Perm (Fin v)) (X : Subsets v k) : act (σ * τ) X = act σ (act τ X) := by
  ext i
  rw [mem_act', mem_act', mem_act']
  rfl

lemma act_one (X : Subsets v k) : act 1 X = X := by
  ext i
  rw [mem_act']
  rfl

/-- A permutation of the points permutes the subsets. -/
def actEquiv (σ : Equiv.Perm (Fin v)) : Subsets v k ≃ Subsets v k where
  toFun := act σ
  invFun := act σ⁻¹
  left_inv X := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv X := by rw [← act_mul, mul_inv_cancel, act_one]

lemma act_injective (σ : Equiv.Perm (Fin v)) : Function.Injective (act σ : Subsets v k → Subsets v k) :=
  (actEquiv σ).injective

lemma dis_act (σ : Equiv.Perm (Fin v)) (X Y : Subsets v k) : dis (act σ X) (act σ Y) = dis X Y := by
  have : (act σ X).1 \ (act σ Y).1 = (X.1 \ Y.1).map σ.toEmbedding := by
    ext i
    rw [mem_sdiff, mem_act', mem_act']
    simp [Equiv.eq_symm_apply, and_comm, ← Equiv.symm_apply_eq]
  rw [dis, this, card_map, dis]

lemma dis_add_inter (X Y : Subsets v k) : dis X Y + (X.1 ∩ Y.1).card = k := by
  rw [dis, card_sdiff_add_card_inter, X.2]

lemma dis_comm (X Y : Subsets v k) : dis X Y = dis Y X := by
  have h1 := dis_add_inter X Y
  have h2 := dis_add_inter Y X
  rw [inter_comm] at h2
  omega

lemma dis_le (X Y : Subsets v k) : dis X Y ≤ k := by
  have h1 := dis_add_inter X Y
  omega

lemma dis_eq_zero {X Y : Subsets v k} : dis X Y = 0 ↔ X = Y := by
  constructor
  · intro h
    rw [dis, card_eq_zero, sdiff_eq_empty_iff_subset] at h
    exact Subtype.ext (eq_of_subset_of_card_le h (by rw [X.2, Y.2]))
  · rintro rfl
    simp [dis]

lemma johnson_adj {s : ℕ} (hs : 1 ≤ s) {X Y : Subsets v k} : (johnson v k s).Adj X Y ↔ dis X Y = s := by
  constructor
  · exact fun h => h.2
  · refine fun h => ⟨fun e => ?_, h⟩
    rw [dis_eq_zero.2 e] at h
    omega

/-! ## Transitivity -/

/-- The four cells of the Venn diagram. -/
def cell (X Y : Subsets v k) (i : Fin v) : Prop × Prop := (i ∈ X.1, i ∈ Y.1)

lemma exists_act {X Y X' Y' : Subsets v k} (h : dis X Y = dis X' Y') : ∃ τ, act τ X = X' ∧ act τ Y = Y' := by
  classical
  let c : Subsets v k → Subsets v k → Fin v → Bool × Bool := fun X Y i => (decide (i ∈ X.1), decide (i ∈ Y.1))
  have hc : ∀ (X Y : Subsets v k) b, (univ.filter fun i => c X Y i = b).card =
      match b with
      | (true, true) => k - dis X Y
      | (true, false) => dis X Y
      | (false, true) => dis X Y
      | (false, false) => v - (k + dis X Y) := by
    intro X Y b
    have h1 := dis_add_inter X Y
    rcases b with ⟨_ | _, _ | _⟩
    · have e : (univ.filter fun i => c X Y i = (false, false)) = (X.1 ∪ Y.1)ᶜ := by
        ext i; simp [c]
      have h2 := card_union_add_card_inter X.1 Y.1
      rw [X.2, Y.2] at h2
      rw [e, card_compl, Fintype.card_fin]
      simp only
      omega
    · have e : (univ.filter fun i => c X Y i = (false, true)) = Y.1 \ X.1 := by
        ext i; simp [c, and_comm]
      rw [e]
      exact dis_comm Y X
    · have e : (univ.filter fun i => c X Y i = (true, false)) = X.1 \ Y.1 := by
        ext i; simp [c]
      rw [e]
      rfl
    · have e : (univ.filter fun i => c X Y i = (true, true)) = X.1 ∩ Y.1 := by
        ext i; simp [c]
      rw [e]
      simp only
      omega
  have he : ∀ b, Nonempty ({i // c X Y i = b} ≃ {i // c X' Y' i = b}) := by
    intro b
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype, hc, hc, h]
  let τ : Equiv.Perm (Fin v) := Equiv.ofFiberEquiv fun b => (he b).some
  have hτ : ∀ i, c X' Y' (τ i) = c X Y i := fun i => Equiv.ofFiberEquiv_map _ i
  refine ⟨τ, ?_, ?_⟩
  · ext j
    obtain ⟨i, rfl⟩ := τ.surjective j
    have := congrArg Prod.fst (hτ i)
    simp only [c, decide_eq_decide] at this
    rw [mem_act, this]
  · ext j
    obtain ⟨i, rfl⟩ := τ.surjective j
    have := congrArg Prod.snd (hτ i)
    simp only [c, decide_eq_decide] at this
    rw [mem_act, this]

/-! ## Counting -/

/-- The number of subsets at distance `i`. -/
lemma card_dis (X : Subsets v k) (i : ℕ) :
    (univ.filter fun Y : Subsets v k => dis X Y = i).card = k.choose i * (v - k).choose i := by
  classical
  have h1 : (powersetCard i X.1 ×ˢ powersetCard i X.1ᶜ).card = k.choose i * (v - k).choose i := by
    rw [card_product, card_powersetCard, card_powersetCard, card_compl, X.2, Fintype.card_fin]
  rw [← h1]
  refine card_bij' (fun Y _ => (X.1 \ Y.1, Y.1 \ X.1)) (fun p hp => ⟨(X.1 \ p.1) ∪ p.2, ?_⟩) ?_ ?_ ?_ ?_
  · obtain ⟨h2, h3⟩ := mem_product.1 hp
    obtain ⟨h2, h4⟩ := mem_powersetCard.1 h2
    obtain ⟨h3, h5⟩ := mem_powersetCard.1 h3
    have h6 : Disjoint (X.1 \ p.1) p.2 :=
      disjoint_left.2 fun a ha hb => (mem_compl.1 (h3 hb)) (mem_sdiff.1 ha).1
    rw [card_union_of_disjoint h6, card_sdiff_of_subset h2, h4, h5, X.2]
    have := card_le_card h2
    rw [h4, X.2] at this
    omega
  · intro Y hY
    have hY := (mem_filter.1 hY).2
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨sdiff_subset, hY⟩, mem_powersetCard.2 ⟨?_, ?_⟩⟩
    · intro a ha
      exact mem_compl.2 (mem_sdiff.1 ha).2
    · rw [dis_comm] at hY
      exact hY
  · intro p hp
    obtain ⟨h2, h3⟩ := mem_product.1 hp
    obtain ⟨h2, h4⟩ := mem_powersetCard.1 h2
    obtain ⟨h3, h5⟩ := mem_powersetCard.1 h3
    refine mem_filter.2 ⟨mem_univ _, Eq.trans ?_ h4⟩
    rw [dis]
    congr 1
    ext a
    have h6 : a ∈ p.2 → a ∉ X.1 := fun h => mem_compl.1 (h3 h)
    have h7 : a ∈ p.1 → a ∈ X.1 := fun h => h2 h
    simp only [mem_sdiff, mem_union]
    tauto
  · intro Y hY
    ext a
    simp only [mem_sdiff, mem_union]
    tauto
  · intro p hp
    obtain ⟨h2, h3⟩ := mem_product.1 hp
    obtain ⟨h2, h4⟩ := mem_powersetCard.1 h2
    obtain ⟨h3, h5⟩ := mem_powersetCard.1 h3
    refine Prod.ext ?_ ?_
    · ext a
      have h6 : a ∈ p.2 → a ∉ X.1 := fun h => mem_compl.1 (h3 h)
      have h7 : a ∈ p.1 → a ∈ X.1 := fun h => h2 h
      simp only [mem_sdiff, mem_union]
      tauto
    · ext a
      have h6 : a ∈ p.2 → a ∉ X.1 := fun h => mem_compl.1 (h3 h)
      have h7 : a ∈ p.1 → a ∈ X.1 := fun h => h2 h
      simp only [mem_sdiff, mem_union]
      tauto

lemma card_subsets : Fintype.card (Subsets v k) = v.choose k := by
  rw [Fintype.card_subtype]
  have : (univ.filter fun A : Finset (Fin v) => A.card = k) = powersetCard k univ := by
    ext A; simp [mem_powersetCard]
  rw [this, card_powersetCard, card_univ, Fintype.card_fin]

/-- `J(v,k,s)` is regular. -/
theorem johnson_regular {s : ℕ} (hs : 1 ≤ s) : IsRegular (johnson v k s) (johnsonDegree v k s) := by
  classical
  intro X
  rw [johnsonDegree, ← card_dis X s, ← Set.ncard_coe_finset]
  congr 1
  ext Y
  simp [johnson_adj hs]

/-! ## Averages -/

/-- The sum over the group, for a pair at distance `i`, is a multiple of the sum over all pairs at distance `i`. -/
theorem sum_act (F : Subsets v k → Subsets v k → ℝ) (X Y : Subsets v k) :
    ((v.choose k * (k.choose (dis X Y) * (v - k).choose (dis X Y)) : ℕ) : ℝ) *
      ∑ σ : Equiv.Perm (Fin v), F (act σ X) (act σ Y) =
      (v.factorial : ℝ) * ∑ x, ∑ y, if dis x y = dis X Y then F x y else 0 := by
  classical
  set i := dis X Y with hi
  set P : Finset (Subsets v k × Subsets v k) := univ.filter fun p => dis p.1 p.2 = i with hP
  have hcard : P.card = v.choose k * (k.choose i * (v - k).choose i) := by
    rw [hP, card_filter, Fintype.sum_prod_type]
    simp only [← card_filter, card_dis]
    rw [sum_const, card_univ, card_subsets, smul_eq_mul]
  have h1 : ∀ p ∈ P, ∑ σ : Equiv.Perm (Fin v), F (act σ p.1) (act σ p.2) = ∑ σ, F (act σ X) (act σ Y) := by
    intro p hp
    obtain ⟨τ, h2, h3⟩ := exists_act ((mem_filter.1 hp).2.symm.trans rfl : dis X Y = dis p.1 p.2)
    rw [← h2, ← h3, ← Equiv.sum_comp (Equiv.mulRight τ) fun σ => F (act σ X) (act σ Y)]
    exact sum_congr rfl fun σ _ => by simp only [Equiv.coe_mulRight, act_mul]
  have h2 : ∀ σ : Equiv.Perm (Fin v), ∑ p ∈ P, F (act σ p.1) (act σ p.2) = ∑ p ∈ P, F p.1 p.2 := by
    intro σ
    refine sum_equiv ((actEquiv σ).prodCongr (actEquiv σ)) (fun p => ?_) fun p _ => rfl
    simp only [hP, mem_filter, mem_univ, true_and]
    change _ ↔ dis (act σ p.1) (act σ p.2) = i
    rw [dis_act]
  have h3 : ∑ p ∈ P, F p.1 p.2 = ∑ x, ∑ y, if dis x y = i then F x y else 0 := by
    rw [hP, sum_filter, Fintype.sum_prod_type]
  rw [← hcard, ← h3, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl h1, sum_comm, sum_congr rfl fun σ _ => h2 σ,
    sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The average over the group of a function of one subset. -/
theorem sum_act_one (f : Subsets v k → ℝ) (X : Subsets v k) :
    (v.choose k : ℝ) * ∑ σ : Equiv.Perm (Fin v), f (act σ X) = (v.factorial : ℝ) * ∑ x, f x := by
  have h := sum_act (fun x _ => f x) X X
  rw [dis_eq_zero.2 rfl] at h
  simpa [dis_eq_zero] using h

end Decomp.Graphs
