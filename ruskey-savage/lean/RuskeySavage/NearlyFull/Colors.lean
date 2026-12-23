module

public import Mathlib

@[expose] public section

/-!
# Few free edges in one direction, step 5: random colours and a ranking

* `exists_colouring`: colour the points of `K` independently with four colours. If the sets `A i` are large
  and not too numerous, some colouring gives every `A i` many points of its prescribed colour.
* `exists_rank`: a greedy ranking. If every nonempty set `S` of pieces contains a piece that is well
  supported by the pieces outside `S`, there is a ranking in which every piece is well supported by the
  pieces of smaller rank.
-/

set_option linter.unusedSectionVars false

namespace Combined.FewHoles

open Finset

section Colouring

variable {K ι : Type*} [Fintype K] [DecidableEq K]

/-- The mean of `(1/2)^(number of successes)`. -/
lemma sum_half_pow (A : Finset K) (w : Bool × Bool) :
    ∑ ω : K → Bool × Bool, (1 / 2 : ℝ) ^ (A.filter fun x => ω x = w).card =
      4 ^ Fintype.card K * (7 / 8) ^ A.card := by
  classical
  have h1 : ∀ ω : K → Bool × Bool, (1 / 2 : ℝ) ^ (A.filter fun x => ω x = w).card =
      ∏ x, (if x ∈ A ∧ ω x = w then 1 / 2 else 1 : ℝ) := by
    intro ω
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    congr 2
    ext x; simp
  have h2 : ∀ x : K, ∑ c : Bool × Bool, (if x ∈ A ∧ c = w then 1 / 2 else 1 : ℝ) =
      4 * (if x ∈ A then 7 / 8 else 1) := by
    intro x
    obtain ⟨w1, w2⟩ := w
    by_cases hx : x ∈ A
    · cases w1 <;> cases w2 <;> simp [hx, Fintype.sum_prod_type] <;> norm_num
    · simp [hx]
  rw [sum_congr rfl fun ω _ => h1 ω]
  have h3 := Finset.prod_univ_sum (fun _ : K => (univ : Finset (Bool × Bool)))
    (fun x c => (if x ∈ A ∧ c = w then 1 / 2 else 1 : ℝ))
  rw [Fintype.piFinset_univ] at h3
  rw [← h3, prod_congr rfl fun x _ => h2 x, prod_mul_distrib, prod_const, card_univ, prod_ite,
    prod_const, prod_const_one, mul_one]
  congr 3
  ext x; simp

/-- **Colouring lemma.** -/
theorem exists_colouring (I : Finset ι) (A : ι → Finset K) (w : ι → Bool × Bool) (u q : ℕ)
    (hu : ∀ i ∈ I, u ≤ (A i).card) (h : (I.card : ℝ) * (7 / 8) ^ u * 2 ^ q < 1) :
    ∃ ω : K → Bool × Bool, ∀ i ∈ I, q ≤ ((A i).filter fun x => ω x = w i).card := by
  classical
  by_contra! hno
  have hpos : (0 : ℝ) < 4 ^ Fintype.card K := by positivity
  have h1 : ∀ ω : K → Bool × Bool, (1 / 2 : ℝ) ^ q ≤
      ∑ i ∈ I, (1 / 2 : ℝ) ^ ((A i).filter fun x => ω x = w i).card := by
    intro ω
    obtain ⟨i, hi, hlt⟩ := hno ω
    refine le_trans ?_ (single_le_sum (f := fun i => (1 / 2 : ℝ) ^ ((A i).filter fun x => ω x = w i).card)
      (fun _ _ => by positivity) hi)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
  have h2 : (4 : ℝ) ^ Fintype.card K * (1 / 2) ^ q ≤ I.card * (4 ^ Fintype.card K * (7 / 8) ^ u) := by
    calc (4 : ℝ) ^ Fintype.card K * (1 / 2) ^ q
        = ∑ _ω : K → Bool × Bool, (1 / 2 : ℝ) ^ q := by
          rw [sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul]
          norm_num [Fintype.card_prod]
      _ ≤ ∑ ω : K → Bool × Bool, ∑ i ∈ I, (1 / 2 : ℝ) ^ ((A i).filter fun x => ω x = w i).card :=
          sum_le_sum fun ω _ => h1 ω
      _ = ∑ i ∈ I, 4 ^ Fintype.card K * (7 / 8 : ℝ) ^ (A i).card := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_half_pow (A i) (w i)
      _ ≤ ∑ _i ∈ I, 4 ^ Fintype.card K * (7 / 8 : ℝ) ^ u :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hu i hi)) hpos.le
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h3 : (1 / 2 : ℝ) ^ q ≤ I.card * (7 / 8) ^ u := by
    refine le_of_mul_le_mul_left (h2.trans_eq ?_) hpos
    ring
  have h4 : (1 / 2 : ℝ) ^ q * 2 ^ q = 1 := by rw [← mul_pow]; norm_num
  have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 ^ q)
  linarith

end Colouring

section Rank

variable {α : Type*} [DecidableEq α]

/-- **Ranking lemma.** `oth` exchanges the two ends of a piece. -/
theorem exists_rank (oth : α → α) (hoth : ∀ v, oth (oth v) = v) (E : Finset α)
    (φ : α → Finset α → Prop) (mono : ∀ v L L', L ⊆ L' → φ v L → φ v L')
    (symm : ∀ v L, φ v L → φ (oth v) L)
    (h : ∀ S ⊆ E, S.Nonempty → (∀ v ∈ S, oth v ∈ S) → ∃ v ∈ S, φ v (E \ S))
    (hE : ∀ v ∈ E, oth v ∈ E) :
    ∃ r : α → ℕ, (∀ v, r (oth v) = r v) ∧ ∀ v ∈ E, φ v (E.filter fun q => r q < r v) := by
  suffices H : ∀ S ⊆ E, (∀ v ∈ S, oth v ∈ S) → ∃ r : α → ℕ, (∀ v, r (oth v) = r v) ∧
      ∀ v ∈ S, φ v ((E \ S) ∪ S.filter fun q => r q < r v) by
    obtain ⟨r, h1, h2⟩ := H E (Subset.refl _) hE
    refine ⟨r, h1, fun v hv => ?_⟩
    simpa using h2 v hv
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hSE hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, fun _ => rfl, fun v hv => absurd hv (notMem_empty v)⟩
    obtain ⟨v₀, hv₀, hφ⟩ := h S hSE hne hS
    set S' := S.filter fun v => ¬ (v = v₀ ∨ v = oth v₀) with hS'
    have hsub : S' ⊆ S := filter_subset _ _
    have hss : S' ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h' => by
      rw [← h'] at hv₀
      exact (mem_filter.1 hv₀).2 (Or.inl rfl)⟩
    have hswap : ∀ v, (oth v = v₀ ∨ oth v = oth v₀) ↔ (v = v₀ ∨ v = oth v₀) := by
      intro v
      constructor
      · rintro (h' | h')
        · right; rw [← h', hoth]
        · left; rw [← hoth v, h', hoth]
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (hoth v₀)
    obtain ⟨r, h1, h2⟩ := ih S' hss (hsub.trans hSE) fun v hv => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hv
      exact mem_filter.2 ⟨hS v h3, fun h' => h4 ((hswap v).1 h')⟩
    refine ⟨fun v => if v = v₀ ∨ v = oth v₀ then 0 else r v + 1, fun v => ?_, fun v hv => ?_⟩
    · dsimp only
      by_cases h' : v = v₀ ∨ v = oth v₀
      · rw [ite_eq_left h', ite_eq_left ((hswap v).2 h')]
      · rw [ite_eq_right h', ite_eq_right fun h'' => h' ((hswap v).1 h''), h1]
    · by_cases h' : v = v₀ ∨ v = oth v₀
      · refine mono v _ _ subset_union_left ?_
        rcases h' with rfl | rfl
        · exact hφ
        · exact symm _ _ hφ
      · refine mono v _ _ ?_ (h2 v (mem_filter.2 ⟨hv, h'⟩))
        intro q hq
        rcases mem_union.1 hq with hq | hq
        · obtain ⟨hqE, hqS⟩ := mem_sdiff.1 hq
          by_cases hqS2 : q ∈ S
          · have h3 : q = v₀ ∨ q = oth v₀ := by
              by_contra h4
              exact hqS (mem_filter.2 ⟨hqS2, h4⟩)
            refine mem_union_right _ (mem_filter.2 ⟨hqS2, ?_⟩)
            simp only [ite_eq_left h3, ite_eq_right h']
            omega
          · exact mem_union_left _ (mem_sdiff.2 ⟨hqE, hqS2⟩)
        · obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
          obtain ⟨hq3, hq4⟩ := mem_filter.1 hq1
          refine mem_union_right _ (mem_filter.2 ⟨hq3, ?_⟩)
          simp only [ite_eq_right hq4, ite_eq_right h']
          omega

end Rank

end Combined.FewHoles
