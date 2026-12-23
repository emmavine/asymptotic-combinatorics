module

public import RuskeySavage.Flow.Obstruction

@[expose] public section

/-!
# The cut tests: tail bounds and the line estimate
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Filter Topology

/-! ## Finite laws -/

section Law

variable {β : Type*} (μ : FinDist β)

lemma prob_exists_le {ι : Type*} (s : Finset ι) (A : ι → β → Prop) :
    μ.prob (fun b => ∃ i ∈ s, A i b) ≤ ∑ i ∈ s, μ.prob (A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [FinDist.prob]
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans (le_trans (prob_mono μ fun b _ h => ?_)
      (prob_or_le μ (A a) (fun b => ∃ i ∈ s, A i b))) (add_le_add le_rfl ih)
    obtain ⟨i, hi, h⟩ := h
    rcases mem_insert.1 hi with rfl | hi
    exacts [Or.inl h, Or.inr ⟨i, hi, h⟩]

/-- Markov's inequality for the exponential. -/
lemma prob_tail (X : β → ℝ) {l t z : ℝ} (hl : 0 ≤ l)
    (h : expec μ (fun b => Real.exp (l * X b)) ≤ Real.exp z) :
    μ.prob (fun b => t < X b) ≤ Real.exp (z - l * t) := by
  classical
  have h1 : μ.prob (fun b => t < X b) * Real.exp (l * t) ≤
      expec μ (fun b => Real.exp (l * X b)) := by
    unfold FinDist.prob expec
    rw [sum_mul]
    refine sum_le_sum fun b hb => ?_
    have hw := μ.w_nonneg b hb
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hc.le hl)) hw
    · rw [zero_mul]; exact mul_nonneg hw (Real.exp_nonneg _)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  exact h1.trans h

end Law

/-! ## Separated positions -/

variable {n : ℕ}

lemma card_ball_le (v : V n) (r : ℕ) : (RuskeySavage.ball v r).card ≤ (n + 1) ^ r := by
  classical
  induction r with
  | zero =>
    have : RuskeySavage.ball v 0 = {v} := by
      ext u
      simp [RuskeySavage.ball, hammingDist_eq_zero, eq_comm]
    simp [this]
  | succ r ih =>
    have hsub : RuskeySavage.ball v (r + 1) ⊆ RuskeySavage.ball v r ∪
        (univ : Finset (Fin n)).biUnion (fun i => (RuskeySavage.ball v r).image (fl i)) := by
      intro u hu
      have hu' : hammingDist v u ≤ r + 1 := (mem_filter.1 hu).2
      by_cases h : hammingDist v u ≤ r
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      have hpos : 0 < hammingDist v u := by omega
      obtain ⟨i, hi⟩ : (univ.filter fun i => v i ≠ u i).Nonempty := card_pos.1 hpos
      have hi' : u i ≠ v i := Ne.symm (mem_filter.1 hi).2
      refine mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_image.2
        ⟨fl i u, mem_filter.2 ⟨mem_univ _, ?_⟩, RuskeySavage.flip_flip i u⟩⟩)
      have h2 : hammingDist v (fl i u) + 1 = hammingDist v u := by
        have h3 : (fl i u) i = v i := by
          simp only [fl, RuskeySavage.flip, Function.update_self]
          revert hi'; cases u i <;> cases v i <;> simp
        have h4 : hammingDist v (fl i (fl i u)) = hammingDist v (fl i u) + 1 := by
          have e : (univ.filter fun k => v k ≠ fl i (fl i u) k) =
              insert i (univ.filter fun k => v k ≠ fl i u k) := by
            ext k
            simp only [mem_filter, mem_univ, true_and, mem_insert]
            by_cases hk : k = i
            · subst hk
              rw [show fl k (fl k u) = u from RuskeySavage.flip_flip k u]
              exact iff_of_true (Ne.symm hi') (Or.inl rfl)
            · have : fl i (fl i u) k = fl i u k := by
                simp [fl, RuskeySavage.flip, Function.update_of_ne hk]
              rw [this]; simp [hk]
          unfold hammingDist
          rw [e, card_insert_of_notMem]
          simp [h3]
        rw [show fl i (fl i u) = u from RuskeySavage.flip_flip i u] at h4
        exact h4.symm
      omega
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have h1 := card_biUnion_le_card_mul (univ : Finset (Fin n))
      (fun i => (RuskeySavage.ball v r).image (fl i)) ((n + 1) ^ r)
      (fun i _ => card_image_le.trans ih)
    rw [card_univ, Fintype.card_fin] at h1
    rw [pow_succ]
    nlinarith

/-- Positions pairwise at distance at least three. -/
def Sep (I : Finset (V n)) : Prop := ∀ v ∈ I, ∀ w ∈ I, v ≠ w → 3 ≤ hammingDist v w

lemma exists_sep (W : Finset (V n)) :
    ∃ I ⊆ W, Sep I ∧ W.card ≤ I.card * (n + 1) ^ 2 := by
  classical
  have hne : (W.powerset.filter fun I => Sep I).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun v hv => absurd hv (notMem_empty _)⟩⟩
  obtain ⟨I, hI, hmax⟩ := exists_max_image _ card hne
  obtain ⟨hIW, hsep⟩ := mem_filter.1 hI
  rw [mem_powerset] at hIW
  refine ⟨I, hIW, hsep, ?_⟩
  have hcov : W ⊆ I.biUnion (fun v => RuskeySavage.ball v 2) := by
    intro w hw
    by_contra hc
    have hfar : ∀ v ∈ I, 3 ≤ hammingDist v w := by
      intro v hv
      by_contra h
      exact hc (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨mem_univ _, by omega⟩⟩)
    have hwI : w ∉ I := fun h => by
      have := hfar w h
      rw [hammingDist_self] at this; omega
    have h1 : insert w I ∈ W.powerset.filter fun I => Sep I := by
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hw hIW), fun a ha b hb hab => ?_⟩
      rcases mem_insert.1 ha with h | ha <;> rcases mem_insert.1 hb with h' | hb
      · exact absurd (h.trans h'.symm) hab
      · rw [h, hammingDist_comm]; exact hfar b hb
      · rw [h']; exact hfar a ha
      · exact hsep a ha b hb hab
    have h2 := hmax _ h1
    rw [card_insert_of_notMem hwI] at h2
    omega
  exact (card_le_card hcov).trans (card_biUnion_le_card_mul _ _ _ fun v _ => card_ball_le v 2)

/-- **Union bound over separated sets**: many bad positions are unlikely. -/
lemma prob_many (μ : FinDist (DrawState n)) (bad : DrawState n → Finset (V n)) (K : Finset (V n))
    {M lam E : ℝ} (hM : 0 < M) (hn : 1 ≤ n)
    (hI : ∀ I : Finset (V n), Sep I → μ.prob (fun ω => I ⊆ bad ω) ≤ Real.exp (-(I.card * lam)))
    (hK : (K.card : ℝ) * (n + 1) ^ 2 ≤ M * (n : ℝ) ^ E) (hlam : 2 + E * Real.log n ≤ lam) :
    μ.prob (fun ω => M < ((bad ω ∩ K).card : ℝ)) ≤ Real.exp (-(M / (n + 1) ^ 2)) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  set l := ⌈M / (n + 1) ^ 2⌉₊ with hl
  have hl1 : M / (n + 1) ^ 2 ≤ l := Nat.le_ceil _
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le (div_pos hM hn2) hl1
  have h1 : μ.prob (fun ω => M < ((bad ω ∩ K).card : ℝ)) ≤
      μ.prob (fun ω => ∃ I ∈ (K.powersetCard l).filter (fun I => Sep I), I ⊆ bad ω) := by
    refine prob_mono μ fun ω _ h => ?_
    obtain ⟨I, hIW, hsep, hc⟩ := exists_sep (bad ω ∩ K)
    have h2 : l ≤ I.card := by
      refine Nat.ceil_le.2 ?_
      rw [div_le_iff₀ hn2]
      have : ((bad ω ∩ K).card : ℝ) ≤ I.card * (n + 1) ^ 2 := by exact_mod_cast hc
      linarith
    obtain ⟨J, hJI, hJ⟩ := exists_subset_card_eq h2
    refine ⟨J, mem_filter.2 ⟨mem_powersetCard.2 ⟨(hJI.trans hIW).trans inter_subset_right, hJ⟩,
      fun a ha b hb => hsep a (hJI ha) b (hJI hb)⟩, (hJI.trans hIW).trans inter_subset_left⟩
  refine h1.trans ((prob_exists_le μ _ _).trans ?_)
  have h3 : ∀ I ∈ (K.powersetCard l).filter (fun I => Sep I),
      μ.prob (fun ω => I ⊆ bad ω) ≤ Real.exp (-(l * lam)) := by
    intro I hI'
    obtain ⟨h4, h5⟩ := mem_filter.1 hI'
    rw [← (mem_powersetCard.1 h4).2]
    exact hI I h5
  refine (sum_le_sum h3).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h6 : (((K.powersetCard l).filter (fun I => Sep I)).card : ℝ) ≤
      (K.card : ℝ) ^ l / l.factorial := by
    refine le_trans ?_ (Nat.choose_le_pow_div l K.card)
    exact_mod_cast (card_filter_le _ _).trans (card_powersetCard _ _).le
  have h7 : (K.card : ℝ) ^ l / l.factorial ≤ Real.exp (l * (1 + E * Real.log n)) := by
    have h8 : (K.card : ℝ) ≤ l * (n : ℝ) ^ E := by
      rw [div_le_iff₀ hn2] at hl1
      have h9 := mul_le_mul_of_nonneg_right hl1 (Real.rpow_nonneg hn0.le E)
      have h10 : (K.card : ℝ) * (n + 1) ^ 2 ≤ (l * (n : ℝ) ^ E) * (n + 1) ^ 2 :=
        hK.trans (h9.trans_eq (by ring))
      exact le_of_mul_le_mul_right h10 hn2
    have h11 := Real.pow_div_factorial_le_exp (l : ℝ) hl0.le l
    have h12 : ((n : ℝ) ^ E) ^ l = Real.exp (l * (E * Real.log n)) := by
      rw [Real.exp_nat_mul, Real.rpow_def_of_pos hn0, mul_comm (Real.log n)]
    calc (K.card : ℝ) ^ l / l.factorial ≤ (l * (n : ℝ) ^ E) ^ l / l.factorial := by
          gcongr
      _ = ((l : ℝ) ^ l / l.factorial) * ((n : ℝ) ^ E) ^ l := by rw [mul_pow]; ring
      _ ≤ Real.exp l * ((n : ℝ) ^ E) ^ l :=
          mul_le_mul_of_nonneg_right h11 (by positivity)
      _ = Real.exp (l * (1 + E * Real.log n)) := by
          rw [h12, ← Real.exp_add]; ring_nf
  refine (mul_le_mul_of_nonneg_right (h6.trans h7) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h13 := mul_le_mul_of_nonneg_left hlam hl0.le
  nlinarith

end Combined.Flow
