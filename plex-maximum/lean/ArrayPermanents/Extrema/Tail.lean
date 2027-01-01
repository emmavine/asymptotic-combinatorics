module

public import ArrayPermanents.Law.Basic

@[expose] public section

/-! Discarding classes below a fixed fine threshold in a stationary sum. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {u : Point d n} {A S : Finset (Point d n)} {C K ε : ℝ}

theorem multiplier_range (hw : Polystochastic w) (hd : 0 < d) (hn : 0 < n) :
    1/2 ≤ multiplier w ∧ multiplier w ≤ 1 := by
  unfold multiplier
  split
  · exact ⟨le_trans (by linarith [hw.density_le_one hd hn]) (Real.add_one_le_exp _),
      Real.exp_le_one_iff.mpr (by linarith [hw.density_nonneg])⟩
  norm_num

theorem phase_product_bound (h : Frame w u) :
    ‖∏ p, conj (u p)‖ ≤ 1 := by
  have he : ∑ p, (‖u p‖^2 - 1) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [sum_sub_distrib,h.square]
  have hp : ‖∏ p, conj (u p)‖^2 ≤ 1 := by
    rw [norm_prod,← prod_pow]
    simp only [Complex.norm_conj]
    calc
      _ ≤ ∏ p, Real.exp (‖u p‖^2 - 1) := prod_le_prod₀
        (fun _ _ => sq_nonneg _) (fun p _ => by linarith [Real.add_one_le_exp (‖u p‖^2 - 1)])
      _ = 1 := by rw [← Real.exp_sum,he,Real.exp_zero]
  nlinarith

theorem small_weight (h : Frame w u) (hk : K ≤ n*(1-level w u)) :
    ‖weight w u‖ ≤ Real.exp (-K) := by
  rw [weight,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ level w u from norm_nonneg _)]
  refine (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (phase_product_bound h)).trans ?_
  calc
    _ ≤ (Real.exp (level w u - 1))^n := pow_le_pow_left₀ (show 0 ≤ level w u from norm_nonneg _)
      (by linarith [Real.add_one_le_exp (level w u - 1)]) _
    _ ≤ _ := by rw [← Real.exp_nat_mul,Real.exp_le_exp]; linarith

def Approximation (w : Weights d n) (S : Finset (Point d n)) (ε : ℝ) : Prop :=
  ‖(value w:ℂ) - (multiplier w:ℂ) * (∑ u ∈ S, weight w u) / (n:ℂ)‖ ≤ ε

theorem truncate (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (hA : Family w C A) (he : Approximation w A ε) (hk : keep w A K ⊆ S) (hs : S ⊆ A) :
    Approximation w S (ε + 2 * Real.exp (-K)) := by
  have hu (u : Point d n) (hu : u ∈ A \ S) : ‖weight w u‖ ≤ Real.exp (-K) := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hu
    apply small_weight (hA.frame u ha)
    exact le_of_not_gt fun h => hb (hk (mem_filter.mpr ⟨ha,h.le⟩))
  have hcard : ((A \ S).card:ℝ) ≤ 2*n := by
    exact_mod_cast (card_le_card sdiff_subset).trans hA.card
  have hc : ‖∑ u ∈ A \ S, weight w u‖ ≤ (2*n) * Real.exp (-K) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hu).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  obtain ⟨hp,hq⟩ := multiplier_range hw hd hn
  unfold Approximation at he ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((multiplier w:ℂ) * (∑ u ∈ A, weight w u) / (n:ℂ)) _).trans (add_le_add he ?_)
  rw [← sub_div,← mul_sub,← sum_sdiff_eq_sub hs,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ multiplier w),
    Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  exact ((mul_le_of_le_one_left (norm_nonneg _) hq).trans hc).trans_eq (by ring)

theorem fine_formula (hd : 0 < d) (hs : StationaryFormula d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n, Polystochastic w →
        ∃ A, Family w C A ∧ ∀ S, keep w A K ⊆ S → S ⊆ A → Approximation w S ε := by
  obtain ⟨C,hC,hs⟩ := hs
  refine ⟨C,hC,?_⟩
  intro ε he
  let K := 4 / ε
  have hk : 0 < K := by unfold K; positivity
  have ht : 2 * Real.exp (-K) ≤ ε/2 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have he' : K * ε = 4 := div_mul_cancel₀ _ he.ne'
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp K) he.le]
  obtain ⟨N,hN,hs⟩ := hs (ε/2) (by positivity)
  refine ⟨K,hk,N,hN,?_⟩
  intro n hn w hw
  obtain ⟨A,hA,h⟩ := hs n hn w hw
  refine ⟨A,hA,fun S hk' hs' => ?_⟩
  exact le_trans (truncate hd (hN.trans hn) hw hA h hk' hs') (by linarith)

end

end ArrayPermanents.Extrema
