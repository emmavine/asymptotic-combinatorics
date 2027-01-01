module

public import ArrayPermanents.Tails.Decay

@[expose] public section

/-! Uniform smallness at full size without changing the sector. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings Real Bundles Multi Layers Profiles Charges
open SteinerMatchings.Budget (damp)

namespace Tails

variable {d n k j l N r p : ℕ} {w : Weights d n} {u : Bundle d n}
    {β H τ C α t η δ : ℝ}

variable {a : ℝ}

theorem upper_full (g : Valid w u j (Scalar.scale d 0 n j) H) (l : ℕ) :
    ‖orderTerm w u n l j‖ ≤ (orderCost d / H)^j * damp d n (loss w u) := by
  have he : Valid w u (j+d*(n-n)) (Scalar.scale d 0 n j) H := by simpa
  simpa only [Nat.sub_self,Nat.mul_zero,pow_zero,mul_one] using estimate he le_rfl l

theorem small_order (g : Valid w u j (Scalar.scale d 0 n j) H)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hg : 2*orderCost d / δ ≤ H) (l : ℕ) :
    ‖orderTerm w u n l j‖ ≤ δ*(1/2)^j := by
  have hh : 0 < H := zero_lt_one.trans_le g.ready.one
  have he : orderCost d / H * 2 ≤ δ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hh]
    linarith [(div_le_iff₀ hδ).mp hg]
  have hc' : 0 < orderCost d := zero_lt_one.trans_le (one_le_cost d)
  refine (upper_full g l).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (Budget.damp_le _ _ (loss_nonneg g.data))).trans ?_
  rw [div_pow (1:ℝ),one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← mul_pow]
  exact (pow_le_of_le_one (by positivity) (he.trans hd) g.positive.ne').trans he

theorem Setting.full (b : Setting d H a t) (hα : 0 < α) (ha : α ≤ a)
    (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ w : Weights d n, ∀ u : Bundle d n, Data w u →
    loss w u ≤ t → ∀ j : ℕ, 0 < j →
    ‖orderTerm w u n ⌊α*n⌋₊ j‖ ≤ δ*(1/2)^j := by
  let G := max 1 (2*orderCost d / δ)
  obtain ⟨η,hη,hg⟩ := choose_small d (show 1 ≤ G from le_max_left _ _)
  obtain ⟨M,hM⟩ := exists_nat_gt ((d:ℝ)/(δ*η^2))
  obtain ⟨L,hL⟩ := exists_nat_gt (8*(d:ℝ)/(δ*η))
  refine ⟨M+L,?_⟩
  intro n hn w u h ht j hj
  by_cases hj' : j ≤ d * ⌊α*n⌋₊
  · have g := (b.valid hα ha h ht hj hj').1
    by_cases hsmall : Scalar.scale d 0 n j ≤ η ∧ loss w u ≤ η
    · have hG : Valid w u j (Scalar.scale d 0 n j) G :=
        ⟨h,hj,rfl,hg _ _ hsmall.1 hsmall.2⟩
      exact small_order hG hδ hd (le_max_right _ _) _
    refine (upper_full g _).trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (zero_le_one.trans (one_le_cost d))
        (zero_le_one.trans b.gain)) b.quarter j) (Budget.damp_pos _ _ _).le).trans ?_)
    apply order_damp h hδ hη
    · have he := hM.le.trans (Nat.cast_le.mpr (show M ≤ n by omega))
      linarith [(div_le_iff₀ (by positivity)).mp he]
    · have he := hL.le.trans (Nat.cast_le.mpr (show L ≤ n by omega))
      linarith [(div_le_iff₀ (by positivity)).mp he]
    · exact or_iff_not_imp_left.mpr fun hn' =>
        le_of_not_ge (fun he => hsmall ⟨(lt_of_not_ge hn').le,he⟩)
  · have he : d * ⌊α*n⌋₊ < j+d*(n-n) := by simpa using lt_of_not_ge hj'
    rw [order_zero h he,norm_zero]
    positivity

end Tails

end

end ArrayPermanents
