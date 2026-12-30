module

public import SteinerMaxima.Prices.Roll

@[expose] public section

/-! Bounds for the product over the free sites and for order zero. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift

namespace Prices

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ T A : ℝ} {Y : Rows n}
  {H S : Site n} {L : ℕ}

lemma to_exp (r : ℝ) (hr : 0 ≤ r) : r ≤ Real.exp ((r^2-1)/2) := by
  apply (sq_le_sq₀ hr (Real.exp_pos _).le).mp
  rw [sq (Real.exp _),← Real.exp_add,show (r^2-1)/2+(r^2-1)/2 = r^2-1 by ring]
  linarith only [Real.add_one_le_exp (r^2-1)]

theorem norm_free (hu : ∑ x, ‖u x‖^2 = (n:ℝ)) (H : Site n) :
    ‖free u H‖ ≤ Real.exp (H.card/2) := by
  simp only [free,norm_prod,Complex.norm_conj]
  have he : ∑ x ∈ Hᶜ, ‖u x‖^2 ≤ (n:ℝ) :=
    (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hu.le
  calc
    _ ≤ ∏ x ∈ Hᶜ, Real.exp ((‖u x‖^2-1)/2) := by
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun x _ => to_exp _ (norm_nonneg _))
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,
        card_compl,Fintype.card_fin,Nat.cast_sub (card_finset_fin_le H)]
      linarith

theorem norm_free_two (hu : ∑ x, ‖u x‖^2 = (n:ℝ)) (H : Site n) :
    ‖free u H‖ ≤ (2:ℝ)^H.card := by
  refine (norm_free hu H).trans ?_
  rw [show (H.card:ℝ)/2 = H.card * (1/2:ℝ) by ring,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [sq (Real.exp _),← Real.exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
  linarith only [Real.exp_one_lt_d9]

lemma initialBound (hu : ∑ x, ‖u x‖^2 = (n:ℝ)) (L : ℕ)
    (h : Budget n T) (t : Table n) {c : ℂ} (ha : ‖c‖ ≤ A) :
    Valid T A t L (c • initial u) := by
  have ha' := (norm_nonneg c).trans ha
  have hr := h.radius_pos
  constructor
  · intro H S _ _
    by_cases he : S = ∅
    · subst S
      simp only [cost,weight,card_empty,pow_zero,mul_one,Pi.smul_apply,smul_eq_mul,initial,
        if_true,norm_mul,inv_pow]
      rw [inv_mul_le_iff₀ (by positivity),mul_comm ((2:ℝ)^H.card)]
      exact mul_le_mul ha (norm_free_two hu H) (norm_nonneg _) ha'
    · simpa [cost,initial,he] using ha'
  · intro H S _ x hx
    have hg := factor_pos t x
    have he := ne_empty_of_mem hx
    simp [cost,initial,he]
    positivity

end Prices

end

end SteinerMaxima
