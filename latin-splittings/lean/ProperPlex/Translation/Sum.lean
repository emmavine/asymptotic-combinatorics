module

public import ProperPlex.Translation.Local

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

variable {ε h : ℝ} {x x' dx y y' dy : ℂ} {α β p q K₁ K₂ : ℝ}

namespace Shift

variable (s : Shift B ε h u a) {g g' : Ω → ℝ} {j : ℕ}

theorem variation_eq :
    B.E (variation B a t g g') = -(B.T t (B.X a * g) - B.T t g' -
      t * I * B.T t (g * B.D a)) := by
  simp only [Box.T,Box.E,Finset.mul_sum,← sum_sub_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro ω _
  simp only [variation,Pi.mul_apply,ofReal_mul]
  ring

variable [DecidableEq Ω]

theorem sum_estimate (hs : StepSize J ε h u) (hb : Bounds B L u v)
    (hd : 3 * L * u^2 ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hU : s.Test g g' j) :
    ‖(∑ ω ∈ B.S, value B t g (s.τ ω)) - (∑ ω ∈ B.S, value B t g ω) -
      ε * B.E (variation B a t g g')‖ ≤ ε * (u^(j+3)/2) := by
  simp only [Box.E,Finset.mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun _ hω => s.pointwise hs hb hd ht ht' hU hω).trans
  rw [← sum_mul,B.total,one_mul]

theorem by_parts (hs : StepSize J ε h u) (hb : Bounds B L u v)
    (hd : 3 * L * u^2 ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hU : s.Test g g' j) (hbd : s.Boundary) :
    IBP B t a g g' (u^(j+3)) := by
  have hh := s.sum_estimate hs hb hd ht ht' hU
  have ha := s.boundary_control hbd (fun ω hω => (hU.value ω hω).trans
    (pow_le_one₀ hb.small hb.scale)) hU.next t
  change ‖(∑ ω ∈ B.S, value B t g (s.τ ω)) - ∑ ω ∈ B.S, value B t g ω‖ ≤ _ at ha
  have he : ‖(ε : ℂ) * B.E (variation B a t g g')‖ ≤ ε*(u^(j+3)/2)+ε*(u^6/2) := by
    rw [norm_sub_rev] at hh
    simpa only [sub_add_cancel] using ((norm_add_le _ _).trans (add_le_add hh ha))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.pos,variation_eq,norm_neg] at he
  unfold IBP
  apply (mul_le_mul_iff_right₀ hs.pos).mp
  apply he.trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hs.pos.le
  linarith only [pow_le_pow_of_le_one hb.small hb.scale
    (show j+3 ≤ 6 by have := hU.degree; omega)]

end Shift

end

end ProperPlex.Stein
