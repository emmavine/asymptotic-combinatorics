module

public import ProperPlex.Stein.Expansion

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

theorem augmented (ib : Relations B u t) (h : Bounds B L u v) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (a : J) :
    ‖(B.T t (B.X a ^ 2 * B.D a) + ((2 * B.σ a a : ℝ) : ℂ) * B.T t (B.D a)) -
      (B.drift a : ℂ) * B.T t 1‖ ≤ 72*L^2*u^5 := by
  let c := fun b => 3 * B.A b * B.σ a b
  let f := fun b => B.T t (B.X a ^ 2 * B.X b ^ 2) +
      ((2 * B.σ a a : ℝ) : ℂ) * B.T t (B.X b ^ 2)
  let g := fun b => (B.correction a b : ℂ) * B.T t 1
  have he := err_weighted univ c (f := f) (g := g)
    (fun b _ => err_augmented ib h ht ht' a b)
  have he₁ : B.T t (B.X a ^ 2 * B.D a) + ((2 * B.σ a a : ℝ) : ℂ) * B.T t (B.D a) =
      ∑ b, (c b : ℂ) * f b := by
    rw [B.T_D_sq,B.T_D,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    dsimp only [c,f]
    ring
  have he₂ : (B.drift a : ℂ) * B.T t 1 = ∑ b, (c b : ℂ) * g b := by
    simp only [Box.drift,ofReal_sum,Finset.sum_mul,ofReal_mul,mul_assoc,c,g]
  rw [he₁,he₂]
  have hu := h.small
  have hL := h.nonneg
  apply he.trans
  apply (mul_le_mul_of_nonneg_right (h.weighted_row a)
    (by positivity : 0 ≤ 24*L*u^5)).trans_eq
  ring

theorem third_approx (ib : Relations B u t) (h : Bounds B L u v) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (a : J) :
    ‖B.T t (B.X a ^ 3) - t * I * ((B.drift a : ℂ) * B.T t 1)‖ ≤ 75*L^2*u^5 := by
  apply (err_add (third ib h a) (f := 72*L^2*u^5) ?_).trans
  · have hh := pow_le_pow_left₀ (by norm_num) h.large 2
    have hu := h.small
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ u^5)]
  · rw [← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
      norm_I, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans (augmented ib h ht ht' a)

theorem equation (ib : Relations B u t) (h : Bounds B L u v) (ht : 0 ≤ t)
    (ht' : t ≤ 1) :
    ‖B.T t B.F - t * I * ((B.rate : ℂ) * B.T t 1)‖ ≤
      Fintype.card J * (75*L^2*u^5) := by
  have he : t * I * ((B.rate : ℂ) * B.T t 1) =
      ∑ a, B.A a * (t * I * ((B.drift a : ℂ) * B.T t 1)) := by
    rw [Box.rate,ofReal_sum,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun a _ => by rw [ofReal_mul]; ring
  rw [B.T_F, he]
  have hu := h.small
  apply le_trans _ (mul_le_mul_of_nonneg_right h.coeff_sum
    (by positivity : 0 ≤ 75*L^2*u^5))
  exact err_weighted univ B.A fun a _ => third_approx ib h ht ht' a

end

end ProperPlex.Stein
