module

public import ProperPlex.Stein.Base

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

namespace Bounds

variable (h : Bounds B L u v)
include h

theorem entry' (a b : J) : |B.σ a b| ≤ u^2 := (h.entry a b).trans h.compare

theorem deriv (a : J) (ω : Ω) (hω : ω ∈ B.S) : |B.D a ω| ≤ 3 * L * u^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ b, 3 * |B.σ a b| * u^2 := by
      refine sum_le_sum fun b _ => ?_
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have hc : 3 * |B.A b| ≤ 3 := by linarith only [h.coeff b]
      gcongr
      exact h.xs b _ hω
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      gcongr
      exact h.row a

end Bounds

theorem err_add {x y z : ℂ} {e f : ℝ} (h : ‖x - y‖ ≤ e) (g : ‖y - z‖ ≤ f) :
    ‖x - z‖ ≤ e + f := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h g)

theorem err_split {x y z : ℂ} {e f : ℝ} (h : ‖x - y - z‖ ≤ e) (g : ‖z‖ ≤ f) :
    ‖x - y‖ ≤ e + f := by
  simpa only [sub_zero] using err_add h (show ‖z - 0‖ ≤ f by simpa using g)

theorem err_pair {x x' y y' : ℂ} {e f : ℝ} (h : ‖x - x'‖ ≤ e) (g : ‖y - y'‖ ≤ f) :
    ‖(x + y) - (x' + y')‖ ≤ e + f := by
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h g)

theorem err_scale {x y : ℂ} {a e : ℝ} (c : ℝ) (hc : |c| ≤ a) (h : ‖x - y‖ ≤ e) :
    ‖c * x - c * y‖ ≤ a * e := by
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hc h (norm_nonneg _) ((abs_nonneg _).trans hc)

theorem IBP.drop {g g' : Ω → ℝ} {a : J} {e z : ℝ}
    (ib : IBP B t a g g' e) (h : Bounds B L u v) (ht : 0 ≤ t)
    (hg : ∀ ω ∈ B.S, |g ω| ≤ z) :
    ‖B.T t (B.X a * g) - B.T t g'‖ ≤ e + t * (z * (3 * L * u^2)) := by
  apply err_split ib
  rw [norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ ht
  apply B.T_bound
  intro ω hω
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hg _ hω) (h.deriv _ _ hω) (abs_nonneg _) ((abs_nonneg _).trans (hg _ hω))

theorem second (ib : Relations B u t) (h : Bounds B L u v) (ht : 0 ≤ t) (a b : J) :
    ‖B.T t (B.X a * B.X b) - B.σ a b * B.T t 1‖ ≤ u^4 + 3*t*L*u^3 := by
  have he := (ib.one a b).drop h ht (h.xs b)
  rw [B.T_const] at he
  exact he.trans_eq (by ring)

theorem fourth_raw (ib : Relations B u t) (h : Bounds B L u v) (ht : 0 ≤ t) (a b : J) :
    ‖B.T t (B.X a ^ 2 * B.X b ^ 2) -
      (B.σ a a * B.T t (B.X b ^ 2) + ((2 * B.σ a b : ℝ) : ℂ) * B.T t (B.X a * B.X b))‖
      ≤ u^6 + 3*t*L*u^5 := by
  have hu := h.small
  have hx : ∀ ω ∈ B.S, |(B.X a * B.X b ^ 2) ω| ≤ u^3 := by
    intro ω hω
    rw [Pi.mul_apply,Pi.pow_apply,abs_mul,abs_pow,show u^3 = u * u^2 by ring]
    gcongr <;> exact h.xs _ _ hω
  have he := (ib.three a b).drop h ht hx
  rw [← mul_assoc, ← pow_two,B.T_add,B.T_scale,B.T_scale] at he
  exact he.trans_eq (by ring)

end

end ProperPlex.Stein
