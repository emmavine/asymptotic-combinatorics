module

public import ProperPlex.Stein.Moments

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

namespace Box

variable (B : Box Ω J)

def avg (g : Ω → ℝ) : ℝ := ∑ ω ∈ B.S, B.μ ω * g ω

theorem T_untilted (g : Ω → ℝ) : B.T 0 g = B.avg g := by
  simp [T,E,avg]

def quad (c : J → ℝ) (ω : Ω) : ℝ := ∑ a, c a * (B.X a ω)^2

def mean (c : J → ℝ) : ℝ := ∑ a, c a * B.σ a a

theorem sq_avg (c : J → ℝ) :
    B.avg (B.quad c ^ 2) = ∑ a, ∑ b, c a * c b * B.avg (B.X a ^ 2 * B.X b ^ 2) := by
  simp only [avg,Pi.pow_apply,Pi.mul_apply,quad,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm (s := B.S)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := B.S)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem fourth_zero (ib : Relations B u 0) (h : Bounds B L u v) (a b : J) :
    |B.avg (B.X a ^ 2 * B.X b ^ 2) - (B.σ a a * B.σ b b + 2 * B.σ a b ^ 2)| ≤ 4*u^6 := by
  have he := fourth ib h le_rfl a b
  rw [B.T_one,mul_one,B.T_untilted,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  simpa using he

theorem sq_deviation (ib : Relations B u 0) (h : Bounds B L u v) (c : J → ℝ) (a b : J) :
    c a * c b * B.avg (B.X a ^ 2 * B.X b ^ 2) ≤
      c a * B.σ a a * (c b * B.σ b b) +
      ((c a)^2 + (c b)^2) * |B.σ a b| * v +
      |c a| * |c b| * (4 * u^6) := by
  let d := B.avg (B.X a ^ 2 * B.X b ^ 2) - (B.σ a a * B.σ b b + 2 * B.σ a b ^ 2)
  have he : c a * c b * d ≤ |c a| * |c b| * (4*u^6) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (B.fourth_zero ib h _ _) (by positivity)
  have hσ : B.σ a b ^ 2 ≤ |B.σ a b| * v := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_left (h.entry _ _) (by positivity)
  have hx : 2*c a*c b*B.σ a b ^ 2 ≤ ((c a)^2 + (c b)^2) * |B.σ a b| * v := by
    rw [mul_assoc ((c a)^2 + (c b)^2)]
    exact mul_le_mul (by nlinarith [sq_nonneg (c a - c b)]) hσ (sq_nonneg _) (by positivity)
  dsimp only [d] at he
  linarith only [he,hx]

end Box

end

end ProperPlex.Stein
