module

public import ProperPlex.Stein.VarianceLocal

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

namespace Box

variable (B : Box Ω J)

theorem quad_row (h : Bounds B L u v) (c : J → ℝ) :
    (∑ a, ∑ b, ((c a)^2 + (c b)^2) * |B.σ a b| * v) ≤
      2*L*v*∑ a, c a ^ 2 := by
  have hv := h.low
  have he : (∑ a, ∑ b, c a ^ 2 * |B.σ a b| * v) ≤ L*v*∑ a, c a^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    rw [← sum_mul,← mul_sum,show L*v*c a^2 = c a^2*L*v by ring]
    gcongr
    exact h.row _
  have hx : ∑ a, ∑ b, c b ^ 2 * |B.σ a b| * v =
      ∑ a, ∑ b, c a ^ 2 * |B.σ a b| * v := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [h.symm b a]
  simp only [add_mul,sum_add_distrib]
  rw [hx]
  linarith only [he]

theorem quad_variance (ib : Relations B u 0) (h : Bounds B L u v) (c : J → ℝ) :
    B.avg (B.quad c ^ 2) ≤ (B.mean c)^2 + 2*L*v*(∑ a, c a^2)
      + (∑ a, |c a|)^2 * (4 * u^6) := by
  rw [B.sq_avg]
  apply (sum_le_sum fun a (_ : a ∈ univ) =>
    sum_le_sum fun b (_ : b ∈ univ) => B.sq_deviation ib h c a b).trans
  simp only [sum_add_distrib]
  rw [show (B.mean c)^2 = ∑ a, ∑ b, c a * B.σ a a * (c b * B.σ b b) by
    simp only [mean,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]]
  rw [show (∑ a, |c a|)^2 * (4*u^6) = ∑ a, ∑ b, |c a| * |c b| * (4*u^6) by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]]
  exact add_le_add_left (add_le_add_right (B.quad_row h c) _) _

theorem avg_abs_le (g : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hg : B.avg (g^2) ≤ a^2) : B.avg (fun ω => |g ω|) ≤ a := by
  have he : B.avg (fun ω => |g ω|)^2 ≤ B.avg (g^2) := by
    have hh := sum_sq_le_sum_mul_sum_of_sq_eq_mul B.S B.pos
      (r := fun ω => B.μ ω * |g ω|) (g := fun ω => B.μ ω * (g ω)^2)
      (fun ω hω => mul_nonneg (B.pos ω hω) (sq_nonneg _))
      (fun ω _ => by rw [mul_pow,sq_abs]; ring)
    rw [B.total,one_mul] at hh
    exact hh
  exact le_of_sq_le_sq (he.trans hg) ha

end Box

end

end ProperPlex.Stein
