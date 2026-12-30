module

public import PerfectCovers.LocalLaw.Stars
public import PerfectCovers.LocalLaw.Average

@[expose] public section

/-! Uniform local bounds prior to the choice of exceptional vertices. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

open Real

theorem pointwise (h : Input L U (frequency a χ) C t)
    (hb : ((badCells L a).card:ℝ) ≤ C*n) (w : Coord n) :
    (n:ℝ)*‖ratio U (frequency a χ) w - star L (frequency a χ) w‖ ≤
      80*C^2*(1+√(badStar L a w).card) := by
  let v := frequency a χ
  let z := ratio U v w
  let m := main U v t
  let s := star L v w
  let b := √(badStar L a w).card
  have he : ‖z-s‖ ≤ ‖m*(1+z)-(1+s)‖ + ‖m-1‖*‖1+z‖ := by
    rw [← norm_mul]
    rw [show z-s = (m*(1+z)-(1+s)) - (m-1)*(1+z) by ring]
    exact norm_sub_le _ _
  have hs : (n:ℝ)*‖m*(1+z)-(1+s)‖ ≤ 3*C+4*C*b := star_drift h w
  have hm : (n:ℝ)*‖m-1‖ ≤ 13*C^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast h.peak.size : (0:ℝ)<n)).mp (main_bound h hb)
  have hc : C ≤ C^2 := by nlinarith [h.cap]
  have hw : ‖1+z‖ ≤ 4 := h.ratio_le w
  have hp := mul_le_mul hm hw (norm_nonneg _) (by positivity)
  have hx := mul_le_mul_of_nonneg_right hc (show 0 ≤ b from sqrt_nonneg _)
  change (n:ℝ)*‖z-s‖ ≤ 80*C^2*(1+b)
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n),hs,hp,hx,hc,
    sq_nonneg C,show 0 ≤ C^2*b from mul_nonneg (sq_nonneg _) (sqrt_nonneg _)]

theorem control : Control := by
  intro K hK m hm S H hH hF a ψ V r h hb
  have he : ((badCells S a).card:ℝ) ≤ K*(m:ℝ) := by exact_mod_cast hb
  exact ⟨h.total_zero,average h he,main_bound h he,pointwise h he⟩

end Local

end

end PerfectCovers
