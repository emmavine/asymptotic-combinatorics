module

public import PerfectCovers.LocalLaw.Average
public import PerfectCovers.LocalLaw.Degrees

@[expose] public section

/-! Uniform pointwise and total change of the local increments. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

open Real

variable {r : ℂ} {z : Point n} {E : Finset (Coord n)} {ρ : ℝ}

def amp (C : ℝ) := 80*C^2

theorem amp_ge (hC : 1 ≤ C) : 1 ≤ amp C := by unfold amp; nlinarith
theorem amp_pos (hC : 1 ≤ C) : 0 < amp C := one_pos.trans_le (amp_ge hC)

theorem inv_order (hn : 0 < n) :
    (1:ℝ) ≤ √n ∧ √n ≤ n := by
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨le_sqrt_of_sq_le (by simpa using he),sqrt_cap he⟩

theorem rate_simp (hn : 0 < n) (x : ℝ) :
    x / √n * (n:ℝ) = x*√n := by
  have ht : (0:ℝ) < n := by positivity
  have he := sqrt_pos.mpr ht
  conv_lhs => rhs; rw [← sq_sqrt ht.le]
  field_simp

theorem small_error (hn : 0 < n) (hL : IsLatin L)
    (h : Estimates L (frequency a χ) a r z C) (w : Coord n) :
    ‖z w - star L (frequency a χ) w‖ ≤ 2*amp C / √n := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ))
  rw [rate_simp hn,mul_comm _ (n:ℝ)]
  refine (h.local_bound w).trans ?_
  unfold amp
  rw [mul_comm (2:ℝ) (80*C^2),mul_assoc (80*C^2) 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [(inv_order hn).1,sqrt_le_sqrt (bad_le hL a w)]

theorem outside (hn : 0 < n) (hL : IsLatin L) (h : Estimates L (frequency a χ) a r z C)
    (hl : ∀ w ∉ E, ((badStar L a w).card:ℝ) ≤ ρ*n) {w} (hw : w ∉ E) :
    ‖z w‖ ≤ 2*amp C / √n + 2*ρ := by
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (small_error hn hL h w) ?_)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  linarith only [star_le hn L a χ w,hl w hw]

theorem total_shift (hn : 0 < n) (hC : 1 ≤ C) (h : Estimates L (frequency a χ) a r z C)
    (hb : ((badCells L a).card:ℝ) ≤ C*n) :
    ∑ w, ‖z w - star L (frequency a χ) w‖ ≤ 9*C*amp C := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  rw [mul_sum]
  have he (w : Coord n) : √(badStar L a w).card ≤ 1+((badStar L a w).card:ℝ) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) (badStar L a w).card]
  calc
    _ ≤ ∑ w, amp C * (2+((badStar L a w).card:ℝ)) := sum_le_sum fun w _ =>
      (h.local_bound w).trans
        (mul_le_mul_of_nonneg_left (by linarith [he w]) (amp_pos hC).le)
    _ = amp C * (3*(n:ℝ)*2 + 3*(badCells L a).card) := by
      rw [← mul_sum,sum_add_distrib,bad_degree]
      simp [Coord]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) n)
      have ht : 3*(n:ℝ)*2 + 3*(badCells L a).card ≤ 9*C*n := by linarith
      exact (mul_le_mul_of_nonneg_left ht (amp_pos hC).le).trans_eq (by ring)

theorem total_l1 (hn : 0 < n) (hC : 1 ≤ C) (h : Estimates L (frequency a χ) a r z C)
    (hb : ((badCells L a).card:ℝ) ≤ C*n) : ∑ w, ‖z w‖ ≤ 15*C*amp C := by
  refine (sum_le_sum (fun w _ => norm_le_norm_sub_add (z w) (star L (frequency a χ) w))).trans ?_
  rw [sum_add_distrib]
  linarith only [total_shift hn hC h hb,star_l1 hn χ hb,
    mul_le_mul_of_nonneg_left (amp_ge hC) (le_trans zero_le_one hC)]

end Local

end

end PerfectCovers
