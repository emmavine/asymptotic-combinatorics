module

public import PerfectCovers.Half.Skeleton
public import PerfectCovers.LocalLaw.Degrees

@[expose] public section

/-! Degree truncation and the real part of the summed defect law. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Rigidity

namespace Half

variable {n : ℕ} {L : Square n} {u : Point n}
  {G : Type} [AddCommGroup G] [Fintype G]

variable {d ρ : ℝ} {C : ℕ} {p : AddChar G ℂ → Point n} {a : Coord n → G}

def large (L : Square n) (a : Coord n → G) (ρ : ℝ) :=
  univ.filter fun w => ρ*n < ((badStar L a w).card:ℝ)

theorem low_star {w : Coord n} (hw : w ∉ large L a ρ) :
    ((badStar L a w).card:ℝ) ≤ ρ*n := by
  by_contra! h
  exact hw (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem few_large (hn : 0 < n) (hr : 0 < ρ) (hb : (badCells L a).card ≤ C*n) :
    ((large L a ρ).card:ℝ) ≤ 3*C/ρ := by
  rw [le_div_iff₀ hr]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ))
  have he : ((badCells L a).card:ℝ) ≤ C*(n:ℝ) := by exact_mod_cast hb
  calc
    _ = ∑ _ ∈ large L a ρ, ρ*n := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ w ∈ large L a ρ, ((badStar L a w).card:ℝ) :=
      sum_le_sum fun _ hw => (mem_filter.mp hw).2.le
    _ ≤ ∑ w, ((badStar L a w).card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    _ ≤ _ := by rw [Local.bad_degree]; linarith

theorem large_law (hd : 0 < d) (hs : d ≤ 1/100) (h : Data L d C a p)
    {E : Finset (Coord n)} (he : ∀ χ, ‖weight L (p χ) - term L a E χ‖ ≤ d) :
    1/2+d ≤ law L a E := by
  have hh : ‖(∑ χ, weight L (p χ)) - ∑ χ, term L a E χ‖ ≤ Fintype.card G*d := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun χ _ => he χ).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq]
  have ht := (Complex.re_le_norm _).trans hh
  rw [Complex.sub_re] at ht
  have hn := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) n)
  have hc : (Fintype.card G:ℝ) ≤ 2*n := by linarith [h.small]
  rw [law,le_div_iff₀ (by positivity)]
  linarith only [h.mass,ht,h.small,mul_le_mul_of_nonneg_left hc hd.le,
    mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)]

end Half

end

end PerfectCovers
