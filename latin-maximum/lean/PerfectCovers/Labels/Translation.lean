module

public import PerfectCovers.Labels.Scalar
public import PerfectCovers.LocalLaw.Projection
public import PerfectCovers.Rigidity.Moments

@[expose] public section

/-! Translating the first part and measuring the cost by dual orthogonality. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Labelling

variable {n : ℕ} {L : Square n} {A : Finset (Point n)} {M K d ε : ℝ}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

def translate (a : Coord n → G) (t : G) : Coord n → G :=
  fun w => if w.1 = 0 then a w - t else a w

theorem translate_defect (L : Square n) (a : Coord n → G) (t : G) (p : Cell n) :
    defect L (translate a t) p = defect L a p - t := by
  rw [defect,defect,Fin.sum_univ_three,Fin.sum_univ_three]
  simp [translate,vertex_first]
  abel

theorem translate_rays {s : Point n} (a : Coord n → G) (t : G) (χ : AddChar G ℂ)
    (h : Rays M s (frequency a χ)) : Rays M s (frequency (translate a t) χ) := by
  intro i
  obtain ⟨c,hc,he⟩ := h i
  by_cases hi : i = 0
  · refine ⟨c*χ t,by rw [norm_mul,hc,χ.norm_apply,one_mul],?_⟩
    simp only [frequency,translate,hi,if_true,mul_assoc,← χ.map_add_eq_mul,
      add_sub_cancel] 
    simpa [frequency,hi,add_comm t] using he
  · exact ⟨c,hc,by simpa [frequency,translate,hi] using he⟩

theorem orthogonal_cost (b t : G) :
    ∑ χ : AddChar G ℂ, ‖χ b-χ t‖^2 = if b ≠ t then 2*(Fintype.card G:ℝ) else 0 := by
  by_cases h : b = t
  · simp [h]
  simp only [Local.projection_identity,AddChar.norm_apply,sum_sub_distrib,
    ← mul_sum,← Complex.re_sum,mul_comm (conj _),char_orthogonal,if_neg (Ne.symm h),
    if_pos h,Complex.zero_re,mul_zero,sub_zero,sum_const,card_univ,AddChar.card_eq,
    nsmul_eq_mul,one_pow]
  ring

def error (c : AddChar G ℂ → ℂ) (b : G) : ℝ := ∑ χ : AddChar G ℂ, ‖c χ * χ b - 1‖^2

theorem control (c : AddChar G ℂ → ℂ) (hc : ∀ χ, ‖c χ‖ = 1) (b t : G)
    (ht : error c t ≤ error c b) :
    (if b ≠ t then 2*(Fintype.card G:ℝ) else 0) ≤ 4 * error c b := by
  rw [← orthogonal_cost]
  have h (χ : AddChar G ℂ) : ‖χ b-χ t‖^2 ≤
      2*(‖c χ*χ b-1‖^2 + ‖c χ*χ t-1‖^2) := by
    have hu := square_split (c χ*χ b) 1 (c χ*χ t)
    rwa [norm_sub_rev 1,← mul_sub,norm_mul,hc,one_mul] at hu
  refine (sum_le_sum (fun χ _ => h χ)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  unfold error at *
  linarith only [ht]

end Labelling

end

end PerfectCovers
