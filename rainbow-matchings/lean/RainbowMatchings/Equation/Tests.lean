module

public import RainbowMatchings.Equation.Defect

@[expose] public section

/-! Reindexing the coefficient equations against a sequence of test values. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter

namespace Equation

variable {L n d : ℕ} {a g C R : ℝ} {f : ℕ → ℝ}

def moment (L : ℕ) (f w : ℕ → ℝ) :=
  ∑ j ∈ range (L+1), f j * w j

theorem shift_read (f w : ℕ → ℝ) (L i : ℕ) (hi : i ≤ 3) :
    ∑ j ∈ range (L+4), back (cut L f) i j * w j =
      moment L f (fun j => w (j+i)) := by
  let G := fun j => back (cut L f) i j * w j
  have he : ∑ j ∈ range i, G j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    exact show back (cut L f) i j * w j = 0 by rw [back,if_neg (by omega),zero_mul]
  change ∑ j ∈ range (L+4), G j = _
  rw [show L+4 = i+(L+4-i) by omega,sum_range_add,he,zero_add]
  have hs : range (L+1) ⊆ range (L+4-i) := range_mono (by omega)
  rw [← sum_subset hs (f:=fun j => G (i+j)) (by
    intro j h₁ h₂
    rw [mem_range] at h₂
    simp [G,back,cut,show ¬ j ≤ L by omega]; omega)]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  simp [G,back,cut,show j ≤ L by omega,Nat.add_comm]; omega

theorem previous (f w : ℕ → ℝ) (L : ℕ) :
    ∑ j ∈ range (L+4), ((j:ℝ)+1)*cut L f (j+1)*w j =
      moment L f (fun j => (j:ℝ)*w (j-1)) := by
  rw [← sum_subset (range_mono (by omega : L ≤ L+4))
    (f:=fun j : ℕ => ((j:ℝ)+1)*cut L f (j+1)*w j) (by
      intro j h₁ h₂
      rw [mem_range] at h₂
      simp [cut,show ¬ j+1 ≤ L by omega])]
  rw [moment,sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [cut,if_pos (by omega),Nat.succ_sub_one,Nat.cast_succ]
  ring

theorem equation (f w : ℕ → ℝ) (a g : ℝ) (L : ℕ) :
    ∑ j ∈ range (L+4), defect a g (cut L f) j*w j =
      moment L f (fun j => (j:ℝ)*w (j-1)) -
        ((-1/2+a)*moment L f (fun j => w (j+1)) +
        (2*a)*moment L f (fun j => w (j+2)) +
        ((-5/2+4*g)*a)*moment L f (fun j => w (j+3))) := by
  rw [← previous,← shift_read f w L 1 (by decide),← shift_read f w L 2 (by decide),
    ← shift_read f w L 3 (by decide)]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [defect,step]
  ring

end Equation

end

end RainbowMatchings
