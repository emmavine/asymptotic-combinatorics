module

public import RainbowMatchings.Equation.Polynomial

@[expose] public section

/-! Testing the finite recurrence with arbitrarily many shifts. -/

namespace RainbowMatchings.Euler

open Finset
open scoped BigOperators Classical

noncomputable section

variable {h L : ℕ} {C R : ℝ} {f w : ℕ → ℝ}

open Equation

/-- Coefficients of the truncated logarithmic derivative. -/
def a (w : ℕ → ℝ) (i : ℕ) := ((i:ℝ)+1) * w (i+1)

def residual (h : ℕ) (w f : ℕ → ℝ) (j : ℕ) :=
  ((j:ℝ)+1)*f (j+1) - ∑ i ∈ range (4*h+2), a w i * back f i j

def test (h L : ℕ) (w f v : ℕ → ℝ) :=
  ∑ j ∈ range (L+(4*h+2)), residual h w (cut L f) j * v j

/-- The shift calculation in Equation.Tests with an arbitrary cutoff. -/
lemma read_shift (f w : ℕ → ℝ) (L i : ℕ) (hi : i < 4*h+2) :
    ∑ j ∈ range (L+(4*h+2)), back (cut L f) i j * w j =
      moment L f (fun j => w (j+i)) := by
  let G := fun j => back (cut L f) i j * w j
  have he : ∑ j ∈ range i, G j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    exact show back (cut L f) i j * w j = 0 by rw [back,if_neg (by omega),zero_mul]
  change ∑ j ∈ range (L+(4*h+2)), G j = _
  rw [show L+(4*h+2) = i+(L+(4*h+2)-i) by omega,sum_range_add,he,zero_add]
  have hs : range (L+1) ⊆ range (L+(4*h+2)-i) := range_mono (by omega)
  rw [← sum_subset hs (f:=fun j => G (i+j)) (by
    intro j h₁ h₂
    rw [mem_range] at h₂
    simp [G,back,cut,show ¬ j ≤ L by omega]; omega)]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  simp [G,back,cut,show j ≤ L by omega,Nat.add_comm]; omega

lemma read_left (f w : ℕ → ℝ) (L h : ℕ) :
    ∑ j ∈ range (L+(4*h+2)), ((j:ℝ)+1)*cut L f (j+1)*w j =
      moment L f (fun j => (j:ℝ)*w (j-1)) := by
  rw [← sum_subset (range_mono (by omega : L ≤ L+(4*h+2)))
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

theorem test_eq (h L : ℕ) (w f v : ℕ → ℝ) :
    test h L w f v = moment L f (fun j => (j:ℝ)*v (j-1)) -
      ∑ i ∈ range (4*h+2), a w i * moment L f (fun j => v (j+i)) := by
  unfold test residual
  simp only [sub_mul, sum_sub_distrib, sum_mul, read_left]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← read_shift f v L i (mem_range.mp hi), mul_sum]
  exact sum_congr rfl fun j _ => mul_assoc _ _ _

def logSlope (h : ℕ) (w : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ range (4*h+2), a w i * x^i

lemma power_test (h L : ℕ) (w f : ℕ → ℝ) (x : ℝ) :
    test h L w f (fun j => x^j) = slope L f x - logSlope h w x * B L f x := by
  rw [test_eq, logSlope, sum_mul]
  simp only [power_shift, mul_assoc, Equation.slope]

end

end RainbowMatchings.Euler
