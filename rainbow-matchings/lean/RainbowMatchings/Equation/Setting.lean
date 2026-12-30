module

public import RainbowMatchings.Reduction

@[expose] public section

/-! A finite family of coefficient equations at either precision. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter

namespace Equation

variable {L n d : ℕ} {a g C R : ℝ} {f : ℕ → ℝ}

def step (a g : ℝ) (f : ℕ → ℝ) (j : ℕ) :=
  (-1/2+a)*back f 1 j + (2*a)*back f 2 j + ((-5/2+4*g)*a)*back f 3 j

def cut (L : ℕ) (f : ℕ → ℝ) (j : ℕ) := if j ≤ L then f j else 0

def defect (a g : ℝ) (f : ℕ → ℝ) (j : ℕ) := ((j:ℝ)+1)*f (j+1) - step a g f j

structure Data (L : ℕ) (a g C R : ℝ) (f : ℕ → ℝ) : Prop where
  start : f 0 = 1
  cap : ∀ j ≤ L, |f j| ≤ C * (1/16:ℝ)^j
  recurrence : ∀ j ≤ L, |defect a g f j| ≤ C * (1/16:ℝ)^j * R
  large : ∀ j ≥ L, (1/4:ℝ)^j ≤ R
  small : |g| ≤ 1
  Cge : 1 ≤ C
  lo : 0 ≤ a
  hi : a ≤ 1
  pos : 0 ≤ R
  sq : a^2 ≤ R

theorem delayed (d : ℕ) (hd : 16 ≤ d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ n/d, (1/4:ℝ)^j ≤ 1/(n:ℝ)^2 := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)
  have he := ht.const_mul ((2*(d:ℝ))^2)
  rw [mul_zero] at he
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds one_pos))
  refine ⟨(J+1)*d,?_⟩
  intro n hn j hj
  have hg : J+1 ≤ n / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hn
  have hl : n < (j+1)*d := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (by omega)
  have h₁ : n ≤ 2*d*j := by
    have := Nat.mul_le_mul_right d (by omega : j+1 ≤ 2*j)
    rw [mul_right_comm]
    omega
  have hd' : 0 < d := by omega
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  rw [le_div_iff₀ (by positivity)]
  have he' : (n:ℝ) ≤ 2*d*j := by exact_mod_cast h₁
  calc
    _ ≤ (1/4:ℝ)^j * (2*(d:ℝ)*j)^2 := by gcongr
    _ = (2*(d:ℝ))^2 * (j^2 * (1/4:ℝ)^j) := by ring
    _ ≤ _ := (hJ j (by omega)).le

theorem Data.lower (h : Data L a g C R f) : 0 ≤ C := zero_le_one.trans h.Cge

theorem Data.truncated (h : Data L a g C R f) (j : ℕ) :
    |cut L f j| ≤ C*(1/16:ℝ)^j := by
  have := h.lower
  unfold cut
  split
  · exact h.cap j ‹_›
  · rw [abs_zero]; positivity

theorem Data.shift (h : Data L a g C R f) (j i : ℕ) (hi : i ≤ 3) :
    |back (cut L f) i j| ≤ 4096 * (C*(1/16:ℝ)^j) := by
  have hc := h.lower
  rw [back]
  split
  · rename_i hij
    apply (h.truncated _).trans
    have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) hi
    have he := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C * (1/16:ℝ)^(j-i))
    rw [mul_assoc,mul_assoc,← pow_add _ _ i,Nat.sub_add_cancel hij] at he
    linarith
  · rw [abs_zero]; positivity

end Equation

end

end RainbowMatchings
