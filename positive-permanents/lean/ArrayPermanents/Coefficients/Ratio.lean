module

public import ArrayPermanents.Coefficients.PairMean

@[expose] public section

/-! Elementary bounds for the second-order normalization. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


def ratio (n : ℕ) := (n:ℝ)/(n-1)

theorem ratio_bounds (hn : 2 ≤ n) : 1 ≤ ratio n ∧ ratio n ≤ 2 ∧ ratio n - 1 ≤ 2/(n:ℝ) := by
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n - 1 := by linarith
  unfold ratio
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith
  field_simp
  linarith

theorem ratio_power (hn : 2 ≤ n) (d : ℕ) :
    ratio n ^ d - 1 ≤ 2*(2^d - 1)/(n:ℝ) := by
  obtain ⟨hl,hu,he⟩ := ratio_bounds hn
  induction d with
  | zero => simp
  | succ d ih =>
    have ht := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (one_le_pow₀ (n:=d) hl))
    rw [pow_succ,pow_succ]
    simp only [div_eq_mul_inv] at he ih ⊢
    linarith

theorem scaled_density (hd : 0 < d) (hn : 2 ≤ n) (hw : Polystochastic w) :
    |ratio n ^ d * (density w - 1/(n:ℝ)) - density w| ≤ 3*2^d/(n:ℝ) := by
  obtain ⟨hl,hu,he⟩ := ratio_bounds hn
  have ht := mul_le_of_le_one_right (sub_nonneg.mpr (one_le_pow₀ (n:=d) hl))
    (hw.density_le_one hd (by omega))
  have hr := ratio_power hn d
  have hh : 0 ≤ ratio n ^ d := (zero_le_one.trans (one_le_pow₀ hl))
  have hs : ratio n ^ d / n ≤ 2^d / (n:ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hu _) (by positivity)
  have he' : 0 ≤ (ratio n ^ d - 1)*density w :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hl)) hw.density_nonneg
  rw [abs_le]
  have hx : 0 ≤ ratio n ^ d / n := by positivity
  have hy : (0:ℝ) ≤ 1/n := by positivity
  have hz : (0:ℝ) ≤ 2^d/n := by positivity
  simp only [div_eq_mul_inv] at hr hs hx hy hz ⊢
  constructor <;> linarith

theorem choose_two (k : ℕ) : (k.descFactorial 2:ℝ) = 2*(k.choose 2:ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  norm_num [Nat.factorial]

theorem choose_two_bound (hk : k ≤ n) : (k.choose 2:ℝ) ≤ (n:ℝ)^2 := by
  have hp : (k.descFactorial 2:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (Nat.descFactorial_le_pow k 2).trans (Nat.pow_le_pow_left hk 2)
  rw [choose_two] at hp
  linarith [Nat.cast_nonneg (α:=ℝ) (k.choose 2)]

end

end ArrayPermanents.Coefficients
