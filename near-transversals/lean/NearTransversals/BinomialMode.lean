module

public import NearTransversals.DegreeBound
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Choice of the radius in the marking variable

The target term is tied for the maximum with its predecessor.
The radius stays finite at the top degree.
-/

namespace NearTransversals

open Finset

noncomputable section

def markerRadius (n j : ℕ) : ℝ := j / ((n-j : ℕ) + (1:ℝ))

def binWeight (n : ℕ) (r : ℝ) (i : ℕ) := (n.choose i : ℝ) * r^i

variable {n j : ℕ} {r : ℝ}

theorem markerRadius_pos (n : ℕ) (hj : 0 < j) : 0 < markerRadius n j := by
  unfold markerRadius
  positivity

theorem binWeight_step (n i : ℕ) (r : ℝ) :
    binWeight n r (i+1) * (i+1 : ℝ) = binWeight n r i * ((n-i : ℕ)*r) := by
  have he : (n.choose (i+1) : ℝ) * (i+1:ℝ) = (n.choose i : ℝ) * (n-i : ℕ) :=
    by exact_mod_cast Nat.choose_succ_right_eq n i
  simp only [binWeight, pow_succ]
  linear_combination r^i * r * he

theorem binWeight_up {i : ℕ} (h : i < j) (hn : j ≤ n) :
    binWeight n (markerRadius n j) i ≤ binWeight n (markerRadius n j) (i+1) := by
  have h0 := markerRadius_pos n (Nat.zero_lt_of_lt h)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < i+1 by positivity)
  rw [binWeight_step]
  apply mul_le_mul_of_nonneg_left _ (by unfold binWeight; positivity)
  rw [markerRadius, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have he : ((n-j : ℕ):ℝ) + 1 ≤ ((n-i : ℕ):ℝ) := by exact_mod_cast (show n-j+1 ≤ n-i by omega)
  rw [mul_comm]
  exact mul_le_mul he (by exact_mod_cast h) (by positivity) (by positivity)

theorem binWeight_down {i : ℕ} (h : j ≤ i) :
    binWeight n (markerRadius n j) (i+1) ≤ binWeight n (markerRadius n j) i := by
  have h0 : 0 ≤ markerRadius n j := by unfold markerRadius; positivity
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < i+1 by positivity)
  rw [binWeight_step]
  apply mul_le_mul_of_nonneg_left _ (by unfold binWeight; positivity)
  rw [markerRadius, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have he : ((n-i : ℕ):ℝ) ≤ ((n-j : ℕ):ℝ) + 1 :=
    by exact_mod_cast (show n-i ≤ n-j+1 by omega)
  rw [mul_comm (i+1:ℝ)]
  exact mul_le_mul he (by exact_mod_cast h.trans (Nat.le_succ i)) (by positivity) (by positivity)

theorem binWeight_max (hn : j ≤ n) (i : ℕ) :
    binWeight n (markerRadius n j) i ≤ binWeight n (markerRadius n j) j := by
  rcases le_total i j with hij | hij
  · induction hij using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (binWeight_up hi hn).trans ih
  · induction i, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (binWeight_down hi).trans ih

theorem binWeight_sum (n : ℕ) (r : ℝ) :
    ∑ i ∈ range (n+1), binWeight n r i = (1+r)^n := by
  rw [add_comm 1 r, add_pow]
  exact sum_congr rfl fun _ _ => by rw [binWeight, one_pow, mul_one, mul_comm]

theorem binWeight_dominates (hn : j ≤ n) :
    (1+markerRadius n j)^n ≤ (n+1:ℝ) * binWeight n (markerRadius n j) j := by
  rw [← binWeight_sum]
  exact (sum_le_sum fun i _ => binWeight_max hn i).trans_eq (by simp)

theorem marker_bound (a : ℕ → ℂ) (hj : 0 < j) (hn : j ≤ n) {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ i ∈ range (n+1), z^i * ((binWeight n (markerRadius n j) i : ℂ)*a i)‖ ≤
        (1+markerRadius n j)^n * M) :
    ‖a j‖ ≤ (n+1:ℝ)*M := by
  let r := markerRadius n j
  have hr : 0 < r := markerRadius_pos n hj
  have hp : 0 < binWeight n r j := by
    unfold binWeight
    have := Nat.choose_pos hn
    positivity
  have hh := coefficient_bound (range (n+1)) (fun i => i) (fun i => (binWeight n r i : ℂ)*a i)
    (fun _ hi => mem_range.mp hi) (Nat.lt_succ_of_le hn) hu
  rw [sum_filter, sum_ite_eq' _ j, if_pos (mem_range.mpr (Nat.lt_succ_of_le hn)), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at hh
  apply le_of_mul_le_mul_left _ hp
  exact (hh.trans (mul_le_mul_of_nonneg_right (binWeight_dominates hn) hm)).trans_eq (by ring)

end

end NearTransversals
