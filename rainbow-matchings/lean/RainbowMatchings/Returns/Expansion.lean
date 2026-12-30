module

public import RainbowMatchings.Returns.Dynamics

@[expose] public section

/-! First returns and the exact complementary term, including all short indices. -/

namespace RainbowMatchings.Returns

open Finset Local
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- Apply the transition repeatedly, retaining the zero row at the empty state. -/
def run (s : Fin n) (χ : Coloring n) (i : ℕ) (F : Vec n) : Vec n :=
  (step s χ)^[i] F

def evalRow (s : Fin n) (χ : Coloring n) (i : ℕ) (F : Vec n) : ℝ :=
  readout s χ (run s χ i F)

def coeff (s : Fin n) (χ : Coloring n) (i : ℕ) : ℝ :=
  evalRow s χ i unitVec

lemma run_succ (s : Fin n) (χ : Coloring n) (i : ℕ) (F : Vec n) :
    run s χ (i+1) F = step s χ (run s χ i F) :=
  Function.iterate_succ_apply' _ _ _

lemma run_combine (s : Fin n) (χ : Coloring n) (i : ℕ) (F : Vec n) (r : ℝ) (G : Vec n) :
    run s χ i (combine F r G) = combine (run s χ i F) r (run s χ i G) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run_succ, ih, step_combine, run_succ, run_succ]

lemma eval_combine (s : Fin n) (χ : Coloring n) (i : ℕ) (F : Vec n) (r : ℝ) (G : Vec n) :
    evalRow s χ i (combine F r G) = evalRow s χ i F * r + evalRow s χ i G := by
  unfold evalRow
  rw [run_combine, readout_combine]

lemma eval_zero (s : Fin n) (χ : Coloring n) (i : ℕ) : evalRow s χ i 0 = 0 := by
  have he : combine (0 : Vec n) 1 0 = 0 := by funext d S; simp [combine]
  have hh := eval_combine s χ i 0 1 0
  rw [he, mul_one] at hh
  linarith

lemma coeff_zero (s : Fin n) (χ : Coloring n) : coeff s χ 0 = 0 :=
  readout_unit s χ

lemma eval_full (s : Fin n) (χ : Coloring n) (i j : ℕ) :
    evalRow s χ i (full s χ j) =
      coeff s χ i * b s χ j + evalRow s χ i (marked s χ j) := by
  rw [decompose, eval_combine, coeff]

lemma eval_next (hn : 4 ≤ n) (hf : Factorization s χ) (i j : ℕ) :
    evalRow s χ i (marked s χ (j+1)) =
      coeff s χ (i+1) * b s χ j + evalRow s χ (i+1) (marked s χ j) := by
  rw [← step_full hn hf, ← eval_full]
  rfl

/-- Natural subtraction in the last term is exact because the initial marked vector is zero. -/
theorem expansion (hn : 4 ≤ n) (hf : Factorization s χ) (j D : ℕ) :
    ((j:ℝ)+1) * b s χ (j+1) =
      (∑ i ∈ range (D+1), coeff s χ i * back (b s χ) i j) +
      evalRow s χ D (marked s χ (j-D)) := by
  induction D with
  | zero =>
    rw [← readout_full hn hf, sum_range_one, Nat.sub_zero]
    rw [back, if_pos (Nat.zero_le _), Nat.sub_zero]
    exact eval_full s χ 0 j
  | succ D ih =>
    rw [sum_range_succ, ih, add_assoc]
    congr 1
    by_cases h : D+1 ≤ j
    · rw [show j-D = j-(D+1)+1 by omega, eval_next hn hf, back, if_pos h]
    · rw [Nat.sub_eq_zero_of_le (by omega : j ≤ D),
        Nat.sub_eq_zero_of_le (by omega : j ≤ D+1), marked_zero, eval_zero, eval_zero,
        back, if_neg h, mul_zero, zero_add]

lemma initial_eq (hn : 4 ≤ n) (hf : Factorization s χ) (j : ℕ) :
    ((j:ℝ)+1) * b s χ (j+1) =
      ∑ i ∈ range (j+1), coeff s χ i * b s χ (j-i) := by
  rw [expansion hn hf j j, Nat.sub_self, marked_zero, eval_zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [back, if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

end

end RainbowMatchings.Returns
