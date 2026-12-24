module

public import Gray.BetheBoundary
public import Gray.BregmanProof
public import Gray.Definitions

/-!
# Schrijver's lower bound for the perfect matchings of a regular bipartite graph
-/

@[expose] public section

open Finset Real Equiv BeyondBethe

noncomputable section

namespace Gray3.Bipartite

variable {α : Type} [Fintype α] [DecidableEq α]

structure Regular (R : α → α → Prop) [DecidableRel R] (d : ℕ) : Prop where
  row : ∀ i, (univ.filter (R i)).card = d
  col : ∀ j, (univ.filter fun i => R i j).card = d

def b (d : ℕ) := log d + ((d : ℝ) - 1) * log (1 - 1 / (d : ℝ))

lemma b_formula {d : ℕ} (hd : 0 < d) :
    (d : ℝ) * (negMulLog (1 / d) + (1 - 1 / d) * log (1 - 1 / d)) = b d := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [b, mul_add, ← mul_assoc, show (d:ℝ) * (1 - 1 / d) = d - 1 by field_simp]
  congr 1
  rw [negMulLog, one_div, log_inv]
  field_simp

variable (R : α → α → Prop) [DecidableRel R]

def adj : Matrix α α ℝ := fun i j => if R i j then 1 else 0
def uniform (d : ℕ) : Matrix α α ℝ := fun i j => if R i j then 1 / (d : ℝ) else 0

omit [DecidableEq α] in
lemma uniform_ds {d : ℕ} (hd : 0 < d) (hr : Regular R d) :
    IsDoublyStochastic (uniform R d) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨fun i j => by unfold uniform; split <;> positivity, fun i => ?_, fun j => ?_⟩
  · unfold uniform
    rw [← sum_filter, sum_const, hr.row, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
  · unfold uniform
    rw [← sum_filter, sum_const, hr.col, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']

lemma permanent_counts : (adj R).permanent = (Bregman.good R).card := by
  rw [← Matrix.permanent_transpose]
  simp only [Matrix.permanent, Matrix.transpose_apply, adj, Fintype.prod_boole]
  simp [Bregman.good, sum_boole]

omit [DecidableEq α] in
lemma entropy_uniform {d : ℕ} (hd : 0 < d) (hr : Regular R d) :
    Bethe.entropy (uniform R d) = Fintype.card α * b d := by
  let f := fun x : ℝ => negMulLog x + (1-x) * log (1-x)
  have hz : f 0 = 0 := by simp [f]
  have he (i j) : f (uniform R d i j) = if R i j then f (1 / (d:ℝ)) else 0 := by
    unfold uniform
    split <;> simp [hz]
  change ∑ i, ∑ j, f (uniform R d i j) = _
  have hh (i : α) : ∑ j, f (uniform R d i j) = b d := by
    simp_rw [he]
    rw [← sum_filter, sum_const, hr.row, nsmul_eq_mul]
    exact b_formula hd
  rw [sum_congr rfl fun i _ => hh i, sum_const, card_univ, nsmul_eq_mul]

theorem schrijver_exp {d : ℕ} (hd : 0 < d) (hr : Regular R d) :
    exp (Fintype.card α * b d) ≤ (Bregman.good R).card := by
  have ha : Matrix.Nonnegative (adj R) := fun i j => by unfold adj; split <;> norm_num
  have hx : BetheAdmissible (adj R) (uniform R d) := by
    refine ⟨uniform_ds R hd hr, ?_⟩
    intro i j
    by_cases h : R i j <;> simp [adj, uniform, h]
  have hh := Bethe.admissible ha hx
  rw [Bethe.objective_split, entropy_uniform R hd hr, permanent_counts] at hh
  have hlog (i j) : log (adj R i j) = 0 := by unfold adj; split <;> simp
  simpa only [hlog, mul_zero, sum_const_zero, add_zero] using hh

theorem count_pos {d : ℕ} (hd : 0 < d) (hr : Regular R d) :
    0 < (Bregman.good R).card := by
  exact_mod_cast (exp_pos _).trans_le (schrijver_exp R hd hr)

theorem schrijver {d : ℕ} (hd : 0 < d) (hr : Regular R d) :
    Fintype.card α * b d ≤ log (Bregman.good R).card := by
  simpa only [log_exp] using log_le_log (exp_pos _) (schrijver_exp R hd hr)

end Gray3.Bipartite
