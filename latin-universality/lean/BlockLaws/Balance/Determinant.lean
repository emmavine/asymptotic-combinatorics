module

public import BlockLaws.Latin.Conclusion
public import BlockLaws.Exact.Profiles
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

namespace BlockLaws.Balance

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Matrix
open scoped Kronecker

def axis (p : Colour i → ℝ) : Matrix (Fin i) (Fin i) ℝ := Matrix.of (cov p)

theorem split_axis (p : Colour i → ℝ) :
    axis p = Matrix.diagonal (fun a => p (some a)) *
      (1 + Matrix.replicateCol Unit (fun _ => (-1:ℝ)) *
        Matrix.replicateRow Unit (fun b => p (some b))) := by
  ext a b
  rw [diagonal_mul,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply]
  simp only [axis,of_apply,cov,Fintype.sum_unique,replicateCol_apply,replicateRow_apply]
  by_cases he : a = b <;> simp [he]
  ring

/-- The probability of the omitted class is the last factor. -/
theorem det_axis (p : Colour i → ℝ) (hp : IsLaw p) :
    (axis p).det = ∏ a, p a := by
  rw [split_axis,det_mul,det_diagonal,det_one_add_replicateCol_mul_replicateRow]
  have ht := hp.2
  rw [Fintype.sum_option] at ht
  rw [Fintype.prod_option,dotProduct]
  simp only [mul_neg_one,sum_neg_distrib]
  rw [show (1:ℝ) + -∑ a, p (some a) = p none by linarith]
  exact mul_comm _ _

theorem det_equal_axis {m : ℕ} (hn : 0 < n) (he : n = (i+1)*m) :
    (axis (prob n (fun _ : Colour i => m))).det = (1/((i:ℝ)+1))^(i+1) := by
  have hh : (n:ℝ) = ((i:ℝ)+1)*m := by exact_mod_cast he
  have hc : (m:ℝ) / n = 1/((i:ℝ)+1) := by
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm,← hh]
  have hp : IsLaw (prob n (fun _ : Colour i => m)) :=
    Exact.prob_law hn (by simp [Colour,Fintype.card_option,he])
  rw [det_axis _ hp]
  simp [prob,hc,Colour,Fintype.card_option]

theorem kronecker_eq (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k) :
    V A s t u = (Matrix.of (gram A) ⊗ₖ (axis (prob n s) ⊗ₖ axis (prob n t))) ⊗ₖ
      axis (prob n u) := by
  ext ⟨⟨d,a,b⟩,c⟩ ⟨⟨e,x,y⟩,z⟩
  simp only [V,covariance,of_apply,pairCov,kronecker_apply,axis,mul_assoc]

theorem det_equal {m r : ℕ} (A : Array3 n 1) (hn : 0 < n) (he : n = (i+1)*m)
    (hg : gram A = fun _ _ => (r:ℝ)) :
    (V A (fun _ : Colour i => m) (fun _ : Colour i => m)
      (fun _ : Colour i => m)).det = (r:ℝ)^(i^3) / ((i:ℝ)+1) ^ (3*(i+1)*i^2) := by
  rw [kronecker_eq]
  simp only [det_kronecker,Fintype.card_prod,Fintype.card_fin,one_mul,pow_one,
    det_equal_axis hn he,hg,show (Matrix.of (fun _ _ : Fin 1 => (r:ℝ))).det = r by rw [det_unique]; rfl]
  rw [div_eq_mul_inv]
  simp only [one_div,mul_pow,← pow_mul,inv_pow]
  ring

end
end BlockLaws.Balance
