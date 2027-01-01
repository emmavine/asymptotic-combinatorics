module

public import SteinerMatchings.Matrices.Split

@[expose] public section

/-! Polynomial identities with the projected letters and the normalized diagonal. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions

namespace Matrices

variable {r n : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)} {t : ℝ}

def polynomial {d : ℕ} (a : Word d n → ℂ) (s : Finset (Fin d)) (v z : Vec (Fin n)) :=
  ∑ x, a x * ∏ j ∈ s, Sectors.cross v z (x j)

theorem polynomial_add {d : ℕ} (a b : Word d n → ℂ) (s : Finset (Fin d)) (v z : Vec (Fin n)) :
    polynomial a s v z + polynomial b s v z = polynomial (fun x => a x + b x) s v z := by
  simp only [polynomial,add_mul,sum_add_distrib]

theorem entry_read (hn : 0 < n) (w : Table (r+2) n) (v : Vec (Fin n)) (f : Fin n → Fin n → ℂ) :
    ∑ x, entry w v x * f (x 0) (x (Fin.succ 0)) =
    ∑ i, ∑ j, reduced w v i j / (n:ℂ) * f i j := by
  rw [Laws.sum_cons]
  refine sum_congr rfl fun i _ => ?_
  rw [Laws.sum_cons]
  refine sum_congr rfl fun j _ => ?_
  simp only [entry,cons_zero,cons_succ,sum_const,card_univ,card_word,nsmul_eq_mul,Nat.cast_pow,
    pow_succ]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem pair_eval (hn : 0 < n) (hv : energy v = 1) (w : Table (r+2) n) (z : Vec (Fin n)) :
    polynomial (entry w v) (front r) v z =
    evaluate w (Fin.cons (Sectors.across v z) (Fin.cons (Sectors.across v z) (fun _ => v))) := by
  simp only [polynomial,front,prod_pair (first_ne _)]
  rw [entry_read hn w v (fun i j => Sectors.cross v z i * Sectors.cross v z j), reduced_apply hv]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : Sectors.cross v z i * Sectors.cross v z j =
      (n:ℂ) * (Sectors.across v z i * Sectors.across v z j) := by
    rw [Sectors.cross,Sectors.cross,← root_sq n]
    ring
  rw [he,← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hn.ne'),mul_assoc]

theorem pair_split (hn : 0 < n) (hv : energy v = 1) (w : Table (r+2) n) (z : Vec (Fin n)) :
    polynomial (diag w v) (front r) v z + polynomial (off w v) (front r) v z =
    evaluate w (Fin.cons (Sectors.across v z) (Fin.cons (Sectors.across v z) (fun _ => v))) := by
  simp only [polynomial_add,diag_off]
  exact pair_eval hn hv w z

theorem diag_eval (hn : 0 < n) (hc : Exposure.Repetition w) (hr : 0 < r)
    (hz : Laws.linear v = 0) (z : Vec (Fin n)) :
    polynomial (diag w v) (front r) v z = (value w v : ℂ)/n * Diagonal.pair v z := by
  let f := fun i j => if i = j then Sectors.cross v z i * Sectors.cross v z j else 0
  have he : polynomial (diag w v) (front r) v z =
      ∑ x, entry w v x * f (x 0) (x (Fin.succ 0)) := by
    refine sum_congr rfl fun x _ => ?_
    rw [front,prod_pair (first_ne _),diag]
    unfold f
    split <;> simp
  rw [he,entry_read hn]
  simp only [f,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  rw [Diagonal.pair,neg_div,mul_neg,sum_div, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := repeated_entry hc hn hr hz i
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linear_combination (Sectors.cross v z i)^2 * hi

end Matrices

end

end SteinerMatchings
