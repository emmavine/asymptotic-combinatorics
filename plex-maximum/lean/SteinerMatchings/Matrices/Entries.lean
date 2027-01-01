module

public import SteinerMatchings.Matrices.Diagonal

@[expose] public section

/-! Lifting the matrix coefficients to words of length d. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions

namespace Matrices

variable {r n : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)} {t : ℝ}

def front (r : ℕ) : Finset (Fin (r+2)) := {0, Fin.succ 0}

theorem first_ne (r : ℕ) : (0 : Fin (r+2)) ≠ Fin.succ 0 := (Fin.succ_ne_zero _).symm

@[simp] theorem front_card (r : ℕ) : (front r).card = 2 := card_pair (first_ne _)

def entry (w : Table (r+2) n) (v : Vec (Fin n)) (x : Word (r+2) n) :=
  reduced w v (x 0) (x (Fin.succ 0)) / (n:ℂ)^(r+1)

theorem entry_norm (w : Table (r+2) n) (v : Vec (Fin n)) (x : Word (r+2) n) :
    ‖entry w v x‖ = ‖reduced w v (x 0) (x (Fin.succ 0))‖ / (n:ℝ)^(r+1) := by
  rw [entry,norm_div,norm_pow,Complex.norm_natCast]

theorem entry_upper (hw : Balanced w) (hn : 0 < n) (hr : 2 ≤ r)
    (hv : Peak w t v) (hp : 0 ≤ value w v) (ha : ∀ i, amplitude v i ≤ 2)
    (x : Word (r+2) n) : ‖entry w v x‖ * (n:ℝ)^(r+2) ≤ 2^(r+2) := by
  rw [entry_norm,pow_succ (n:ℝ) (r+1),← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_comm]
  exact reduced_bound hw hn hr hv hp ha _ _

theorem entry_sum (hn : 0 < n) (w : Table (r+2) n) (v : Vec (Fin n)) :
    ∑ x, ‖entry w v x‖ =
      (∑ p : Fin n × Fin n, ‖reduced w v p.1 p.2‖)/(n:ℝ) := by
  rw [Laws.sum_cons,Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Laws.sum_cons,sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [entry_norm,cons_zero,cons_succ,sum_const,card_univ,card_word,nsmul_eq_mul,
    Nat.cast_pow,pow_succ]
  field_simp

theorem entry_sum_sq (hw : Balanced w) (hn : 0 < n) (hr : 0 < r)
    (hv : Peak w t v) : (∑ x, ‖entry w v x‖)^2 ≤ 2*(1-value w v) := by
  rw [entry_sum hn,div_pow,div_le_iff₀ (by positivity)]
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n × Fin n => (1:ℝ))
    (fun p => ‖reduced w v p.1 p.2‖)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_mul] at he
  refine he.trans ?_
  rw [Fintype.sum_prod_type,← sq,mul_comm (2*_)]
  exact mul_le_mul_of_nonneg_left (reduced_energy hw hn hr hv) (sq_nonneg _)

end Matrices

end

end SteinerMatchings
