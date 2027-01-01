module

public import NearTransversals.PeakDichotomy
public import NearTransversals.Gram

@[expose] public section

/-! Packing bound for separated stationary triples, including the empty family. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {w : Array3 n} {ε : ℝ} {I : Type*} [Fintype I] {U : I → Point n}

def mass (U : I → Point n) (i : Fin 3) := gram (fun a => block (U a) i)

theorem mass_eq (U : I → Point n) (i : Fin 3) :
    mass U i = ∑ a, ∑ b, ‖overlap (U a) (U b) i‖^2 := rfl

theorem mass_rank (h : ∀ a, UnitBlocks (U a)) (i : Fin 3) :
    (Fintype.card I:ℝ)^2 ≤ (n:ℝ) * mass U i := by
  simpa only [Fintype.card_fin,mass] using
    gram_rank (fun a => block (U a) i) (fun a => h a i)

theorem mass_lower (hp : ∀ a, Peak w ε (U a)) (hw : Polystochastic w) (hn : 0 < n)
    (hs : ε ≤ 1/100) (i : Fin 3) :
    3/4 * mass U i ≤ gram (fun a => doubleLift w i (U a)) := by
  have hh := gram_mono (fun a => projection w i (U a)) (fun a => deviation w i (U a))
    (fun a => doubleLift w i (U a)) (fun a b => split_inner (hp a) (hp b) hw hn i)
  refine le_trans ?_ hh
  rw [mass_eq,gram,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [projected_norm hw hn,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he (d : I) : (99:ℝ)/100 ≤ ‖form w (U d)‖ := by linarith [(hp d).1.2]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
    (mul_le_mul (he a) (he b) (by norm_num) (norm_nonneg _)) 2)

theorem mass_upper (h : ∀ a, UnitBlocks (U a)) (ha : ∀ a b, a ≠ b → Apart ε (U a) (U b))
    (hw : Polystochastic w) (hs : ε ≤ 1/100) (i : Fin 3) :
    gram (fun a => doubleLift w i (U a)) ≤ (Fintype.card I:ℝ) + 1/4 * mass U (i+1) := by
  have hm : (Fintype.card I:ℝ) = ∑ a : I, ∑ b : I, if a=b then (1:ℝ) else 0 := by simp
  rw [gram,hm,mass_eq,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [double_inner hw,norm_mul,mul_pow]
  by_cases hab : a=b
  · subst b
    rw [overlap_self (h a),overlap_self (h a)]
    norm_num
  rw [if_neg hab,zero_add,mul_comm (1/4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hd : ‖overlap (U a) (U b) (i+2)‖ ≤ 1/2 := by linarith [ha a b hab (i+2)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq (by norm_num)

theorem packing (hp : ∀ a, Peak w ε (U a)) (ha : ∀ a b, a ≠ b → Apart ε (U a) (U b))
    (hw : Polystochastic w) (hn : 0 < n) (hs : ε ≤ 1/100) :
    Fintype.card I ≤ 2*n := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (mass U) univ_nonempty
  have hh := mass_lower hp hw hn hs i
  have hu := mass_upper (fun a => (hp a).1.1) ha hw hs i
  have hc : mass U i ≤ 2*Fintype.card I := by linarith [hi (i+1) (mem_univ _)]
  have he := (mass_rank (fun a => (hp a).1.1) i).trans
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  have hl : (Fintype.card I:ℝ) ≤ 2*n := by
    by_contra! h
    linarith only [he,mul_lt_mul_of_pos_right h
      (show (0:ℝ) < Fintype.card I by linarith [Nat.cast_nonneg (α := ℝ) n])]
  exact_mod_cast hl

end

end NearTransversals.Geometry
