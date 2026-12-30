module

public import NearTransversals.MixedCoordinates
public import NearTransversals.RowProduct

@[expose] public section

/-! Evaluation of the three row types on a perpendicular vector. -/

namespace NearTransversals

open Finset Prox
open scoped BigOperators ComplexConjugate Classical

noncomputable section

variable {n : ℕ} {a r u : Point n} {lam : ℝ} {w : Array3 n}

theorem prod_erase_three (f : Fin 3 → ℂ) (i : Fin 3) :
    ∏ j ∈ univ.erase i, f j = f (i+1) * f (i+2) := by
  have he : (univ.erase i) = {i+1,i+2} := by fin_cases i <;> decide
  rw [he,prod_insert (by simp),prod_singleton]

theorem Kind.eval_free (hn : 0 < n) (w : Array3 n) (a : Point n) (lam : ℝ) (r : Point n)
    (i : Fin 3) : (free i).eval w a lam r = (∑ x, r (i,x))/n := by
  have hh : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eval,box_sum i]
  simp only [weight,places,prod_singleton,put_first,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  field_simp

theorem Kind.eval_pair (hn : 0 < n) (w : Array3 n) (lam : ℝ) (hr : Perpendicular a r)
    (i : Fin 3) : (pair i).eval w a lam r = ∑ v, (probability w v:ℂ) * twoPlaces a r i v := by
  have hh : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [twoPlaces_eq w lam hr,eval,box_sum_last i]
  simp only [weight,places,prod_erase_three,pairCoeff,put_second,put_third,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_div]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  field_simp

theorem Kind.eval_triple (w : Array3 n) (a : Point n) (lam : ℝ) (r : Point n) :
    triple.eval w a lam r = cubic w r := rfl

theorem ZeroMeans.mean_remainder (h : ZeroMeans u) (hn : 0 < n) (z : Point n) (i : Fin 3) :
    (∑ x, remainder u z (i,x))/n = overlap (center n) z i := by
  have hh := sqrt_complex_ne hn
  simp only [remainder,perp,Pi.sub_apply,parallelPart,block,← mul_sum,sum_sub_distrib,
    ← sum_mul,h i,zero_mul,sub_zero,overlap,center,map_div₀,map_one,Complex.conj_ofReal]
  rw [← sqrt_sq_complex]
  field_simp

theorem ZeroMeans.free_eval (h : ZeroMeans u) (hn : 0 < n) (w : Array3 n) (lam : ℝ)
    (z : Point n) :
    (∏ i : Fin 3, (Kind.free i).eval w (scaled u) lam (remainder u z)) = freeForm z := by
  exact prod_congr rfl fun i _ =>
    (Kind.eval_free hn _ _ _ _ i).trans (h.mean_remainder hn z i)

@[simp] theorem missed_none (c : Fin 3 → ℂ) : missed none c = 1 := by simp [missed,chosen,Kind.places]

@[simp] theorem missed_some (c : Fin 3 → ℂ) (i : Fin 3) : missed (some i) c = c i := by
  rw [missed,prod_eq_single i]
  · simp [chosen,Kind.places]
  · exact fun j _ hj => by simp [chosen,Kind.places,hj]
  · simp

theorem oriented_sum (hn : 0 < n) (w : Array3 n) (lam : ℝ) (hr : Perpendicular a r)
    (c : Fin 3 → ℂ) :
    ∑ t, oriented w a lam r c t = cubic w r +
      ∑ i, (∑ v, (probability w v:ℂ) * twoPlaces a r i v) * c i := by
  rw [Fintype.sum_option]
  simp only [oriented,chosen,missed_none,missed_some,mul_one,Kind.eval_pair hn w lam hr,
    Kind.eval_triple]

end

end NearTransversals
