module

public import NearTransversals.CoeffBounds
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! The differential equation and its error are finite polynomial identities. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {k : ℕ} {x y : ℝ} {q : ℕ → ℂ}

def series (q : ℕ → ℂ) (k : ℕ) (t : ℝ) :=
  ∑ j ∈ range (k+1), q j * (t:ℂ)^j

def slope (q : ℕ → ℂ) (k : ℕ) (t : ℝ) :=
  ∑ j ∈ range (k+1), ((j:ℂ)+1)*q (j+1) * (t:ℂ)^j

def remainder (x y : ℝ) (q : ℕ → ℂ) (k : ℕ) (t : ℝ) :=
  ∑ j ∈ range (k+1), defect x y q j * (t:ℂ)^(j+1)

theorem shift_range (f : ℕ → ℂ) (h : f (k+1) = 0) :
    ∑ j ∈ range (k+1), f j = ∑ j ∈ range (k+1), f (j+1) + f 0 := by
  have he := sum_range_succ' f (k+1)
  rwa [sum_range_succ,h,add_zero] at he

theorem series_zero (q : ℕ → ℂ) (k : ℕ) : series q k 0 = q 0 := by
  rw [series,sum_range_succ']
  simp

theorem series_one (q : ℕ → ℂ) (k : ℕ) :
    series q k 1 = ∑ j ∈ range (k+1), q j := by simp [series]

theorem series_deriv (hk : q (k+1) = 0) (t : ℝ) :
    HasDerivAt (series q k) (slope q k t) t := by
  let f (j : ℕ) := q j * ((j:ℂ)*(t:ℂ)^(j-1))
  have hd : HasDerivAt (series q k) (∑ j ∈ range (k+1), f j) t := by
    unfold series
    refine HasDerivAt.fun_sum fun j _ => ?_
    have ht := ((hasDerivAt_id' (t:ℂ)).fun_pow j).const_mul (q j)
    simpa [f] using ht.comp_ofReal (z := t)
  have he : ∑ j ∈ range (k+1), f j = slope q k t := by
    rw [shift_range f (by simp [f,hk]),show f 0 = 0 by simp [f],add_zero]
    refine sum_congr rfl fun j _ => ?_
    simp only [f,Nat.add_sub_cancel,Nat.cast_succ]
    ring
  rwa [he] at hd

theorem finite_equation (h0 : q 0 = 1) (h1 : q 1 = (x:ℂ)) (hk : q (k+1) = 0)
    (hu : q (k+2) = 0) (t : ℝ) (y : ℝ) :
    slope q k t - (x:ℂ)*series q k t + (y:ℂ)*(t:ℂ)*series q k t = remainder x y q k t := by
  let d (j : ℕ) := ((j:ℂ)+1)*q (j+1) * (t:ℂ)^j
  let f (j : ℕ) := q j * (t:ℂ)^j
  have hd : slope q k t = ∑ j ∈ range (k+1), d (j+1) + (x:ℂ) := by
    exact (shift_range d (by simp [d,hu])).trans (by simp [d,h1])
  have hf : series q k t = ∑ j ∈ range (k+1), f (j+1) + 1 := by
    exact (shift_range f (by simp [f,hk])).trans (by simp [f,h0])
  rw [hd]
  nth_rw 1 [hf]
  rw [mul_add,mul_one,add_sub_add_right_eq_sub,series,mul_sum,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [d,f,defect,Nat.cast_succ]
  ring

end

end NearTransversals.Reveal
