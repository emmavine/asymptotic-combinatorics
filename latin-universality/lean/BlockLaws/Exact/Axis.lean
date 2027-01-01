module

public import BlockLaws.Exact.Exchange

/-!
# The finite population correction on one axis
-/

@[expose] public section

namespace BlockLaws.Exact
open Finset Exposure
noncomputable section

variable {n i : ℕ} {s : Sizes i}

def pairMoment (s : Sizes i) (a b : Fin i) (x y : Fin n) : ℝ :=
  avg (uniform n s) (fun X => dev (prob n s) (X x) a * dev (prob n s) (X y) b)

/-- With the first site fixed, all distinct second sites have the same moment. -/
theorem off_diagonal_eq (s : Sizes i) (a b : Fin i) {x y z : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) :
    pairMoment s a b x z = pairMoment s a b x y := by
  simpa only [pairMoment, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hxy hxz] using reindex s (Equiv.swap y z)
      (fun X => dev (prob n s) (X x) a * dev (prob n s) (X y) b)

/-- The empirical color counts are deterministic on the fiber. -/
theorem row_sum_zero (hn : 0 < n) (s : Sizes i) (a b : Fin i) (x : Fin n) :
    (∑ y, pairMoment s a b x y) = 0 := by
  let f (X : Paint n i) (y : Fin n) := dev (prob n s) (X x) a * dev (prob n s) (X y) b
  calc
    _ = avg (uniform n s) (fun X => ∑ y, f X y) := (avg_sum (uniform n s) univ f).symm
    _ = avg (uniform n s) (fun _ => 0) := by
      apply avg_uniform_congr
      intro X hx
      unfold f
      rw [← Finset.mul_sum, Model.dev_sum hn hx, mul_zero]
    _ = 0 := by simp [avg]

/-- At two distinct sites the covariance is minus the on-site covariance
divided by the number of other positions. -/
theorem off_diagonal (hn : 1 < n) (hs : (∑ a, s a) = n) (a b : Fin i)
    {x y : Fin n} (hxy : x ≠ y) :
    pairMoment s a b x y = -cov (prob n s) a b / ((n : ℝ) - 1) := by
  have hn' : 0 < n := by omega
  have hr : 1 < (n : ℝ) := by exact_mod_cast hn
  let c := pairMoment s a b x y
  have he (z : Fin n) : pairMoment s a b x z =
      c + if x = z then cov (prob n s) a b - c else 0 := by
    by_cases hz : x = z
    · subst z
      rw [if_pos rfl, pairMoment, same_site hn' hs]
      ring
    · rw [if_neg hz, add_zero]
      exact off_diagonal_eq s a b hxy hz
  have hz := row_sum_zero hn' s a b x
  simp_rw [he] at hz
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    sum_ite_eq, if_pos (mem_univ _)] at hz
  change c = _
  rw [eq_div_iff (by linarith : (n : ℝ) - 1 ≠ 0)]
  linarith

/-- Scalar factor multiplying the projection orthogonal to the constant vector. -/
def correction (n : ℕ) (s : Sizes i) (a b : Fin i) : ℝ :=
  (n : ℝ) / ((n : ℝ) - 1) * cov (prob n s) a b

theorem pair_formula (hn : 1 < n) (hs : (∑ a, s a) = n) (a b : Fin i)
    (x y : Fin n) :
    pairMoment s a b x y =
      (if x = y then correction n s a b else 0) - cov (prob n s) a b / ((n : ℝ) - 1) := by
  by_cases hxy : x = y
  · subst y
    have hr : 1 < (n : ℝ) := by exact_mod_cast hn
    rw [pairMoment, same_site (by omega) hs, if_pos rfl, correction]
    have hn' : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  · rw [off_diagonal hn hs a b hxy, if_neg hxy, zero_sub, neg_div]

end
end BlockLaws.Exact
