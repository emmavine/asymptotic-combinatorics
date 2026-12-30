module

public import RainbowMatchings.Local.Internal

@[expose] public section

/-! The leading coefficient equation, with a uniform geometric error. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {j : ℕ}

lemma leading_step (w : Work s χ j) :
    |((j:ℝ)+1) * b s χ (j+1) - firstTerm (b s χ) j| ≤ 2100 * R n j 1 := by
  let m := back (b s χ) 1 j
  have he := weighted_triple (t s χ)
    (fun u v c => Y s χ j c {u,v} - t s χ u v c * m)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2000) (R_nonneg n j 2))
    (mass_xyz w.four w.fac) (fun u v c ht => Y_pair w (t_ne ht).1 c)
  have he' : (∑ u, ∑ v, ∑ c, t s χ u v c * (t s χ u v c * m)) =
      (1-2/(n:ℝ)) * m := by
    simp only [← mul_assoc, ← sq, ← sum_mul]
    rw [sq_total w.four w.fac]
  simp only [mul_sub, sum_sub_distrib] at he
  rw [he', show 2 * (n:ℝ) * (2000 * R n j 2) = 4000 * R n j 1 by
    rw [← R_cancel w.four j 1]; ring] at he
  have hm : |(1/(n:ℝ)) * m| ≤ 16 * R n j 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ))]
    refine (mul_le_mul_of_nonneg_left (w.back 1) (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq ?_
    rw [← R_mul n j 0]
    ring
  change |((j:ℝ)+1) * b s χ (j+1) - -1/2 * m| ≤ _
  rw [abs_le] at he hm ⊢
  simp only [div_eq_mul_inv] at he hm
  constructor <;> linarith [b_rec w.four w.fac j,R_nonneg n j 1]

lemma to_estimate (flag : Bool) (E : ℝ) (hE : 1 ≤ E)
    (step : ∀ {n : ℕ} {s : Fin n} {χ : Coloring n} {j : ℕ}, Work s χ j →
      |((j:ℝ)+1) * b s χ (j+1) - (firstTerm (b s χ) j +
        if flag then nextTerm (gamma χ) (b s χ) j / n else 0)| ≤
        E * R n j (if flag then 2 else 1)) :
    LocalEstimate flag := by
  refine ⟨40000000000, by norm_num, E * base,
    one_le_mul_of_one_le_of_one_le hE base_ge, 200000000000, ?_⟩
  intro n hn s χ h
  refine ⟨gamma_bound (by omega) h, b_zero s χ, ?_⟩
  intro j hj
  have w : Work s χ j := ⟨hn,h,hj⟩
  constructor
  · have hb := w.b
    rw [R, pow_zero, div_one] at hb
    rw [mul_assoc]
    exact hb.trans (le_mul_of_one_le_left
      (mul_nonneg (le_trans zero_le_one base_ge) (by positivity)) hE)
  · refine (step w).trans_eq ?_
    rw [R, ← mul_div_assoc, mul_assoc]

end

end RainbowMatchings.Local

namespace RainbowMatchings

open Local

theorem local_leading : LocalEstimate false := by
  apply to_estimate false 2100 (by norm_num)
  intro n s χ j w
  simpa using leading_step w

end RainbowMatchings
