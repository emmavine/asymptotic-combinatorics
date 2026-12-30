module

public import RainbowMatchings.Local.Cycle
public import RainbowMatchings.Local.Scalars

@[expose] public section

/-! The two local coefficient estimates, uniform in the factorization. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {j : ℕ}

lemma corrected_step (w : Work s χ j) :
    |((j:ℝ)+1) * b s χ (j+1) -
      (firstTerm (b s χ) j + nextTerm (gamma χ) (b s χ) j / n)| ≤
        2000000000000 * R n j 2 := by
  have he := weighted_triple (t s χ)
    (fun u v c => Y s χ j c {u,v} - approx s χ j c u v)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000000000000) (R_nonneg n j 3))
    (mass_xyz w.four w.fac) (fun u v c ht => pair_second w (t_ne ht).1 (t_ne ht).2)
  simp only [mul_sub,sum_sub_distrib] at he
  rw [show 2 * (n:ℝ) * (1000000000000 * R n j 3) = 2000000000000 * R n j 2 by
    rw [← R_cancel w.four j 2]; ring] at he
  have h₁ := mul_R (cube_bound w.four) (w.back 2)
  have h₂ := mul_R (parallel_bound w.four) (w.back 3)
  have h₃ := mul_R (cycle_bound w.four w.fac) (w.back 3)
  have hs := compare_sum w.four w.fac j
  unfold cross at hs
  rw [abs_le] at he h₁ h₂ h₃ ⊢
  constructor <;> linarith only [he,h₁,h₂,h₃,hs,b_rec w.four w.fac j,R_nonneg n j 2]

end

end RainbowMatchings.Local

namespace RainbowMatchings

open Local

theorem local_corrected : LocalEstimate true := by
  apply to_estimate true 2000000000000 (by norm_num)
  intro n s χ j w
  simpa using corrected_step w

end RainbowMatchings
