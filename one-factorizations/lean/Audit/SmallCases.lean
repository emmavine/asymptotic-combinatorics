module

public import Audit.Equivalence

/-!
# Small cases, as tests of the definitions

`K_4` has one one-factorization and `K_6` has six.
-/

@[expose] public section

namespace Statement

open OneFactorizations

/-- `K_4` has exactly one one-factorization. -/
theorem numUnordered_two : numUnordered 2 = 1 := by
  have h := numOrdered_eq_mul (n := 2) (by norm_num)
  have e : numOrdered 2 = 6 := by
    rw [numOrdered_eq]; exact numOneFactorizations_four
  have f : Nat.factorial (2 * 2 - 1) = 6 := by decide
  rw [e, f] at h
  omega

/-- `K_6` has exactly six one-factorizations. -/
theorem numUnordered_three : numUnordered 3 = 6 := by
  have h := numOrdered_eq_mul (n := 3) (by norm_num)
  have e : numOrdered 3 = 720 := by
    rw [numOrdered_eq]; exact numOneFactorizations_six
  have f : Nat.factorial (2 * 3 - 1) = 120 := by decide
  rw [e, f] at h
  omega

end Statement
