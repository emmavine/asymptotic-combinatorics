module

public import BlockLaws.Statement

/-!
# Exact covariance with three prescribed margins

The exact finite covariance is different from the comparison matrix in
the local Gaussian approximation. It includes the three finite population
corrections and a rank-one subtraction from the mark Gram matrix.
-/

@[expose] public section

namespace BlockLaws.Exact
open Finset
noncomputable section

variable {n D i j k : ℕ}

/-- Expectation with respect to the three independent uniform colorings of
the prescribed profiles. -/
def expect (n : ℕ) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (f : Paint n i → Paint n j → Paint n k → ℝ) : ℝ :=
  avg (uniform n s) (fun X => avg (uniform n t) (fun Y => avg (uniform n u) (f X Y)))

/-- The covariance matrix of the centered and scaled free coordinates. -/
def exactCov (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (a b : Block D i j k) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - 1)) ^ 3 *
    (gram A a.1.1 b.1.1 - (l a.1.1 : ℝ) * (l b.1.1 : ℝ) / n) *
    cov (prob n s) a.1.2.1 b.1.2.1 * cov (prob n t) a.1.2.2 b.1.2.2 *
    cov (prob n u) a.2 b.2

/-- Means of the original coordinates and centered second moments after division by n. -/
structure Moments (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) : Prop where
  mean_free : ∀ a, expect n s t u (fun X Y Z => (free A X Y Z a : ℝ)) = mean n l s t u a
  covariance_delta : ∀ a b, expect n s t u (fun X Y Z =>
    deltaVec n l s t u (free A X Y Z) a * deltaVec n l s t u (free A X Y Z) b) =
      exactCov A l s t u a b

end
end BlockLaws.Exact
