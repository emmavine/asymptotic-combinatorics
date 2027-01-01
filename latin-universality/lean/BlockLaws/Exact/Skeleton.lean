module

public import BlockLaws.Exact.Statement
public import BlockLaws.Exposure.Average

/-!
# Reduction to unscaled centered coordinates
-/

@[expose] public section

namespace BlockLaws.Exact
open Finset Exposure
noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {l : Mark D}
  {s : Sizes i} {t : Sizes j} {u : Sizes k}

/-- The fluctuation before division by the order. -/
def fluctuation (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (a : Block D i j k) (X : Paint n i) (Y : Paint n j) (Z : Paint n k) : ℝ :=
  (free A X Y Z a : ℝ) - mean n l s t u a

theorem expect_div (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (f : Paint n i → Paint n j → Paint n k → ℝ) (d : ℝ) :
    expect n s t u (fun X Y Z => f X Y Z / d) = expect n s t u f / d := by
  simp only [expect, div_eq_mul_inv, avg_mul]

/-- It suffices to center the raw coordinates and compute the products of
their fluctuations. The normalization is always by n squared. -/
theorem moments_of_centered (hn : 0 < n) (hs : IsLaw (uniform n s))
    (ht : IsLaw (uniform n t)) (hu : IsLaw (uniform n u))
    (hm : ∀ a, expect n s t u (fluctuation A l s t u a) = 0)
    (hc : ∀ a b, expect n s t u (fun X Y Z =>
      fluctuation A l s t u a X Y Z * fluctuation A l s t u b X Y Z) =
        (n : ℝ) ^ 2 * exactCov A l s t u a b) : Moments A l s t u := by
  constructor
  · intro a
    have hz := hm a
    unfold fluctuation expect at hz
    simp only [avg_sub, avg_const hu, avg_const ht, avg_const hs] at hz
    exact sub_eq_zero.mp hz
  · intro a b
    change expect n s t u (fun X Y Z =>
      (fluctuation A l s t u a X Y Z / n) * (fluctuation A l s t u b X Y Z / n)) = _
    simp only [div_mul_div_comm]
    rw [expect_div, hc, ← sq]
    field_simp

end
end BlockLaws.Exact
