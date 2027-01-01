module

public import BlockLaws.Exact.Marks

/-!
# Exact mean and covariance of the free block vector

The formulas hold for every feasible triple of profiles, including those
with empty classes. The covariance identity requires order greater than one.
-/

@[expose] public section

namespace BlockLaws.Exact
open Finset Exposure
noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {l : Mark D}
  {s : Sizes i} {t : Sizes j} {u : Sizes k}

theorem fluctuation_zero (hn : 0 < n) (hu : (∑ a, u a) = n) (h : Lines A l)
    (s : Sizes i) (t : Sizes j) (a : Block D i j k) :
    expect n s t u (fluctuation A l s t u a) = 0 := by
  calc
    _ = expect n s t u (contract s t u a (marks A a.1.1)) :=
      expect_congr fun _ _ _ hx hy hz => (contract_marks hn h hx hy hz a).symm
    _ = 0 := contract_mean hn hu s t a _

/-- The scaled coordinate vector is centered. -/
theorem delta_mean_zero (hn : 0 < n) (hu : (∑ a, u a) = n) (h : Lines A l)
    (s : Sizes i) (t : Sizes j) (a : Block D i j k) :
    expect n s t u (fun X Y Z => deltaVec n l s t u (free A X Y Z) a) = 0 := by
  change expect n s t u (fun X Y Z => fluctuation A l s t u a X Y Z / n) = _
  rw [expect_div, fluctuation_zero hn hu h, zero_div]

theorem fluctuation_product (hn : 1 < n) (hs : (∑ a, s a) = n)
    (ht : (∑ a, t a) = n) (hu : (∑ a, u a) = n) (h : Lines A l)
    (a b : Block D i j k) :
    expect n s t u (fun X Y Z =>
      fluctuation A l s t u a X Y Z * fluctuation A l s t u b X Y Z) =
        (n : ℝ) ^ 2 * exactCov A l s t u a b := by
  have hn' : 0 < n := by omega
  calc
    _ = expect n s t u (fun X Y Z =>
        contract s t u a (marks A a.1.1) X Y Z *
        contract s t u b (projected A l b.1.1) X Y Z) := by
      refine expect_congr fun X Y Z hx hy hz => ?_
      rw [contract_marks hn' h hx hy hz, contract_projected hn' h hx hy hz]
    _ = _ := by
      rw [triple_product hn hs ht hu _ _ _ _ (projected_zero hn' h _), projected_gram hn' h]
      unfold correction exactCov
      ring

/-- Full finite-order moment identities with no lower bound on class sizes. -/
theorem moments_of_totals (hn : 1 < n) (hs : (∑ a, s a) = n)
    (ht : (∑ a, t a) = n) (hu : (∑ a, u a) = n) (h : Lines A l) :
    Moments A l s t u :=
  moments_of_centered (by omega) (uniform_law hs) (uniform_law ht) (uniform_law hu)
    (fluctuation_zero (by omega) hu h s t) (fluctuation_product hn hs ht hu h)

/-- The mean only requires positive order. -/
theorem mean_free_of_totals (hn : 0 < n) (hs : (∑ a, s a) = n)
    (ht : (∑ a, t a) = n) (hu : (∑ a, u a) = n) (h : Lines A l)
    (a : Block D i j k) :
    expect n s t u (fun X Y Z => (free A X Y Z a : ℝ)) = mean n l s t u a := by
  have hz := fluctuation_zero hn hu h s t a
  unfold fluctuation expect at hz
  simp only [avg_sub, avg_const (uniform_law hu), avg_const (uniform_law ht),
    avg_const (uniform_law hs)] at hz
  exact sub_eq_zero.mp hz

theorem covariance_delta_of_totals (hn : 1 < n) (hs : (∑ a, s a) = n)
    (ht : (∑ a, t a) = n) (hu : (∑ a, u a) = n) (h : Lines A l)
    (a b : Block D i j k) :
    expect n s t u (fun X Y Z => deltaVec n l s t u (free A X Y Z) a *
      deltaVec n l s t u (free A X Y Z) b) = exactCov A l s t u a b :=
  (moments_of_totals hn hs ht hu h).covariance_delta a b

/-- Mean in the size conventions of the local law. -/
theorem mean_free (hn : 1 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (h : Lines A l) (a : Block D i j k) :
    expect n s t u (fun X Y Z => (free A X Y Z a : ℝ)) = mean n l s t u a :=
  mean_free_of_totals (by omega) hs.2.1 ht.2.1 hu.2.1 h a

/-- The exact covariance has the three finite population corrections and
the rank-one subtraction in the mark coordinates. -/
theorem covariance_delta (hn : 1 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (h : Lines A l) (a b : Block D i j k) :
    expect n s t u (fun X Y Z => deltaVec n l s t u (free A X Y Z) a *
      deltaVec n l s t u (free A X Y Z) b) =
    ((n : ℝ) / ((n : ℝ) - 1)) ^ 3 *
      (gram A a.1.1 b.1.1 - (l a.1.1 : ℝ) * (l b.1.1 : ℝ) / n) *
      cov (prob n s) a.1.2.1 b.1.2.1 * cov (prob n t) a.1.2.2 b.1.2.2 *
      cov (prob n u) a.2 b.2 :=
  covariance_delta_of_totals hn hs.2.1 ht.2.1 hu.2.1 h a b

end
end BlockLaws.Exact
