module

public import SpectralFactors.Tests.Tails

@[expose] public section

/-! Concentration for sums of independent variables taking values in the interval [0,2]. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Rare

variable {P : FinProd} {r : ℝ}

lemma entry {s x : ℝ} (hs : |s| ≤ 1 / 2) (hx : 0 ≤ x) (hb : x ≤ 2) :
    exp (s*x) ≤ 1 + (s + 2*s^2) * x := by
  have hw : |s*x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hx]
    exact (mul_le_mul hs hb hx (by norm_num)).trans (by norm_num)
  have he := (abs_le.mp (abs_exp_sub_one_sub_id_le hw)).2
  have ht := mul_le_mul_of_nonneg_left (show x^2 ≤ 2*x by nlinarith) (sq_nonneg s)
  linarith only [he,ht]

lemma factor {s : ℝ} (hs : |s| ≤ 1 / 2) (f : P.Outcome → ℝ)
    (hx : ∀ ω, 0 ≤ f ω) (hb : ∀ ω, f ω ≤ 2) :
    P.expect (fun ω => exp (s * f ω)) ≤ exp ((s + 2*s^2) * P.expect f) := by
  calc
    _ ≤ P.expect (fun ω => 1 + (s + 2*s^2) * f ω) :=
      ExpectTools.expect_mono'' P fun ω => entry hs (hx ω) (hb ω)
    _ = 1 + (s + 2*s^2) * P.expect f := by rw [Average.add,P.expect_const,Average.smul]
    _ ≤ _ := by rw [add_comm]; exact add_one_le_exp _

lemma exp_sum_bound (X : P.ι → P.Outcome → ℝ)
    (hd : ∀ i, P.DependsOn (X i) ↑({i} : Finset P.ι))
    (hl : ∀ i ω, 0 ≤ X i ω) (hu : ∀ i ω, X i ω ≤ 2)
    {s : ℝ} (hs : |s| ≤ 1 / 2) (A : Finset P.ι) :
    P.expect (fun ω => exp (s * ∑ i ∈ A, X i ω)) ≤
      exp ((s + 2*s^2) * ∑ i ∈ A, P.expect (X i)) := by
  induction A using Finset.induction_on with
  | empty => simp [P.expect_const]
  | @insert i A hi ih =>
    let f (ω : P.Outcome) := exp (s * X i ω)
    let g (ω : P.Outcome) := exp (s * ∑ j ∈ A, X j ω)
    have hf : P.DependsOn f ↑({i} : Finset P.ι) := by
      intro ω η he
      unfold f; rw [hd i ω η he]
    have hg : P.DependsOn g A := by
      intro ω η he
      have hh : (∑ j ∈ A, X j ω) = ∑ j ∈ A, X j η := sum_congr rfl fun j hj =>
        hd j ω η fun k hk => he k (by rwa [mem_singleton.mp hk])
      unfold g; rw [hh]
    have eq (ω : P.Outcome) : exp (s * ∑ j ∈ insert i A, X j ω) = f ω * g ω := by
      rw [sum_insert hi,mul_add,exp_add]
    simp_rw [eq]
    rw [P.expect_independent hf hg (by simpa using hi),sum_insert hi,mul_add,exp_add]
    have hn : 0 ≤ P.expect g :=
      sum_nonneg fun ω _ => mul_nonneg (P.weight_nonneg ω) (exp_pos _).le
    exact mul_le_mul (factor hs (X i) (hl i) (hu i)) ih hn (exp_pos _).le

lemma centered (X : P.ι → P.Outcome → ℝ)
    (hd : ∀ i, P.DependsOn (X i) ↑({i} : Finset P.ι))
    (hl : ∀ i ω, 0 ≤ X i ω) (hu : ∀ i ω, X i ω ≤ 2)
    {s : ℝ} (hs : |s| ≤ 1 / 2) (f : P.Outcome → ℝ) (he : ∀ ω, f ω = ∑ i, X i ω) :
    P.expect (fun ω => exp (s * (f ω - P.expect f))) ≤
      exp (2*s^2*P.expect f) := by
  have heq : P.expect f = ∑ i, P.expect (X i) := by
    rw [funext he,Average.sum]
  have h := exp_sum_bound X hd hl hu hs univ
  simp_rw [← heq,← he] at h
  have eq (ω) : exp (s * (f ω - P.expect f)) =
      exp (-(s*P.expect f)) * exp (s * f ω) := by
    rw [← exp_add]; congr 1; ring
  simp_rw [eq]
  rw [Average.smul]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; congr 1; ring

end Rare

end

end SpectralFactors
