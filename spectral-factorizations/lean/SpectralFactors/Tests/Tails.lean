module

public import SpectralFactors.Tests.Ranks
public import ArcMarginals.Common.Concentration

@[expose] public section

/-! Certificates from bounded differences on finite products. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

variable {P : FinProd} {r : ℝ}

namespace Cert

lemma two_sided {s : Finset P.ι} {f : P.Outcome → ℝ} {c : P.ι → ℝ}
    (hdep : P.DependsOn f s) (hbd : P.BoundedDiff f c) {u t : ℝ} (hu : 0 < u)
    (ht : 1 ≤ t) (hvar : 2 * t * (∑ i ∈ s, c i ^ 2) ≤ u ^ 2) :
    P.prob (fun ω => u ≤ |f ω - P.expect f|) ≤ exp (-(2*t)) := by
  let a := 4*t/u
  have ht0 : 0 ≤ t := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 := P.mgf_bound hbd hdep a
  have h2 := P.mgf_bound hbd hdep (-a)
  rw [neg_sq] at h2
  have h3 : (∑ i ∈ s, c i ^ 2) * a ^ 2 / 8 ≤ t := by
    unfold a
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hvar ht0]
  have h4 := exp_le_exp.mpr h3
  apply le_of_mul_le_mul_right _ (exp_pos (a*u))
  refine (P.two_tails f u a ha).trans ((add_le_add (h1.trans h4) (h2.trans h4)).trans ?_)
  rw [← exp_add,show a*u = 4*t by unfold a; field_simp,show -(2*t)+4*t = t+t by ring,
    exp_add,← two_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp t]) (exp_pos _).le

theorem bounded {s : Finset P.ι} {f : P.Outcome → ℝ} {c : P.ι → ℝ}
    (hdep : P.DependsOn f s) (hbd : P.BoundedDiff f c) {u t : ℝ} (hu : 0 < u)
    (ht : 1 ≤ t) (hpay : 2 * r * s.card ≤ t)
    (hvar : 2 * t * (∑ i, c i ^ 2) ≤ u ^ 2) :
    Cert P r (fun i => if i ∈ s then exp (-t) else 0)
      (fun ω => |f ω - P.expect f| ≤ u) := by
  refine event s _ ?_ ht hpay ?_
  · intro ω η h
    dsimp only
    rw [hdep ω η h]
  · have hs : (∑ i ∈ s, c i ^ 2) ≤ ∑ i, c i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sq_nonneg _)
    have hvar' := (mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 2*t)).trans hvar
    exact (P.prob_mono (fun ω h => (lt_of_not_ge h).le)).trans
      (two_sided hdep hbd hu ht hvar')

end Cert

namespace Average

lemma sum {I : Type} (P : FinProd) (s : Finset I) (f : I → P.Outcome → ℝ) :
    P.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.expect (f i) := by
  unfold FinProd.expect
  simp_rw [mul_sum]
  rw [sum_comm]

lemma sub (P : FinProd) (f g : P.Outcome → ℝ) :
    P.expect (fun ω => f ω - g ω) = P.expect f - P.expect g := by
  simp only [FinProd.expect, mul_sub, sum_sub_distrib]

lemma add (P : FinProd) (f g : P.Outcome → ℝ) :
    P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  simp only [FinProd.expect, mul_add, sum_add_distrib]

lemma smul (P : FinProd) (a : ℝ) (f : P.Outcome → ℝ) :
    P.expect (fun ω => a * f ω) = a * P.expect f := by
  unfold FinProd.expect
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma hit (P : FinProd) (A : P.Outcome → Prop) (a : ℝ) :
    P.expect (fun ω => if A ω then a else 0) = a * P.prob A := by
  rw [P.prob_eq_expect,← smul]
  simp

lemma exists_le (P : FinProd) (f : P.Outcome → ℝ) : ∃ ω, f ω ≤ P.expect f := by
  have hn : (univ : Finset P.Outcome).Nonempty := by
    by_contra he
    have := P.sum_weight
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at this
    norm_num at this
  obtain ⟨ω,_,h⟩ := exists_min_image _ f hn
  refine ⟨ω,?_⟩
  calc
    _ = P.expect (fun _ => f ω) := (P.expect_const _).symm
    _ ≤ _ := sum_le_sum fun η he => mul_le_mul_of_nonneg_left (h η he) (P.weight_nonneg _)

lemma squares {I : Type} [Fintype I] {c : I → ℝ} {M S : ℝ} (hn : ∀ i, 0 ≤ c i)
    (hb : ∀ i, c i ≤ M) (hM : 0 ≤ M) (hs : ∑ i, c i ≤ S) :
    (∑ i, c i ^ 2) ≤ M * S := by
  calc
    _ ≤ ∑ i, M * c i := sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hb i) (hn i)
    _ ≤ _ := by rw [← mul_sum]; gcongr

end Average

end

end SpectralFactors
