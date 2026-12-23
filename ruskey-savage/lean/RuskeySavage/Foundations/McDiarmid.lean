module

public import Mathlib
public import Mathlib.Probability.Moments.SubGaussian
public import RuskeySavage.Foundations.Averaging
public import RuskeySavage.Foundations.FiniteProbability
public import RuskeySavage.Foundations.KnownTheorems
public import RuskeySavage.Foundations.ProbabilityAndBalls
public import RuskeySavage.Foundations.Resampling

@[expose] public section

/-!
# McDiarmid's inequality
-/

open Finset Function Real

noncomputable section

namespace RuskeySavage

namespace FinProd

open MeasureTheory ProbabilityTheory in
/-- Hoeffding's lemma on a finite probability space. -/
lemma finite_hoeffding {α : Type} [Fintype α] (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (f : α → ℝ) {c : ℝ}
    (hf : ∀ a b, |f a - f b| ≤ c) (t : ℝ) :
    ∑ a, p a * exp (t * (f a - ∑ b, p b * f b)) ≤ exp (c^2 * t^2 / 8) := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let μ : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), hs, ENNReal.ofReal_one])
  have hi (g : α → ℝ) : ∫ a, g a ∂μ.toMeasure = ∑ a, p a * g a := by
    rw [PMF.integral_eq_sum]
    exact sum_congr rfl fun a _ => by
      simp only [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp a), smul_eq_mul]
  have hne : (univ : Finset α).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨a, _, ha⟩ := exists_min_image univ f hne
  obtain ⟨b, _, hb⟩ := exists_max_image univ f hne
  have hx : ∀ᵐ u ∂μ.toMeasure, f u ∈ Set.Icc (f a) (f b) :=
    Filter.Eventually.of_forall fun u => ⟨ha _ (mem_univ _), hb _ (mem_univ _)⟩
  have h := (hasSubgaussianMGF_of_mem_Icc (measurable_of_finite f).aemeasurable hx).mgf_le t
  rw [mgf, hi f, hi] at h
  refine h.trans (exp_le_exp.mpr ?_)
  push_cast
  rw [Real.norm_eq_abs, show (|f b - f a| / 2)^2 * t^2 / 2 =
    |f b - f a|^2 * t^2 / 8 by ring]
  gcongr
  exact hf _ _

variable (P : FinProd)

def BoundedDiff (f : P.Outcome → ℝ) (c : P.ι → ℝ) : Prop :=
  ∀ i (ω η : P.Outcome), (∀ j, j ≠ i → ω j = η j) → |f ω - f η| ≤ c i

lemma average_bd {f : P.Outcome → ℝ} {c : P.ι → ℝ}
    (h : P.BoundedDiff f c) (i : P.ι) : P.BoundedDiff (P.average i f) c := by
  intro j ω η he
  unfold average
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a, P.p i a * c j := by
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (P.p_nonneg _ _)]
      refine mul_le_mul_of_nonneg_left (h _ _ _ ?_) (P.p_nonneg _ _)
      intro k hk
      by_cases hki : k = i
      · subst k
        rw [update_self, update_self]
      rw [update_of_ne hki, update_of_ne hki, he k hk]
    _ = _ := by rw [← sum_mul, P.p_sum, one_mul]

lemma average_mgf {f : P.Outcome → ℝ} {c : P.ι → ℝ} (h : P.BoundedDiff f c)
    (i : P.ι) (t : ℝ) (ω : P.Outcome) :
    P.average i (fun η => exp (t * (f η - P.expect f))) ω ≤
    exp (c i ^ 2 * t^2 / 8) * exp (t * (P.average i f ω - P.expect f)) := by
  have hb (a b : P.Ω i) : |f (update ω i a) - f (update ω i b)| ≤ c i :=
    h i (update ω i a) (update ω i b) fun j hj => by rw [update_of_ne hj, update_of_ne hj]
  have hmgf := finite_hoeffding (P.p i) (P.p_nonneg i) (P.p_sum i)
    (fun a => f (update ω i a)) hb t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmgf (exp_pos _).le)
  unfold average
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun a _ => ?_)
  dsimp only
  rw [mul_assoc, ← exp_add]
  exact congrArg (fun x => P.p i a * exp x) (by ring)

theorem mgf_bound {f : P.Outcome → ℝ} {c : P.ι → ℝ} (h : P.BoundedDiff f c)
    {S : Finset P.ι} (hd : P.DependsOn f ↑S) (t : ℝ) :
    P.expect (fun ω => exp (t * (f ω - P.expect f))) ≤
      exp ((∑ i ∈ S, c i ^ 2) * t^2 / 8) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [coe_empty] at hd
    simp only [P.eq_expect hd, sub_self, mul_zero, exp_zero, P.expect_const, sum_empty,
      zero_mul, zero_div, le_refl]
  | @insert i S hi ih =>
    rw [← P.expect_average i (fun ω => exp (t * (f ω - P.expect f)))]
    refine (Resampling.expect_mono'' P (P.average_mgf h i t)).trans ?_
    rw [Resampling.expect_const_mul'', sum_insert hi, add_mul, add_div, exp_add]
    have hh := ih (P.average_bd h i) (P.average_dep hd)
    rw [expect_average] at hh
    exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

lemma two_tails (f : P.Outcome → ℝ) (t r : ℝ) (hr : 0 ≤ r) :
    P.prob (fun ω => t ≤ |f ω - P.expect f|) * exp (r * t) ≤
    P.expect (fun ω => exp (r * (f ω - P.expect f))) +
    P.expect (fun ω => exp (-r * (f ω - P.expect f))) := by
  unfold expect
  rw [P.prob_eq, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have hw := P.weight_nonneg ω
  rw [← mul_add]
  split
  next h =>
    refine mul_le_mul_of_nonneg_left ?_ hw
    rcases le_abs.mp h with h | h
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hr)).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    · dsimp only
      rw [neg_mul, ← mul_neg]
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hr)).trans
        (le_add_of_nonneg_left (exp_pos _).le)
  · rw [zero_mul]
    positivity

/-- Concentration around the mean, two sides. -/
theorem concentration {f : P.Outcome → ℝ} {c : P.ι → ℝ}
    (h : P.BoundedDiff f c) {t : ℝ} (ht : 0 < t) :
    P.prob (fun ω => t ≤ |f ω - P.expect f|) ≤ 2 * exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  let v := ∑ i, c i ^ 2
  let r := 4*t / v
  have hv : 0 ≤ v := sum_nonneg fun i _ => sq_nonneg _
  have hr : 0 ≤ r := div_nonneg (by positivity) hv
  have hd : P.DependsOn f ↑(univ : Finset P.ι) :=
    fun ω η he => congrArg f (funext fun i => he i (mem_univ i))
  have hb := (P.two_tails f t r hr).trans
    (add_le_add (P.mgf_bound h hd r) (P.mgf_bound h hd (-r)))
  rw [neg_sq, ← two_mul] at hb
  have he : v * r^2 / 8 = (-2 * t ^ 2 / v) + r * t := by
    unfold r
    by_cases hz : v = 0
    · simp [hz]
    field_simp
    ring
  apply (mul_le_mul_iff_left₀ (exp_pos (r*t))).mp
  rw [mul_assoc, ← exp_add, ← he]
  exact hb

end FinProd

/-- **McDiarmid's inequality.** -/
theorem mcDiarmid : McDiarmid := fun P _ _ h _ ht => P.concentration h ht

end RuskeySavage
