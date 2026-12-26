module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# McDiarmid's inequality in a finite product space

`FinProd`: finitely many independent variables with finitely many values. `FinProd.concentration`: a function which changes by at
most `c i` when the variable `i` changes is close to its mean (bounded differences). Hoeffding's lemma is the one of Mathlib; one
variable is eliminated at a time.

This module uses Mathlib only. The definitions and the proofs are taken from an earlier formalization by the same author, restricted to
what is needed here.
-/

@[expose] public section

namespace Groups

open Finset Function Real

/-- A finite product space: the variable `i` takes its values in `Ω i` with the law `p i`. -/
structure FinProd where
  ι : Type
  [instFι : Fintype ι]
  [instDι : DecidableEq ι]
  Ω : ι → Type
  [instFΩ : ∀ i, Fintype (Ω i)]
  p : ∀ i, Ω i → ℝ
  p_nonneg : ∀ i a, 0 ≤ p i a
  p_sum : ∀ i, ∑ a, p i a = 1

attribute [instance] FinProd.instFι FinProd.instDι FinProd.instFΩ

namespace FinProd

variable (P : FinProd)

/-- An outcome: a value for each variable. -/
abbrev Outcome := ∀ i, P.Ω i

/-- The probability of an outcome. -/
noncomputable def weight (ω : P.Outcome) : ℝ := ∏ i, P.p i (ω i)

open Classical in
/-- The probability of an event. -/
noncomputable def prob (A : P.Outcome → Prop) : ℝ := ∑ ω, if A ω then P.weight ω else 0

/-- The mean. -/
noncomputable def expect (f : P.Outcome → ℝ) : ℝ := ∑ ω, P.weight ω * f ω

/-- `f` depends only on the variables of `S`. -/
def DependsOn (f : P.Outcome → ℝ) (S : Set P.ι) : Prop := ∀ ω η : P.Outcome, (∀ i ∈ S, ω i = η i) → f ω = f η

theorem weight_nonneg (ω : P.Outcome) : 0 ≤ P.weight ω := prod_nonneg fun i _ => P.p_nonneg i (ω i)

theorem sum_weight : ∑ ω, P.weight ω = 1 := by
  unfold weight
  rw [← Fintype.prod_sum fun i a => P.p i a]
  simp [P.p_sum]

theorem expect_const_mul (c : ℝ) (f : P.Outcome → ℝ) : P.expect (fun ω => c * f ω) = c * P.expect f := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => by ring

theorem expect_mono {f g : P.Outcome → ℝ} (h : ∀ ω, f ω ≤ g ω) : P.expect f ≤ P.expect g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.weight_nonneg ω)

theorem expect_const (c : ℝ) : P.expect (fun _ => c) = c := by rw [expect, ← sum_mul, P.sum_weight, one_mul]

/-! ## Elimination of one variable -/

/-- The mean over the variable `i`. -/
noncomputable def average (i : P.ι) (f : P.Outcome → ℝ) (ω : P.Outcome) : ℝ := ∑ a, P.p i a * f (update ω i a)

theorem weight_update_mul (ω : P.Outcome) (i : P.ι) (a : P.Ω i) :
    P.weight ω * P.p i a = P.weight (update ω i a) * P.p i (ω i) := by
  unfold weight
  rw [← mul_prod_erase univ (fun j => P.p j (ω j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => P.p j (update ω i a j)) (mem_univ i)]
  have : ∏ j ∈ univ.erase i, P.p j (update ω i a j) = ∏ j ∈ univ.erase i, P.p j (ω j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [this, update_self]; ring

theorem expect_average (i : P.ι) (f : P.Outcome → ℝ) : P.expect (P.average i f) = P.expect f := by
  unfold expect average
  set σ : P.Outcome × P.Ω i → P.Outcome × P.Ω i := fun x => (update x.1 i x.2, x.1 i) with hσdef
  have hσ : Involutive σ := by
    intro x
    obtain ⟨ω, a⟩ := x
    simp only [hσdef, update_self, update_idem, update_eq_self]
  have h := Equiv.sum_comp (hσ.toPerm σ) fun x => P.p i x.2 * (P.weight x.1 * f x.1)
  simp only [Involutive.coe_toPerm, Fintype.sum_prod_type, hσdef] at h
  have lhs : ∑ ω, P.weight ω * ∑ a, P.p i a * f (update ω i a) =
      ∑ ω, ∑ a, P.p i (ω i) * (P.weight (update ω i a) * f (update ω i a)) := by
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have := P.weight_update_mul ω i a
    calc P.weight ω * (P.p i a * f (update ω i a)) = (P.weight ω * P.p i a) * f (update ω i a) := by ring
      _ = _ := by rw [this]; ring
  rw [lhs, h]
  refine sum_congr rfl fun ω _ => ?_
  rw [← sum_mul, P.p_sum, one_mul]

theorem average_dep {S : Finset P.ι} {i : P.ι} {f : P.Outcome → ℝ} (hf : P.DependsOn f ↑(insert i S)) :
    P.DependsOn (P.average i f) S := by
  intro ω η he
  refine sum_congr rfl fun a _ => congrArg (P.p i a * ·) (hf _ _ ?_)
  intro j hj
  rcases mem_insert.mp hj with rfl | h
  · rw [update_self, update_self]
  by_cases hji : j = i
  · subst j
    rw [update_self, update_self]
  · rw [update_of_ne hji, update_of_ne hji]
    exact he _ h

theorem eq_expect {f : P.Outcome → ℝ} (hf : P.DependsOn f ∅) (ω : P.Outcome) : f ω = P.expect f := by
  have he : f = fun _ => f ω := funext fun η => hf η ω (by simp)
  conv_rhs => rw [he]
  rw [P.expect_const]

/-! ## Bounded differences -/

open MeasureTheory ProbabilityTheory in
/-- Hoeffding's lemma for a finite law. -/
theorem finite_hoeffding {α : Type} [Fintype α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (f : α → ℝ) {c : ℝ}
    (hf : ∀ a b, |f a - f b| ≤ c) (t : ℝ) : ∑ a, p a * exp (t * (f a - ∑ b, p b * f b)) ≤ exp (c ^ 2 * t ^ 2 / 8) := by
  let : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  let μ : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), hs, ENNReal.ofReal_one])
  have hi (g : α → ℝ) : ∫ a, g a ∂μ.toMeasure = ∑ a, p a * g a := by
    rw [PMF.integral_eq_sum]
    exact sum_congr rfl fun a _ => by simp only [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp a), smul_eq_mul]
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
  rw [Real.norm_eq_abs, show (|f b - f a| / 2) ^ 2 * t ^ 2 / 2 = |f b - f a| ^ 2 * t ^ 2 / 8 by ring]
  gcongr
  exact hf _ _

/-- `f` changes by at most `c i` when only the variable `i` changes. -/
def BoundedDiff (f : P.Outcome → ℝ) (c : P.ι → ℝ) : Prop :=
  ∀ i (ω η : P.Outcome), (∀ j, j ≠ i → ω j = η j) → |f ω - f η| ≤ c i

theorem average_bd {f : P.Outcome → ℝ} {c : P.ι → ℝ} (h : P.BoundedDiff f c) (i : P.ι) : P.BoundedDiff (P.average i f) c := by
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

theorem average_mgf {f : P.Outcome → ℝ} {c : P.ι → ℝ} (h : P.BoundedDiff f c) (i : P.ι) (t : ℝ) (ω : P.Outcome) :
    P.average i (fun η => exp (t * (f η - P.expect f))) ω ≤
      exp (c i ^ 2 * t ^ 2 / 8) * exp (t * (P.average i f ω - P.expect f)) := by
  have hb (a b : P.Ω i) : |f (update ω i a) - f (update ω i b)| ≤ c i :=
    h i (update ω i a) (update ω i b) fun j hj => by rw [update_of_ne hj, update_of_ne hj]
  have hmgf := finite_hoeffding (P.p i) (P.p_nonneg i) (P.p_sum i) (fun a => f (update ω i a)) hb t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmgf (exp_pos _).le)
  unfold average
  rw [sum_mul]
  refine le_of_eq (sum_congr rfl fun a _ => ?_)
  dsimp only
  rw [mul_assoc, ← exp_add]
  exact congrArg (fun x => P.p i a * exp x) (by ring)

/-- The exponential moments; only the variables on which `f` depends count. -/
theorem mgf_bound {f : P.Outcome → ℝ} {c : P.ι → ℝ} (h : P.BoundedDiff f c) {S : Finset P.ι} (hd : P.DependsOn f ↑S) (t : ℝ) :
    P.expect (fun ω => exp (t * (f ω - P.expect f))) ≤ exp ((∑ i ∈ S, c i ^ 2) * t ^ 2 / 8) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [coe_empty] at hd
    have e : (fun ω => exp (t * (f ω - P.expect f))) = fun _ => 1 := funext fun ω => by
      rw [P.eq_expect hd ω, sub_self, mul_zero, exp_zero]
    rw [e, P.expect_const, sum_empty, zero_mul, zero_div, exp_zero]
  | @insert i S hi ih =>
    rw [← P.expect_average i fun ω => exp (t * (f ω - P.expect f))]
    refine (P.expect_mono (P.average_mgf h i t)).trans ?_
    rw [P.expect_const_mul, sum_insert hi, add_mul, add_div, exp_add]
    have hh := ih (P.average_bd h i) (P.average_dep hd)
    rw [expect_average] at hh
    exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

theorem two_tails (f : P.Outcome → ℝ) (t r : ℝ) (hr : 0 ≤ r) :
    P.prob (fun ω => t ≤ |f ω - P.expect f|) * exp (r * t) ≤
      P.expect (fun ω => exp (r * (f ω - P.expect f))) + P.expect (fun ω => exp (-r * (f ω - P.expect f))) := by
  change _ ≤ (∑ ω, P.weight ω * exp (r * (f ω - P.expect f))) + ∑ ω, P.weight ω * exp (-r * (f ω - P.expect f))
  unfold prob
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have hw := P.weight_nonneg ω
  rw [← mul_add]
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left ?_ hw
    rcases le_abs.mp h with h | h
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hr)).trans (le_add_of_nonneg_right (exp_pos _).le)
    · rw [neg_mul, ← mul_neg]
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hr)).trans (le_add_of_nonneg_left (exp_pos _).le)
  · rw [zero_mul]
    positivity

/-- **McDiarmid's inequality.** -/
theorem concentration {f : P.Outcome → ℝ} {c : P.ι → ℝ} (h : P.BoundedDiff f c) {t : ℝ} (ht : 0 < t) :
    P.prob (fun ω => t ≤ |f ω - P.expect f|) ≤ 2 * exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  let v := ∑ i, c i ^ 2
  let r := 4 * t / v
  have hv : 0 ≤ v := sum_nonneg fun i _ => sq_nonneg _
  have hr : 0 ≤ r := div_nonneg (by positivity) hv
  have hd : P.DependsOn f ↑(univ : Finset P.ι) := fun ω η he => congrArg f (funext fun i => he i (mem_univ i))
  have hb := (P.two_tails f t r hr).trans (add_le_add (P.mgf_bound h hd r) (P.mgf_bound h hd (-r)))
  rw [neg_sq, ← two_mul] at hb
  have he : v * r ^ 2 / 8 = (-2 * t ^ 2 / v) + r * t := by
    unfold r
    by_cases hz : v = 0
    · simp [hz]
    field_simp
    ring
  apply (mul_le_mul_iff_left₀ (exp_pos (r * t))).mp
  rw [mul_assoc, ← exp_add, ← he]
  exact hb

end FinProd

end Groups
