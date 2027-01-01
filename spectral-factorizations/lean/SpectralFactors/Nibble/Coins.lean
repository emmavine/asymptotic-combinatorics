module

public import ArcMarginals.Common.Concentration

@[expose] public section

/-! Sparse coin experiments and a variance-sensitive bounded-differences estimate. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Function

/-- All coordinates are sampled independently. Inactive ones are fixed at zero. -/
structure Coins (I : Type) where
  active : Finset I
  rate : ℝ
  nonneg : 0 ≤ rate

namespace Coins

variable {I : Type} [Fintype I] (R : Coins I)

def bias (i : I) := if i ∈ R.active then 1 - exp (-R.rate) else 0

lemma bias_nonneg (i : I) : 0 ≤ R.bias i := by
  unfold bias
  split
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr R.nonneg))
  · exact le_rfl

lemma bias_le_rate (i : I) : R.bias i ≤ R.rate := by
  unfold bias
  split
  · linarith [Real.add_one_le_exp (-R.rate)]
  · exact R.nonneg

lemma bias_le_one (i : I) : R.bias i ≤ 1 := by
  unfold bias
  split
  · exact sub_le_self _ (exp_pos _).le
  · exact zero_le_one

abbrev space : FinProd where
  ι := I
  Ω _ := Bool
  p i b := if b then R.bias i else 1 - R.bias i
  p_nonneg i b := by
    cases b
    · exact sub_nonneg.mpr (R.bias_le_one i)
    · exact R.bias_nonneg i
  p_sum i := by simp [Fintype.sum_bool]

lemma prob_hit (i : I) : R.space.prob (fun ω => ω i = true) = R.bias i := by
  rw [FinProd.prob_eq_expect]
  exact (ExpectTools.expect_coord R.space i (fun b => if b = true then 1 else 0)).trans
    (by change (∑ b : Bool, (if b then R.bias i else 1 - R.bias i) *
      (if b = true then (1:ℝ) else 0)) = R.bias i
        simp [Fintype.sum_bool])

lemma prob_pair (i j : I) (hij : i ≠ j) :
    R.space.prob (fun ω => ω i = true ∧ ω j = true) ≤ R.rate ^ 2 := by
  have dep (k : I) : R.space.DependsOn (fun ω => ω k = true) ↑({k} : Finset I) := by
    intro ω η h
    dsimp only
    rw [h k (by simp)]
  rw [R.space.prob_independent (dep i) (dep j) (by simpa using hij),
    R.prob_hit, R.prob_hit, sq]
  exact mul_le_mul (R.bias_le_rate i) (R.bias_le_rate j) (R.bias_nonneg j) R.nonneg

lemma prob_avoid (s : Finset I) (hs : s ⊆ R.active) :
    R.space.prob (fun ω => ∀ i ∈ s, ω i = false) = exp (-R.rate * s.card) := by
  induction s using Finset.induction_on with
  | empty => simp [FinProd.prob, FinProd.sum_weight]
  | @insert i s hi ih =>
    have h₁ : i ∈ R.active := hs (mem_insert_self _ _)
    have h₂ : s ⊆ R.active := (subset_insert _ _).trans hs
    have dep₁ : R.space.DependsOn (fun ω => ω i = false) ↑({i} : Finset I) := by
      intro ω η h
      dsimp only
      rw [h i (by simp)]
    have dep₂ : R.space.DependsOn (fun ω => ∀ j ∈ s, ω j = false) ↑s := by
      intro ω η h
      exact propext (forall_congr' fun j => forall_congr' fun hj => by rw [h j hj])
    have prob₁ : R.space.prob (fun ω => ω i = false) = exp (-R.rate) := by
      rw [FinProd.prob_eq_expect]
      exact (ExpectTools.expect_coord R.space i (fun b => if b = false then 1 else 0)).trans
        (by change (∑ b : Bool, (if b then R.bias i else 1 - R.bias i) *
          (if b = false then (1:ℝ) else 0)) = exp (-R.rate)
            simp [Fintype.sum_bool, bias, h₁])
    simp only [forall_mem_insert, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [R.space.prob_independent dep₁ dep₂ (by simpa using hi), prob₁, ih h₂, ← exp_add]
    congr 1
    ring

/-- The extra factor of the bias in the variance is needed for sparse trials. -/
lemma binary_mgf {p x y t : ℝ} (hp : 0 ≤ p) (hxy : |x - y| ≤ 3) (ht : |t| ≤ 1 / 3) :
    p * exp (t * (x - (p * x + (1 - p) * y))) +
      (1 - p) * exp (t * (y - (p * x + (1 - p) * y))) ≤ exp (9 * p * t ^ 2) := by
  let u := t * (x - y)
  have hu : |u| ≤ 1 := by
    rw [show u = t * (x - y) from rfl, abs_mul]
    exact (mul_le_mul ht hxy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have huu : u ^ 2 ≤ 9 * t ^ 2 := by
    have hh : (x - y) ^ 2 ≤ 9 := by nlinarith [sq_le_sq.mpr (show |x - y| ≤ |(3:ℝ)| by simpa)]
    exact (show u ^ 2 = (x - y)^2 * t ^ 2 by unfold u; ring).le.trans
      (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
  calc
    _ = (1 + p * (exp u - 1)) * exp (-p * u) := by
      rw [show t * (x - (p * x + (1 - p) * y)) = u + -p * u by unfold u; ring,
        show t * (y - (p * x + (1 - p) * y)) = -p * u by unfold u; ring, exp_add]
      ring
    _ ≤ exp (p * (u + u ^ 2)) * exp (-p * u) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply le_trans _ (Real.add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_left (show exp u - 1 ≤ u + u ^ 2 by linarith) hp]
    _ ≤ _ := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left huu hp]

lemma average_mgf {f : R.space.Outcome → ℝ} (h : R.space.BoundedDiff f (fun _ => 3))
    (i : I) {t : ℝ} (ht : |t| ≤ 1 / 3) (ω : R.space.Outcome) :
    R.space.average i (fun η => exp (t * (f η - R.space.expect f))) ω ≤
    exp (9 * R.rate * t ^ 2) * exp (t * (R.space.average i f ω - R.space.expect f)) := by
  have hb : |f (update ω i true) - f (update ω i false)| ≤ 3 :=
    h i (update ω i true) (update ω i false) fun j hj => by
      rw [update_of_ne hj, update_of_ne hj]
  have hmgf : (∑ b, R.space.p i b * exp (t * (f (update ω i b) -
      R.space.average i f ω))) ≤ exp (9 * R.rate * t ^ 2) := by
    have hh := binary_mgf (R.bias_nonneg i) hb ht
    refine le_trans ?_ (hh.trans (exp_le_exp.mpr ?_))
    · unfold FinProd.average
      change (∑ b : Bool, (if b then R.bias i else 1 - R.bias i) *
        exp (t * (f (update ω i b) - ∑ a : Bool, (if a then R.bias i else 1 - R.bias i) *
          f (update ω i a)))) ≤ _
      simp [Fintype.sum_bool]
    · gcongr
      exact R.bias_le_rate i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmgf (exp_pos _).le)
  rw [FinProd.average, sum_mul]
  refine le_of_eq (sum_congr rfl fun b _ => ?_)
  dsimp only
  rw [mul_assoc, ← exp_add]
  exact congrArg (fun x => R.space.p i b * exp x) (by ring)

/-- Successive coordinate averaging, with the binary moment estimate. -/
theorem mgf {f : R.space.Outcome → ℝ} (h : R.space.BoundedDiff f (fun _ => 3))
    {S : Finset I} (hd : R.space.DependsOn f ↑S) {t : ℝ} (ht : |t| ≤ 1 / 3) :
    R.space.expect (fun ω => exp (t * (f ω - R.space.expect f))) ≤
      exp (S.card * (9 * R.rate * t ^ 2)) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [coe_empty] at hd
    simp only [R.space.eq_expect hd, sub_self, mul_zero, exp_zero, R.space.expect_const,
      card_empty, Nat.cast_zero, zero_mul, le_refl]
  | @insert i S hi ih =>
    rw [← R.space.expect_average i (fun ω => exp (t * (f ω - R.space.expect f)))]
    refine (ExpectTools.expect_mono'' R.space (R.average_mgf h i ht)).trans ?_
    rw [ExpectTools.expect_const_mul'', card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm, exp_add]
    have hh := ih (R.space.average_bd h i) (R.space.average_dep hd)
    rw [FinProd.expect_average] at hh
    exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

theorem tails {f : R.space.Outcome → ℝ} (h : R.space.BoundedDiff f (fun _ => 3))
    {S : Finset I} (hd : R.space.DependsOn f ↑S) (u : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 3) :
    R.space.prob (fun ω => u ≤ |f ω - R.space.expect f|) ≤
      2 * exp (S.card * (9 * R.rate * t ^ 2) - t * u) := by
  have h₁ := R.mgf h hd (show |t| ≤ 1 / 3 by rwa [abs_of_nonneg ht])
  have h₂ := R.mgf h hd (show |-t| ≤ 1 / 3 by rwa [abs_neg, abs_of_nonneg ht])
  rw [neg_sq] at h₂
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos _)]
  refine (R.space.two_tails f u t ht).trans ?_
  rw [two_mul]
  exact add_le_add h₁ h₂

end Coins

end

end SpectralFactors.Nibble
