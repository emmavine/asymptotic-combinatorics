module

public import Mathlib

@[expose] public section

/-!
# Finite product probability spaces
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ArcMarginals

open Finset Function

/-- A finite product space of independent variables. -/
structure FinProd where
  ι : Type
  [instFι : Fintype ι]
  [instDι : DecidableEq ι]
  Ω : ι → Type
  [instFΩ : ∀ i, Fintype (Ω i)]
  [instDΩ : ∀ i, DecidableEq (Ω i)]
  p : ∀ i, Ω i → ℝ
  p_nonneg : ∀ i a, 0 ≤ p i a
  p_sum : ∀ i, ∑ a, p i a = 1

attribute [instance] FinProd.instFι FinProd.instDι FinProd.instFΩ FinProd.instDΩ

namespace FinProd

variable (P : FinProd)

/-- An outcome: one value for each variable. -/
abbrev Outcome := ∀ i, P.Ω i

/-- The probability of an outcome: the product of the laws. -/
noncomputable def weight (ω : P.Outcome) : ℝ := ∏ i, P.p i (ω i)

open Classical in
/-- The probability of an event. -/
noncomputable def prob (A : P.Outcome → Prop) : ℝ := ∑ ω, if A ω then P.weight ω else 0

/-- The expectation. -/
noncomputable def expect (f : P.Outcome → ℝ) : ℝ := ∑ ω, P.weight ω * f ω

/-- `f` depends only on the variables of `S`. -/
def DependsOn {β : Sort*} (f : P.Outcome → β) (S : Set P.ι) : Prop :=
  ∀ ω ω' : P.Outcome, (∀ i ∈ S, ω i = ω' i) → f ω = f ω'

lemma weight_nonneg (ω : P.Outcome) : 0 ≤ P.weight ω :=
  Finset.prod_nonneg fun i _ => P.p_nonneg i (ω i)

lemma sum_weight : ∑ ω, P.weight ω = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i a => P.p i a)]
  simp [P.p_sum]

lemma prob_eq (A : P.Outcome → Prop) [DecidablePred A] :
    P.prob A = ∑ ω, if A ω then P.weight ω else 0 := by
  unfold prob
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω <;> simp [h]

lemma prob_nonneg (A : P.Outcome → Prop) : 0 ≤ P.prob A := by
  classical
  rw [prob_eq]
  exact sum_nonneg fun ω _ => by split_ifs; exacts [P.weight_nonneg ω, le_refl 0]

lemma prob_mono {A B : P.Outcome → Prop} (h : ∀ ω, A ω → B ω) : P.prob A ≤ P.prob B := by
  classical
  rw [prob_eq, prob_eq]
  refine sum_le_sum fun ω _ => ?_
  by_cases hA : A ω
  · rw [if_pos hA, if_pos (h ω hA)]
  · rw [if_neg hA]
    split_ifs
    exacts [P.weight_nonneg ω, le_refl 0]

lemma prob_false : P.prob (fun _ => False) = 0 := by
  classical
  rw [prob_eq]
  simp

lemma prob_eq_expect (A : P.Outcome → Prop) [DecidablePred A] :
    P.prob A = P.expect (fun ω => if A ω then 1 else 0) := by
  rw [prob_eq]
  unfold expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω <;> simp [h]

lemma expect_congr {f g : P.Outcome → ℝ} (h : ∀ ω, f ω = g ω) : P.expect f = P.expect g := by
  unfold expect
  simp [h]

end FinProd

namespace ProbTools

variable (P : FinProd)

lemma prob_eq' (A : P.Outcome → Prop) [DecidablePred A] :
    P.prob A = ∑ ω, if A ω then P.weight ω else 0 := by
  unfold FinProd.prob
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω <;> simp [h]

/-- Monotonicity, almost surely. -/
lemma prob_mono_ae {A B : P.Outcome → Prop} (h : ∀ ω, P.weight ω ≠ 0 → A ω → B ω) :
    P.prob A ≤ P.prob B := by
  classical
  rw [prob_eq', prob_eq']
  refine sum_le_sum fun ω _ => ?_
  by_cases hw : P.weight ω = 0
  · simp [hw]
  by_cases hA : A ω
  · rw [ite_eq_left hA, ite_eq_left (h ω hw hA)]
  · rw [ite_eq_right hA]; split_ifs; exacts [P.weight_nonneg ω, le_refl 0]

lemma prob_or_le (A B : P.Outcome → Prop) :
    P.prob (fun ω => A ω ∨ B ω) ≤ P.prob A + P.prob B := by
  classical
  rw [prob_eq', prob_eq', prob_eq', ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := P.weight_nonneg ω
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, this]

lemma prob_exists_le {α : Type*} (s : Finset α) (A : α → P.Outcome → Prop) :
    P.prob (fun ω => ∃ a ∈ s, A a ω) ≤ ∑ a ∈ s, P.prob (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, sum_empty]
    unfold FinProd.prob; simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    calc P.prob (fun ω => ∃ b ∈ insert a s, A b ω)
        = P.prob (fun ω => A a ω ∨ ∃ b ∈ s, A b ω) := by
          congr 1; funext ω; simp [Finset.mem_insert]
      _ ≤ P.prob (A a) + P.prob (fun ω => ∃ b ∈ s, A b ω) := prob_or_le P _ _
      _ ≤ _ := by linarith [ih]

end ProbTools

namespace ExpectTools

variable (P : FinProd)

lemma weight_update_mul (ω : P.Outcome) (i : P.ι) (a : P.Ω i) :
    P.weight ω * P.p i a = P.weight (Function.update ω i a) * P.p i (ω i) := by
  unfold FinProd.weight
  rw [← Finset.mul_prod_erase univ (fun j => P.p j (ω j)) (mem_univ i),
    ← Finset.mul_prod_erase univ (fun j => P.p j (Function.update ω i a j)) (mem_univ i)]
  have : ∏ j ∈ univ.erase i, P.p j (Function.update ω i a j) = ∏ j ∈ univ.erase i, P.p j (ω j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this, Function.update_self]; ring

/-- Resampling one coordinate. -/
lemma expect_resample (f : P.Outcome → ℝ) (i : P.ι) :
    P.expect f = P.expect (fun ω => ∑ a, P.p i a * f (Function.update ω i a)) := by
  unfold FinProd.expect
  set σ : P.Outcome × P.Ω i → P.Outcome × P.Ω i := fun x => (Function.update x.1 i x.2, x.1 i)
    with hσdef
  have hσ : Function.Involutive σ := by
    intro x
    obtain ⟨ω, a⟩ := x
    simp only [hσdef, Function.update_self, Function.update_idem, Function.update_eq_self]
  have h := Equiv.sum_comp (hσ.toPerm σ) (fun x => P.p i x.2 * (P.weight x.1 * f x.1))
  simp only [Function.Involutive.coe_toPerm, Fintype.sum_prod_type, hσdef] at h
  have lhs : ∑ ω, P.weight ω * ∑ a, P.p i a * f (Function.update ω i a) =
      ∑ ω, ∑ a, P.p i (ω i) * (P.weight (Function.update ω i a) * f (Function.update ω i a)) := by
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have := weight_update_mul P ω i a
    calc P.weight ω * (P.p i a * f (Function.update ω i a))
        = (P.weight ω * P.p i a) * f (Function.update ω i a) := by ring
      _ = _ := by rw [this]; ring
  rw [lhs, h]
  refine sum_congr rfl fun ω _ => ?_
  rw [← sum_mul, P.p_sum, one_mul]

lemma expect_const_mul'' (c : ℝ) (f : P.Outcome → ℝ) :
    P.expect (fun ω => c * f ω) = c * P.expect f := by
  unfold FinProd.expect
  rw [mul_sum]
  exact sum_congr rfl fun ω _ => by ring

lemma expect_mono'' {f g : P.Outcome → ℝ} (h : ∀ ω, f ω ≤ g ω) : P.expect f ≤ P.expect g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.weight_nonneg ω)

/-- Independence of a function of the coordinate `i` and a function of the others. -/
lemma expect_indep (i : P.ι) (φ : P.Ω i → ℝ) (g : P.Outcome → ℝ)
    (hg : ∀ ω a, g (Function.update ω i a) = g ω) :
    P.expect (fun ω => φ (ω i) * g ω) = (∑ a, P.p i a * φ a) * P.expect g := by
  rw [expect_resample P _ i]
  have : ∀ ω : P.Outcome, ∑ a, P.p i a * (φ (Function.update ω i a i) * g (Function.update ω i a)) =
      (∑ a, P.p i a * φ a) * g ω := by
    intro ω
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Function.update_self, hg]; ring
  simp only [this]
  exact expect_const_mul'' P _ _

lemma expect_coord (i : P.ι) (φ : P.Ω i → ℝ) :
    P.expect (fun ω => φ (ω i)) = ∑ a, P.p i a * φ a := by
  have := expect_indep P i φ (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one] at this
  rw [this]
  unfold FinProd.expect
  rw [← sum_mul, P.sum_weight]; ring

end ExpectTools

namespace FinProd

variable (P : FinProd)

noncomputable section

def average (i : P.ι) (f : P.Outcome → ℝ) (ω : P.Outcome) :=
  ∑ a, P.p i a * f (update ω i a)

lemma expect_average (i : P.ι) (f : P.Outcome → ℝ) :
    P.expect (P.average i f) = P.expect f := (ExpectTools.expect_resample P f i).symm

lemma average_dep {S : Finset P.ι} {i : P.ι} {f : P.Outcome → ℝ}
    (hf : P.DependsOn f ↑(insert i S)) : P.DependsOn (P.average i f) S := by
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

lemma eq_expect {f : P.Outcome → ℝ} (hf : P.DependsOn f ∅) (ω : P.Outcome) :
    f ω = P.expect f := by
  have he (η : P.Outcome) : f η = f ω := hf η ω (by simp)
  unfold expect
  conv_rhs => arg 2; ext η; rw [he η]
  rw [← sum_mul, P.sum_weight, one_mul]

lemma expect_const (c : ℝ) : P.expect (fun _ => c) = c := by
  rw [expect, ← sum_mul, P.sum_weight, one_mul]

theorem expect_independent {S T : Finset P.ι} {f g : P.Outcome → ℝ}
    (hf : P.DependsOn f ↑S) (hg : P.DependsOn g ↑T) (h : Disjoint S T) :
    P.expect (fun ω => f ω * g ω) = P.expect f * P.expect g := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [coe_empty] at hf
    exact (P.expect_congr fun ω => congrArg (· * g ω) (P.eq_expect hf ω)).trans
      (ExpectTools.expect_const_mul'' P _ _)
  | @insert i S _ ih =>
    rw [Finset.disjoint_insert_left] at h
    have hg' (ω : P.Outcome) (a : P.Ω i) : g (update ω i a) = g ω := by
      refine hg _ _ fun j hj => update_of_ne ?_ _ _
      exact fun he => h.1 (he ▸ mem_coe.mp hj)
    rw [← P.expect_average i f, ← ih (P.average_dep hf) h.2, ← P.expect_average i (fun ω => f ω * g ω)]
    refine P.expect_congr fun ω => ?_
    unfold average
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by simp only [hg', mul_assoc]

theorem prob_independent {S T : Finset P.ι} {A B : P.Outcome → Prop}
    (ha : P.DependsOn A ↑S) (hb : P.DependsOn B ↑T) (h : Disjoint S T) :
    P.prob (fun ω => A ω ∧ B ω) = P.prob A * P.prob B := by
  classical
  rw [prob_eq_expect, prob_eq_expect, prob_eq_expect]
  refine Eq.trans ?_ (P.expect_independent (S := S) (T := T) ?_ ?_ h)
  · refine P.expect_congr fun ω => ?_
    by_cases hω : A ω <;> simp [hω]
  · intro ω η he
    simp [ha ω η he]
  · intro ω η he
    simp [hb ω η he]

end

end FinProd

end ArcMarginals
