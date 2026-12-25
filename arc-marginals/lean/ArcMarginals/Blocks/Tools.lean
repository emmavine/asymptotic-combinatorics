module

public import ArcMarginals.Blocks.Statement

@[expose] public section

/-!
# Tools: push-forward of a law, sums over one side of a predicate, gluing two bijections
-/

namespace Blocks

open Finset Realization

/-! ## Push-forward of finite masses -/

section Push

variable {A Ω : Type} [Fintype A] [Fintype Ω] [DecidableEq Ω]

def push (g : A → Ω) (μ : A → ℝ) : Ω → ℝ := fun ω => ∑ a, if g a = ω then μ a else 0

lemma push_apply_of_injective {g : A → Ω} (hg : Function.Injective g) (μ : A → ℝ) (a : A) :
    push g μ (g a) = μ a := by
  unfold push
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [if_neg fun h => hb (hg h)]
  · simp

lemma push_ne_zero {g : A → Ω} {μ : A → ℝ} {ω : Ω} (h : push g μ ω ≠ 0) : ∃ a, g a = ω ∧ μ a ≠ 0 := by
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at ha with hga
  · exact ⟨a, hga, ha⟩
  · exact absurd rfl ha

lemma push_nonneg (g : A → Ω) {μ : A → ℝ} (h : ∀ a, 0 ≤ μ a) (ω : Ω) : 0 ≤ push g μ ω :=
  sum_nonneg fun a _ => by split_ifs <;> simp [h a]

lemma sum_push (g : A → Ω) (μ : A → ℝ) : ∑ ω, push g μ ω = ∑ a, μ a := by
  unfold push
  rw [sum_comm]
  simp

lemma prob_push (g : A → Ω) (μ : A → ℝ) (E : Ω → Prop) :
    prob (push g μ) E = prob μ fun a => E (g a) := by
  classical
  unfold prob push
  have : ∀ ω, (if E ω then ∑ a, (if g a = ω then μ a else 0) else 0)
      = ∑ a, if g a = ω then (if E (g a) then μ a else 0) else 0 := by
    intro ω
    split_ifs with h
    · refine sum_congr rfl fun a _ => ?_
      split_ifs with h1 h2
      · rfl
      · exact absurd (h1 ▸ h) h2
      · rfl
    · symm
      refine sum_eq_zero fun a _ => ?_
      split_ifs with h1 h2
      · exact absurd (h1 ▸ h2) h
      · rfl
      · rfl
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp

lemma sum_negMulLog_push {g : A → Ω} (hg : Function.Injective g) (μ : A → ℝ) :
    ∑ ω, Real.negMulLog (push g μ ω) = ∑ a, Real.negMulLog (μ a) := by
  symm
  refine Finset.sum_of_injOn g hg.injOn (fun _ _ => mem_coe.2 (mem_univ _)) (fun ω _ h => ?_)
    (fun a _ => by rw [push_apply_of_injective hg])
  have : push g μ ω = 0 := by
    by_contra h0
    obtain ⟨a, ha, -⟩ := push_ne_zero h0
    exact h ⟨a, mem_coe.2 (mem_univ _), ha⟩
  simp [this]

end Push

/-! ## Probabilities -/

lemma prob_iff {Ω : Type} [Fintype Ω] (ν : Ω → ℝ) {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob ν E = prob ν F :=
  congrArg (prob ν) (funext fun ω => propext (h ω))

lemma sum_ite_eq_prob {Ω : Type} [Fintype Ω] (ν : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    (∑ ω, if E ω then ν ω else 0) = prob ν E := by
  unfold prob
  exact sum_congr rfl fun ω _ => by split_ifs <;> rfl

/-! ## Sums restricted by a predicate -/

lemma sum_filter_subtype {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (F : α → ℝ) :
    ∑ x ∈ univ.filter p, F x = ∑ x : {x // p x}, F x.val :=
  Finset.sum_subtype _ (by simp) F

lemma sum_split_subtype {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (F : α → ℝ) :
    ∑ x, F x = (∑ x : {x // p x}, F x.val) + ∑ x : {x // ¬ p x}, F x.val := by
  rw [← sum_filter_add_sum_filter_not univ p F, sum_filter_subtype, sum_filter_subtype]

lemma sum_eq_sum_subtype {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (F : α → ℝ)
    (h : ∀ x, F x ≠ 0 → p x) : ∑ x, F x = ∑ x : {x // p x}, F x.val := by
  rw [← sum_filter_subtype, sum_filter_of_ne fun x _ hx => h x hx]

/-! ## Gluing two bijections -/

section Glue

variable {R C : Type} {p : R → Prop} {q : C → Prop} [DecidablePred p] [DecidablePred q]

def glue (β : {x // p x} ≃ {y // q y}) (σ : {x // ¬ p x} ≃ {y // ¬ q y}) : R ≃ C :=
  (Equiv.sumCompl p).symm.trans ((Equiv.sumCongr β σ).trans (Equiv.sumCompl q))

lemma glue_pos (β : {x // p x} ≃ {y // q y}) (σ : {x // ¬ p x} ≃ {y // ¬ q y}) {x : R} (h : p x) :
    glue β σ x = (β ⟨x, h⟩).val := by
  simp [glue, Equiv.sumCompl_symm_apply_of_pos h]

lemma glue_neg (β : {x // p x} ≃ {y // q y}) (σ : {x // ¬ p x} ≃ {y // ¬ q y}) {x : R} (h : ¬ p x) :
    glue β σ x = (σ ⟨x, h⟩).val := by
  simp [glue, Equiv.sumCompl_symm_apply_of_neg h]

lemma glue_injective {β β' : {x // p x} ≃ {y // q y}} {σ σ' : {x // ¬ p x} ≃ {y // ¬ q y}}
    (h : glue β σ = glue β' σ') : β = β' ∧ σ = σ' := by
  constructor
  · ext ⟨x, hx⟩
    have := DFunLike.congr_fun h x
    rwa [glue_pos _ _ hx, glue_pos _ _ hx] at this
  · ext ⟨x, hx⟩
    have := DFunLike.congr_fun h x
    rwa [glue_neg _ _ hx, glue_neg _ _ hx] at this

end Glue

end Blocks
