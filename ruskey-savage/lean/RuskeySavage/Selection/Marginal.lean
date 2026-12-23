module

public import Mathlib

@[expose] public section

/-!
# Marginals of a mass function on finitely many coordinates

A configuration is a function `Fin N → A`. `marg S f ω` is the total mass of the configurations that agree
with `ω` on `S`. `Dep S f` says that `f` only reads the coordinates of `S`.
-/

set_option linter.unusedSectionVars false

namespace Combined.Draw

open Finset

variable {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

/-- The positions `a ≤ i < b`. -/
def ivl (a b : ℕ) : Finset (Fin N) := univ.filter fun i => a ≤ i.val ∧ i.val < b

@[simp] lemma mem_ivl {a b : ℕ} {i : Fin N} : i ∈ ivl a b ↔ a ≤ i.val ∧ i.val < b := by
  simp [ivl]

lemma ivl_insert_left {a b : ℕ} (i : Fin N) (hi : i.val = a) (h : a < b) :
    insert i (ivl (N := N) (a + 1) b) = ivl a b := by
  ext k; simp only [mem_insert, mem_ivl, Fin.ext_iff, hi]; omega

lemma ivl_insert_right {a b : ℕ} (j : Fin N) (hj : j.val = b) (h : a ≤ b) :
    insert j (ivl (N := N) a b) = ivl a (b + 1) := by
  ext k; simp only [mem_insert, mem_ivl, Fin.ext_iff, hj]; omega

lemma ivl_self (a : ℕ) : ivl (N := N) a a = ∅ := by
  ext k; simp only [mem_ivl, notMem_empty, iff_false]; omega

lemma ivl_all : ivl (N := N) 0 N = univ := by
  ext k; simp [k.isLt]

/-- `f` only reads the coordinates in `S`. -/
def Dep {β : Type*} (S : Finset (Fin N)) (f : (Fin N → A) → β) : Prop :=
  ∀ ω ω' : Fin N → A, (∀ i ∈ S, ω i = ω' i) → f ω = f ω'

lemma Dep.mono {β : Type*} {S T : Finset (Fin N)} {f : (Fin N → A) → β} (h : Dep S f) (hs : S ⊆ T) :
    Dep T f := fun ω ω' e => h ω ω' fun i hi => e i (hs hi)

lemma Dep.update {β : Type*} {S : Finset (Fin N)} {f : (Fin N → A) → β} (h : Dep S f) {i : Fin N}
    (hi : i ∉ S) (ω : Fin N → A) (x : A) : f (Function.update ω i x) = f ω :=
  h _ _ fun k hk => Function.update_of_ne (fun (e : k = i) => hi (e ▸ hk)) _ _

lemma agree_update {S : Finset (Fin N)} {ω ω' : Fin N → A} {i : Fin N} {x : A}
    (e : ∀ k ∈ insert i S, k ≠ i → ω k = ω' k) :
    ∀ k ∈ insert i S, Function.update ω i x k = Function.update ω' i x k := by
  intro k hk
  by_cases h : k = i
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]; exact e k hk h

/-- Total mass of the configurations that agree with `ω` on `S`. -/
def marg (S : Finset (Fin N)) (f : (Fin N → A) → ℝ) (ω : Fin N → A) : ℝ :=
  ∑ σ, if ∀ i ∈ S, σ i = ω i then f σ else 0

lemma marg_dep (S : Finset (Fin N)) (f : (Fin N → A) → ℝ) : Dep S (marg S f) := by
  intro ω ω' e
  unfold marg
  refine sum_congr rfl fun σ _ => ?_
  have : (∀ i ∈ S, σ i = ω i) ↔ ∀ i ∈ S, σ i = ω' i :=
    ⟨fun h i hi => (h i hi).trans (e i hi), fun h i hi => (h i hi).trans (e i hi).symm⟩
  simp only [this]

lemma marg_nonneg (S : Finset (Fin N)) {f : (Fin N → A) → ℝ} (hf : ∀ σ, 0 ≤ f σ) (ω : Fin N → A) :
    0 ≤ marg S f ω := by
  refine sum_nonneg fun σ _ => ?_
  split_ifs
  exacts [hf σ, le_rfl]

lemma marg_empty (f : (Fin N → A) → ℝ) (ω : Fin N → A) : marg ∅ f ω = ∑ σ, f σ := by
  simp [marg]

lemma marg_univ (f : (Fin N → A) → ℝ) (ω : Fin N → A) : marg univ f ω = f ω := by
  unfold marg
  rw [sum_eq_single ω]
  · simp
  · intro σ _ h
    exact if_neg fun e => h (funext fun i => e i (mem_univ _))
  · simp

lemma marg_anti {S T : Finset (Fin N)} (h : S ⊆ T) {f : (Fin N → A) → ℝ} (hf : ∀ σ, 0 ≤ f σ)
    (ω : Fin N → A) : marg T f ω ≤ marg S f ω := by
  refine sum_le_sum fun σ _ => ?_
  by_cases hT : ∀ i ∈ T, σ i = ω i
  · rw [if_pos hT, if_pos fun i hi => hT i (h hi)]
  · rw [if_neg hT]; split_ifs
    exacts [hf σ, le_rfl]

lemma self_le_marg (S : Finset (Fin N)) {f : (Fin N → A) → ℝ} (hf : ∀ σ, 0 ≤ f σ)
    (ω : Fin N → A) : f ω ≤ marg S f ω := by
  have := marg_anti (subset_univ S) hf ω
  rwa [marg_univ] at this

lemma exists_of_marg_pos {S : Finset (Fin N)} {f : (Fin N → A) → ℝ} {ω : Fin N → A}
    (h : 0 < marg S f ω) : ∃ σ, 0 < f σ ∧ ∀ i ∈ S, σ i = ω i := by
  by_contra hn
  refine absurd h (not_lt.2 (sum_nonpos fun σ _ => ?_))
  split_ifs with hc
  · exact not_lt.1 fun hσ => hn ⟨σ, hσ, hc⟩
  · exact le_rfl

/-- Summing a marginal over the value at one more position. -/
lemma sum_marg_update {S : Finset (Fin N)} {i : Fin N} (hi : i ∉ S) (f : (Fin N → A) → ℝ)
    (ω : Fin N → A) : ∑ x, marg (insert i S) f (Function.update ω i x) = marg S f ω := by
  unfold marg
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have key : ∀ x, (∀ k ∈ insert i S, σ k = Function.update ω i x k) ↔
      x = σ i ∧ ∀ k ∈ S, σ k = ω k := by
    intro x
    rw [forall_mem_insert, Function.update_self]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1.symm, fun k hk => ?_⟩
      rw [h2 k hk, Function.update_of_ne (fun (e : k = i) => hi (e ▸ hk))]
    · rintro ⟨h1, h2⟩
      refine ⟨h1.symm, fun k hk => ?_⟩
      rw [h2 k hk, Function.update_of_ne (fun (e : k = i) => hi (e ▸ hk))]
  simp only [key, ite_and]
  rw [sum_ite_eq' univ (σ i)]
  simp

end Combined.Draw
