module

public import Mathlib

@[expose] public section

/-!
# Counting the excluded centres, and states of maximal index

All the bounds are cardinalities of finite sets: no probability is used.
`A e` is the set of letters of the cell `e`; `k` bounds its size and `d` bounds the degree of a letter.
-/

namespace Duplex.Scales
open Finset
open scoped Classical

section Incidence

variable {E V : Type*} [Fintype E] {A : E → Finset V} {k d : ℕ}

/-- Cells which contain a letter of `Z`. -/
theorem card_touch_letters (hd : ∀ v, #{f | v ∈ A f} ≤ d) (Z : Finset V) :
    #{f | ∃ v ∈ Z, v ∈ A f} ≤ #Z * d := by
  refine (card_le_card (t := Z.biUnion fun v => {f | v ∈ A f}) fun f hf => ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun v _ => hd v)
  simpa using hf

/-- Cells which touch one given cell. -/
theorem card_touch_cell (hk : ∀ e, #(A e) ≤ k) (hd : ∀ v, #{f | v ∈ A f} ≤ d) (e : E) :
    #{f | ¬ Disjoint (A f) (A e)} ≤ k * d := by
  refine (card_le_card fun f hf => ?_).trans ((card_touch_letters hd (A e)).trans (Nat.mul_le_mul_right _ (hk e)))
  simp only [mem_filter, mem_univ, true_and, not_disjoint_iff] at hf ⊢
  obtain ⟨v, h1, h2⟩ := hf
  exact ⟨v, h2, h1⟩

/-- Weighted double count: the sum over the centres of the weight of the touched cells. -/
theorem sum_touch_le (hk : ∀ e, #(A e) ≤ k) (hd : ∀ v, #{f | v ∈ A f} ≤ d) (S : Finset E) {w : E → ℝ}
    (hw : ∀ e ∈ S, 0 ≤ w e) :
    ∑ f, ∑ e ∈ S with ¬ Disjoint (A f) (A e), w e ≤ k * d * ∑ e ∈ S, w e := by
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  gcongr
  · exact hw e he
  · exact_mod_cast card_touch_cell hk hd e

/-- Cells which touch a cell of `S`. -/
theorem card_touch (hk : ∀ e, #(A e) ≤ k) (hd : ∀ v, #{f | v ∈ A f} ≤ d) (S : Finset E) :
    #{f | ∃ e ∈ S, ¬ Disjoint (A f) (A e)} ≤ #S * (k * d) := by
  refine (card_le_card (t := S.biUnion fun e => {f | ¬ Disjoint (A f) (A e)}) fun f hf => ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun e _ => card_touch_cell hk hd e)
  simpa using hf

end Incidence

section Exclusion

variable {E X Y Ω ι : Type*} [Fintype E]

/-- First moment bound. -/
theorem card_large_le {f : E → ℝ} (hf : ∀ e, 0 ≤ f e) {a M : ℝ} (ha : 0 < a) (hM : ∑ e, f e ≤ M) :
    (#{e | a ≤ f e} : ℝ) ≤ M / a := by
  rw [le_div_iff₀ ha, ← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ fun e he => (mem_filter.mp he).2).trans (le_trans ?_ hM)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => hf e

end Exclusion

/-! ### States of maximal index -/

/-- A valid state of maximal index. -/
theorem exists_maximal_state {α : Type*} {valid : α → Prop} {idx : α → ℕ} {B : ℕ} {start : α} (h0 : valid start)
    (hB : ∀ a, valid a → idx a ≤ B) :
    ∃ a, valid a ∧ idx start ≤ idx a ∧ ∀ a', valid a' → idx a' ≤ idx a := by
  let S : Set ℕ := {i | ∃ a, valid a ∧ idx a = i}
  have hS : BddAbove S := ⟨B, by rintro _ ⟨a, ha, rfl⟩; exact hB a ha⟩
  obtain ⟨a, ha, hi⟩ := Nat.sSup_mem (s := S) ⟨_, start, h0, rfl⟩ hS
  exact ⟨a, ha, hi ▸ le_csSup hS ⟨start, h0, rfl⟩, fun a' h' => hi ▸ le_csSup hS ⟨a', h', rfl⟩⟩

/-- Every action leads from a valid state to a valid state of larger index: some valid state admits no action. -/
theorem exists_final_state {α : Type*} {valid : α → Prop} {act : α → α → Prop} {idx : α → ℕ} {B : ℕ} {start : α}
    (h0 : valid start) (hB : ∀ a, valid a → idx a ≤ B)
    (hact : ∀ a a', valid a → act a a' → valid a' ∧ idx a < idx a') : ∃ a, valid a ∧ ∀ a', ¬ act a a' := by
  obtain ⟨a, ha, -, hmax⟩ := exists_maximal_state h0 hB
  exact ⟨a, ha, fun a' h' => (hact a a' ha h').2.not_ge (hmax a' (hact a a' ha h').1)⟩

end Duplex.Scales
