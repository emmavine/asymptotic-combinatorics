module

public import Duplex.Exchange.Sizes
public import Duplex.Patch.Greedy

@[expose] public section

/-!
# Roles which can be filled at the end

`X` is a small set of letters, and `R` a set of cells with exactly one letter in `X`, the role of the cell. A multiset of roles with a
value `z` is flexible if it is filled by cells of `R` with sum `z` off every short list of letters. Two flexible requests can be added.
-/

namespace Duplex.Initial
open Finset
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Exchange.Table V Cell n}

/-- The cells with one letter in `X`. -/
structure Roles (B : Exchange.Table V Cell n) where
  X : Finset V
  R : Finset Cell
  ρ : Cell → V
  role_X : ∀ e ∈ R, ρ e ∈ X
  role_mem : ∀ e ∈ R, ρ e ∈ B.A e
  only : ∀ e ∈ R, ∀ v ∈ B.A e, v ∈ X → v = ρ e

namespace Roles

variable (D : Roles B) {A : Type} [AddCommGroup A] (κ : Cell → A) (T N : ℕ)

/-- The cells of a role with a given value. -/
def cls (v : V) (a : A) : Finset Cell := {e ∈ D.R | D.ρ e = v ∧ κ e = a}

/-- Few cells of the same role have the same value. -/
def Rare (e : Cell) : Prop := #(D.cls κ (D.ρ e) (κ e)) < T

/-- The cells of `P` have no letter of `W` outside `X`, and no common letter outside `X`. -/
structure Clean (P : Finset Cell) (W : Finset V) : Prop where
  off : ∀ e ∈ P, ∀ w ∈ B.A e, w ∉ D.X → w ∉ W
  apart : ∀ e ∈ P, ∀ e' ∈ P, e ≠ e' → ∀ w ∈ B.A e, w ∈ B.A e' → w ∈ D.X

/-- **Flexible request.** -/
def Flex (M : Multiset V) (z : A) : Prop := ∀ W : Finset V, #W + 2 * M.card ≤ N →
  ∃ P ⊆ D.R, P.val.map D.ρ = M ∧ D.Clean P W ∧ ∑ e ∈ P, κ e = z

/-- The letters outside `X`. -/
def out (P : Finset Cell) : Finset V := P.biUnion fun e => B.A e \ D.X

variable {D κ T N}

theorem mem_out {P : Finset Cell} {w : V} : w ∈ D.out P ↔ ∃ e ∈ P, w ∈ B.A e ∧ w ∉ D.X := by simp [out]

theorem card_out_cell {e : Cell} (he : e ∈ D.R) : #(B.A e \ D.X) = 2 := by
  have h1 : B.A e \ D.X = (B.A e).erase (D.ρ e) := by
    ext w
    rw [mem_sdiff, mem_erase]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (h ▸ D.role_X e he), h1⟩, fun ⟨h1, h2⟩ => ⟨h2, fun h => h1 (D.only e he w h2 h)⟩⟩
  rw [h1, card_erase_of_mem (D.role_mem e he), B.three]

theorem card_out {P : Finset Cell} (hP : P ⊆ D.R) : #(D.out P) ≤ 2 * #P := by
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun e he => (card_out_cell (hP he)).le

theorem exists_out {e : Cell} (he : e ∈ D.R) : ∃ w ∈ B.A e, w ∉ D.X := by
  obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_out_cell he]; norm_num : 0 < #(B.A e \ D.X))
  exact ⟨w, (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩

/-- Two cells of one role have no other common letter. -/
theorem same_role {e e' : Cell} (he : e ∈ D.R) (he' : e' ∈ D.R) (h : D.ρ e = D.ρ e') {w : V} (hw : w ∈ B.A e) (hw' : w ∈ B.A e')
    (hX : w ∉ D.X) : e = e' :=
  B.linear e e' w (D.ρ e) (fun h1 => hX (h1 ▸ D.role_X e he)) hw (D.role_mem e he) hw' (h ▸ D.role_mem e' he')

/-- Union of two clean sets. -/
theorem Clean.union {P P' : Finset Cell} {W : Finset V} (hP : P ⊆ D.R) (h : D.Clean P W) (h' : D.Clean P' (W ∪ D.out P)) :
    Disjoint P P' ∧ D.Clean (P ∪ P') W := by
  have h1 : ∀ e ∈ P, ∀ e' ∈ P', ∀ w ∈ B.A e, w ∈ B.A e' → w ∈ D.X := fun e he e' he' w hw hw' => by
    by_contra hX
    exact h'.off e' he' w hw' hX (mem_union_right _ (mem_out.mpr ⟨e, he, hw, hX⟩))
  refine ⟨disjoint_left.mpr fun e he he' => ?_, fun e he w hw hX hW => ?_, fun e he e' he' hne w hw hw' => ?_⟩
  · obtain ⟨w, hw, hX⟩ := exists_out (hP he)
    exact hX (h1 e he e he' w hw hw)
  · rcases mem_union.mp he with he | he
    · exact h.off e he w hw hX hW
    · exact h'.off e he w hw hX (mem_union_left _ hW)
  · rcases mem_union.mp he with he | he <;> rcases mem_union.mp he' with he' | he'
    · exact h.apart e he e' he' hne w hw hw'
    · exact h1 e he e' he' w hw hw'
    · exact h1 e' he' e he w hw' hw
    · exact h'.apart e he e' he' hne w hw hw'

theorem flex_zero : D.Flex κ N 0 0 := fun W _ => ⟨∅, empty_subset _, by simp, ⟨by simp, by simp⟩, by simp⟩

/-- **Two flexible requests together.** -/
theorem Flex.add {M M' : Multiset V} {z z' : A} (h : D.Flex κ N M z) (h' : D.Flex κ N M' z') : D.Flex κ N (M + M') (z + z') := by
  intro W hW
  rw [Multiset.card_add] at hW
  obtain ⟨P, h1, h2, h3, h4⟩ := h W (by omega)
  have h5 : #P = M.card := by rw [← h2, Multiset.card_map]; rfl
  have h6 := (card_union_le W (D.out P)).trans (Nat.add_le_add_left (card_out h1) _)
  obtain ⟨P', h1', h2', h3', h4'⟩ := h' (W ∪ D.out P) (by omega)
  obtain ⟨h7, h8⟩ := h3.union h1 h3'
  refine ⟨P ∪ P', union_subset h1 h1', ?_, h8, by rw [sum_union h7, h4, h4']⟩
  rw [← disjUnion_eq_union _ _ h7, disjUnion_val, Multiset.map_add, h2, h2']

theorem flex_sum {ι : Type*} (s : Finset ι) (M : ι → Multiset V) (z : ι → A) (h : ∀ i ∈ s, D.Flex κ N (M i) (z i)) :
    D.Flex κ N (∑ i ∈ s, M i) (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simpa using flex_zero
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- **One more role**: it is enough that many cells of this role leave a flexible request. -/
theorem flex_cons {M : Multiset V} {z : A} {v : V} {S : Finset Cell} (hS : ∀ e ∈ S, e ∈ D.R ∧ D.ρ e = v ∧ D.Flex κ N M (z - κ e))
    (hN : N < #S) : D.Flex κ N (v ::ₘ M) z := by
  intro W hW
  rw [Multiset.card_cons] at hW
  obtain ⟨e, he, h1⟩ := Patch.exists_avoid (A := B.A) (F := S) (own := D.X) (W := W) (fun e he e' he' hne w hw => by
    by_contra hX
    obtain ⟨h2, h3⟩ := mem_inter.mp hw
    exact hne (same_role (hS e he).1 (hS e' he').1 ((hS e he).2.1.trans (hS e' he').2.1.symm) h2 h3 hX)) (by omega)
  obtain ⟨h2, h3, h4⟩ := hS e he
  have h5 : ({e} : Finset Cell) ⊆ D.R := singleton_subset_iff.mpr h2
  have h6 : D.Clean {e} W := ⟨fun e' he' w hw hX hW' => by
    obtain rfl := mem_singleton.mp he'
    exact hX (h1 (mem_inter.mpr ⟨hw, hW'⟩)), fun e' he' e'' he'' hne => by
    rw [mem_singleton.mp he', mem_singleton.mp he''] at hne
    exact (hne rfl).elim⟩
  have h7 := (card_union_le W (D.out {e})).trans (Nat.add_le_add_left (card_out h5) _)
  rw [card_singleton] at h7
  obtain ⟨P, h8, h9, h10, h11⟩ := h4 (W ∪ D.out {e}) (by omega)
  obtain ⟨h12, h13⟩ := h6.union h5 h10
  refine ⟨{e} ∪ P, union_subset h5 h8, ?_, h13, by rw [sum_union h12, h11, sum_singleton]; abel⟩
  rw [← disjUnion_eq_union _ _ h12, disjUnion_val, Multiset.map_add, h9, singleton_val, Multiset.map_singleton, h3,
    Multiset.singleton_add]

/-- A cell which is not rare. -/
theorem flex_single {e : Cell} (hN : N < T) (h : ¬ D.Rare κ T e) : D.Flex κ N {D.ρ e} (κ e) := by
  refine flex_cons (M := 0) (S := D.cls κ (D.ρ e) (κ e)) (fun e' he' => ?_) (hN.trans_le (not_lt.mp h))
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp he'
  exact ⟨h1, h2, by rw [h3, sub_self]; exact flex_zero⟩

/-- **Two rare cells**, if there are many pairs with the same sum. -/
theorem flex_pair {z : A} {v h : V} {S : Finset (Cell × Cell)} (hS : ∀ p ∈ S, p.1 ∈ D.R ∧ p.2 ∈ D.R ∧ D.ρ p.1 = v ∧ D.ρ p.2 = h ∧
    D.Rare κ T p.1 ∧ D.Rare κ T p.2 ∧ κ p.1 + κ p.2 = z ∧ ∀ w ∈ B.A p.1, w ∈ B.A p.2 → w ∈ D.X) (hN : N * (2 * T) < #S) :
    D.Flex κ N (v ::ₘ {h}) z := by
  intro W hW
  have h1 : ∀ w, w ∉ D.X → #{p ∈ S | w ∈ B.A p.1} ≤ T := fun w hX => by
    rcases ({p ∈ S | w ∈ B.A p.1} : Finset _).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨hp, hw⟩ := mem_filter.mp hp
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := hS p hp
    refine le_trans (card_le_card_of_injOn (t := D.cls κ (D.ρ p.2) (κ p.2)) Prod.snd (fun q hq => ?_) fun q hq q' hq' heq => ?_) a6.le
    · obtain ⟨hq, hw'⟩ := mem_filter.mp hq
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := hS q hq
      have h2 := same_role a1 b1 (a3.trans b3.symm) hw hw' hX
      refine mem_filter.mpr ⟨b2, b4.trans a4.symm, ?_⟩
      rw [← a7, h2] at b7
      exact add_left_cancel b7
    · obtain ⟨hq, hw1⟩ := mem_filter.mp hq
      obtain ⟨hq', hw2⟩ := mem_filter.mp hq'
      exact Prod.ext (same_role (hS q hq).1 (hS q' hq').1 ((hS q hq).2.2.1.trans (hS q' hq').2.2.1.symm) hw1 hw2 hX) heq
  have h2 : ∀ w, w ∉ D.X → #{p ∈ S | w ∈ B.A p.2} ≤ T := fun w hX => by
    rcases ({p ∈ S | w ∈ B.A p.2} : Finset _).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨hp, hw⟩ := mem_filter.mp hp
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := hS p hp
    refine le_trans (card_le_card_of_injOn (t := D.cls κ (D.ρ p.1) (κ p.1)) Prod.fst (fun q hq => ?_) fun q hq q' hq' heq => ?_) a5.le
    · obtain ⟨hq, hw'⟩ := mem_filter.mp hq
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := hS q hq
      have h2 := same_role a2 b2 (a4.trans b4.symm) hw hw' hX
      refine mem_filter.mpr ⟨b1, b3.trans a3.symm, ?_⟩
      rw [← a7, h2] at b7
      exact add_right_cancel b7
    · obtain ⟨hq, hw1⟩ := mem_filter.mp hq
      obtain ⟨hq', hw2⟩ := mem_filter.mp hq'
      exact Prod.ext heq (same_role (hS q hq).2.1 (hS q' hq').2.1 ((hS q hq).2.2.2.1.trans (hS q' hq').2.2.2.1.symm) hw1 hw2 hX)
  obtain ⟨p, hp, h3⟩ : ∃ p ∈ S, ∀ w ∈ W, w ∉ D.X → w ∉ B.A p.1 ∧ w ∉ B.A p.2 := by
    by_contra! hc
    have h3 : S ⊆ (W \ D.X).biUnion fun w => {p ∈ S | w ∈ B.A p.1} ∪ {p ∈ S | w ∈ B.A p.2} := fun p hp => by
      obtain ⟨w, hw, hX, h4⟩ := hc p hp
      refine mem_biUnion.mpr ⟨w, mem_sdiff.mpr ⟨hw, hX⟩, mem_union.mpr ?_⟩
      by_cases h5 : w ∈ B.A p.1
      · exact .inl (mem_filter.mpr ⟨hp, h5⟩)
      · exact .inr (mem_filter.mpr ⟨hp, h4 h5⟩)
    have h4 := (card_le_card h3).trans (card_biUnion_le_card_mul _ _ (2 * T) fun w hw => by
      have := h1 w (mem_sdiff.mp hw).2
      have := h2 w (mem_sdiff.mp hw).2
      exact (card_union_le _ _).trans (by omega))
    have h5 : #(W \ D.X) ≤ N := (card_le_card sdiff_subset).trans (by omega)
    have h6 := Nat.mul_le_mul_right (2 * T) h5
    omega
  obtain ⟨a1, a2, a3, a4, -, -, a7, a8⟩ := hS p hp
  have h4 : p.1 ≠ p.2 := fun h => by
    obtain ⟨w, hw, hX⟩ := exists_out a1
    exact hX (a8 w hw (h ▸ hw))
  refine ⟨{p.1, p.2}, ?_, ?_, ⟨fun e he w hw hX hW' => ?_, fun e he e' he' hne w hw hw' => ?_⟩, by rw [sum_pair h4, a7]⟩
  · rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨a1, a2⟩
  · rw [insert_val_of_notMem (by simpa using h4), singleton_val, Multiset.map_cons, Multiset.map_singleton, a3, a4]
  · rw [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact (h3 w hW' hX).1 hw
    · exact (h3 w hW' hX).2 hw
  · rw [mem_insert, mem_singleton] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact (hne rfl).elim
    · exact a8 w hw hw'
    · exact a8 w hw' hw
    · exact (hne rfl).elim

end Roles

end

end Duplex.Initial
