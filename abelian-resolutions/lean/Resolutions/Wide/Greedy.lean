module

public import Resolutions.Steps

/-!
# Choice of the columns of the rectangles of the first kind
-/

@[expose] public section

namespace Resolutions.WideP

open Finset
open scoped Classical

variable {κ J X : Type} [Fintype κ] [DecidableEq κ] [DecidableEq J] [Fintype X] [DecidableEq X] [Nonempty X]

/-- The slots which share a row with `k`. -/
def near (i1 i2 : κ → J) (j : J) : Finset κ := univ.filter fun k => i1 k = j ∨ i2 k = j

structure Good (i1 i2 : κ → J) (P : κ → Finset X) (F : Finset (J × X)) (M : ℝ) (Q : Finset κ) (f : κ → X) : Prop where
  mem : ∀ k ∈ Q, f k ∈ P k ∧ (i1 k, f k) ∉ F ∧ (i2 k, f k) ∉ F
  apart : ∀ k ∈ Q, ∀ k' ∈ Q, k ≠ k' → f k = f k' → i1 k ≠ i1 k' ∧ i1 k ≠ i2 k' ∧ i2 k ≠ i1 k' ∧ i2 k ≠ i2 k'
  load : ∀ x, ((Q.filter fun k => f k = x).card : ℝ) ≤ M + 1

theorem greedy (i1 i2 : κ → J) (P : κ → Finset X) (F : Finset (J × X)) (M : ℝ) (M0 : 0 < M)
    (room : ∀ k, (((P k).filter fun x => (i1 k, x) ∈ F).card : ℝ) + ((P k).filter fun x => (i2 k, x) ∈ F).card +
      (near i1 i2 (i1 k)).card + (near i1 i2 (i2 k)).card + Fintype.card κ / M < (P k).card) (Q : Finset κ) :
    ∃ f : κ → X, Good i1 i2 P F M Q f := by
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Classical.arbitrary X, by simp, by simp, fun x => ?_⟩
    simp; linarith
  | insert a Q ha ih =>
    obtain ⟨f, g⟩ := ih
    set full := univ.filter fun x : X => M ≤ ((Q.filter fun k => f k = x).card : ℝ) with hfull
    have cfull : (full.card : ℝ) ≤ Fintype.card κ / M := by
      rw [le_div_iff₀ M0]
      have h1 : (full.card : ℝ) * M ≤ ∑ x ∈ full, ((Q.filter fun k => f k = x).card : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun x hx => (mem_filter.1 hx).2
      have h2 : ∑ x ∈ full, (Q.filter fun k => f k = x).card ≤ Fintype.card κ := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact (card_filter_le _ _).trans (card_le_univ _)
      exact h1.trans (by exact_mod_cast h2)
    set bad := ((P a).filter fun x => (i1 a, x) ∈ F) ∪ ((P a).filter fun x => (i2 a, x) ∈ F) ∪
      (near i1 i2 (i1 a)).image f ∪ (near i1 i2 (i2 a)).image f ∪ full with hbad
    have small : bad.card < (P a).card := by
      have h : bad.card ≤ ((P a).filter fun x => (i1 a, x) ∈ F).card + ((P a).filter fun x => (i2 a, x) ∈ F).card +
          (near i1 i2 (i1 a)).card + (near i1 i2 (i2 a)).card + full.card := by
        have u1 := card_union_le (((P a).filter fun x => (i1 a, x) ∈ F) ∪ ((P a).filter fun x => (i2 a, x) ∈ F) ∪
          (near i1 i2 (i1 a)).image f ∪ (near i1 i2 (i2 a)).image f) full
        have u2 := card_union_le (((P a).filter fun x => (i1 a, x) ∈ F) ∪ ((P a).filter fun x => (i2 a, x) ∈ F) ∪
          (near i1 i2 (i1 a)).image f) ((near i1 i2 (i2 a)).image f)
        have u3 := card_union_le (((P a).filter fun x => (i1 a, x) ∈ F) ∪ ((P a).filter fun x => (i2 a, x) ∈ F))
          ((near i1 i2 (i1 a)).image f)
        have u4 := card_union_le ((P a).filter fun x => (i1 a, x) ∈ F) ((P a).filter fun x => (i2 a, x) ∈ F)
        have v1 := card_image_le (s := near i1 i2 (i1 a)) (f := f)
        have v2 := card_image_le (s := near i1 i2 (i2 a)) (f := f)
        rw [hbad]
        omega
      have h' : (bad.card : ℝ) ≤ ((P a).filter fun x => (i1 a, x) ∈ F).card +
          ((P a).filter fun x => (i2 a, x) ∈ F).card + (near i1 i2 (i1 a)).card + (near i1 i2 (i2 a)).card +
          full.card := by exact_mod_cast h
      have := room a
      exact_mod_cast (show (bad.card : ℝ) < (P a).card by linarith)
    obtain ⟨x, xP, xb⟩ : ∃ x ∈ P a, x ∉ bad := by
      by_contra c
      exact absurd (card_le_card (fun x hx => by_contra fun h => c ⟨x, hx, h⟩ : P a ⊆ bad)) (not_le.2 small)
    simp only [hbad, mem_union, not_or] at xb
    obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := xb
    have old : ∀ k ∈ Q, Function.update f a x k = f k := fun k hk =>
      Function.update_of_ne (show k ≠ a from fun e => ha (e ▸ hk)) _ _
    have new : Function.update f a x a = x := Function.update_self _ _ _
    have sep : ∀ k ∈ Q, x = f k → i1 a ≠ i1 k ∧ i1 a ≠ i2 k ∧ i2 a ≠ i1 k ∧ i2 a ≠ i2 k := by
      intro k _ e
      have n1 : k ∉ near i1 i2 (i1 a) := fun h => b3 (mem_image.2 ⟨k, h, e.symm⟩)
      have n2 : k ∉ near i1 i2 (i2 a) := fun h => b4 (mem_image.2 ⟨k, h, e.symm⟩)
      simp only [near, mem_filter, mem_univ, true_and, not_or] at n1 n2
      exact ⟨Ne.symm n1.1, Ne.symm n1.2, Ne.symm n2.1, Ne.symm n2.2⟩
    refine ⟨Function.update f a x, fun k hk => ?_, fun k hk k' hk' ne e => ?_, fun y => ?_⟩
    · rcases mem_insert.1 hk with rfl | hk
      · rw [new]
        exact ⟨xP, fun h => b1 (mem_filter.2 ⟨xP, h⟩), fun h => b2 (mem_filter.2 ⟨xP, h⟩)⟩
      · rw [old k hk]; exact g.mem k hk
    · rcases mem_insert.1 hk with h | h <;> rcases mem_insert.1 hk' with h' | h'
      · exact absurd (h.trans h'.symm) ne
      · rw [h, new, old k' h'] at e
        rw [h]; exact sep k' h' e
      · rw [h', new, old k h] at e
        rw [h']
        obtain ⟨p, q, r, s⟩ := sep k h e.symm
        exact ⟨p.symm, r.symm, q.symm, s.symm⟩
      · rw [old k h, old k' h'] at e
        exact g.apart k h k' h' ne e
    · rw [filter_insert, new]
      have q : Q.filter (fun k => Function.update f a x k = y) = Q.filter fun k => f k = y :=
        filter_congr fun k hk => by rw [old k hk]
      rw [q]
      split_ifs with e
      · subst e
        have lt : ((Q.filter fun k => f k = x).card : ℝ) < M :=
          not_le.1 fun h => b5 (mem_filter.2 ⟨mem_univ _, h⟩)
        have c : (insert a (Q.filter fun k => f k = x)).card ≤ (Q.filter fun k => f k = x).card + 1 :=
          card_insert_le _ _
        have c' : ((insert a (Q.filter fun k => f k = x)).card : ℝ) ≤ (Q.filter fun k => f k = x).card + 1 := by
          exact_mod_cast c
        linarith
      · exact g.load y

end Resolutions.WideP
