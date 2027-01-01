module

public import SpectralFactors.Nibble.Observable
public import SpectralFactors.Nibble.Local

@[expose] public section

/-! A single application of the local lemma excludes every collision and every large deviation. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

variable {C B L : Type} [Fintype C] [Fintype B] [Fintype L] {d D : ℕ} {a z : ℝ}

namespace Frame

variable (A : Frame C B L d D)

open ArcMarginals

/-- Ordered intersecting pairs with different entries. -/
def conflicts : Finset (B × B) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ ¬ Disjoint (A.cells p.1) (A.cells p.2)

abbrev Event := ↥A.conflicts ⊕ (C ⊕ L)

def vars : A.Event → Finset B
  | .inl p => {p.val.1, p.val.2}
  | .inr j => A.support j

def bad (R : Coins B) (V : Finset C) (a : ℝ) : A.Event → (B → Bool) → Prop
  | .inl p, ω => ω p.val.1 = true ∧ ω p.val.2 = true
  | .inr j, ω => tol d a ≤ |A.score V j ω - R.space.expect (A.score V j)|

lemma pairs_at (q : Scale d D a) (b : B) :
    (univ.filter fun p : ↥A.conflicts => b ∈ A.vars (.inl p)).card ≤ 6 * d := by
  let T := A.touch (A.cells b)
  let s := univ.filter fun p : ↥A.conflicts => b ∈ A.vars (.inl p)
  have hc : T.card ≤ 3 * d := by
    refine (A.touch_size _).trans ?_
    rw [A.triple]
    exact Nat.mul_le_mul_left _ q.sub
  have hs : s.image Subtype.val ⊆
      T.image (fun y => (b,y)) ∪ T.image (fun x => (x,b)) := by
    intro p hp
    obtain ⟨⟨⟨x,y⟩,hp'⟩,hmem,rfl⟩ := mem_image.mp hp
    obtain ⟨c,hx,hy⟩ := not_disjoint_iff.mp (mem_filter.mp hp').2.2
    have hh : b = x ∨ b = y := by simpa [vars] using (mem_filter.mp hmem).2
    rcases hh with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem _ (A.mem_touch.mpr ⟨c,hx,hy⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (A.mem_touch.mpr ⟨c,hy,hx⟩))
  have hi := card_le_card hs
  rw [card_image_of_injective _ Subtype.val_injective] at hi
  exact hi.trans ((card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
    (by omega)))

lemma vars_count (q : Scale d D a) (b : B) :
    (univ.filter fun e => b ∈ A.vars e).card ≤ 21 * d := by
  have hp := A.pairs_at q b
  have ht := A.tests_at_block q b
  rw [card_filter] at hp ht
  rw [card_filter, Fintype.sum_sum_type]
  change _ + (∑ j, if b ∈ A.support j then 1 else 0) ≤ _
  exact (Nat.add_le_add hp ht).trans (by omega)

lemma vars_dep (R : Coins B) (V : Finset C) (a : ℝ) (e : A.Event) :
    R.space.DependsOn (A.bad R V a e) ↑(A.vars e) := by
  intro ω η h
  cases e with
  | inl p =>
    simp only [bad]
    rw [h p.val.1 (by simp [vars]), h p.val.2 (by simp [vars])]
  | inr j =>
    simp only [bad]
    rw [A.score_dep R V j ω η h]

lemma vars_nonempty (q : Scale d D a) (e : A.Event) : (A.vars e).Nonempty := by
  cases e with
  | inl p => exact ⟨p.val.1, mem_insert_self _ _⟩
  | inr j => exact A.support_nonempty q j

lemma bad_prob (q : Scale d D a) (hz : a ≤ z)
    (R : Coins B) (hr : R.rate = rate D a z) (V : Finset C) (e : A.Event) :
    R.space.prob (A.bad R V a e) ≤ ticket a * exp (-(2 * load a * (A.vars e).card)) := by
  cases e with
  | inl p =>
    have hp := (mem_filter.mp p.property).2.1
    refine (R.prob_pair _ _ hp).trans ?_
    rw [hr]
    exact q.pair_rule hz (card_le_two (a := p.val.1) (b := p.val.2))
  | inr j => exact A.score_tails q hz R hr V j

lemma success_mass (q : Scale d D a) (hz : a ≤ z)
    (R : Coins B) (hr : R.rate = rate D a z) (V : Finset C) :
    exp (-(400 * a ^ 116 * A.m)) ≤ R.space.prob (fun ω => ∀ e, ¬ A.bad R V a e ω) := by
  refine le_trans ?_ (local_mass R.space _ A.vars (A.vars_dep R V a)
    (A.vars_nonempty q) (A.vars_count q) q.ticket_nn q.ticket_small q.ticket_load
    (A.bad_prob q hz R hr V))
  change exp _ ≤ exp (-(2 * load a * Fintype.card B))
  rw [A.card_blocks]
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right q.cost_total A.m_nonneg]

lemma success_matching {R : Coins B} {V : Finset C} {ω : B → Bool}
    (hω : ∀ e, ¬ A.bad R V a e ω) : A.Matching (marks ω) := by
  intro b hb b' hb' hne
  by_contra hn
  let p : ↥A.conflicts := ⟨(b,b'), mem_filter.mpr ⟨mem_univ _,hne,hn⟩⟩
  exact hω (.inl p) ⟨mem_marks.mp hb, mem_marks.mp hb'⟩

end Frame

end

end SpectralFactors.Nibble
