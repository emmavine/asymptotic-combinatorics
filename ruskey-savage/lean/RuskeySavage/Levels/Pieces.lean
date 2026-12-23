module

public import RuskeySavage.Levels.AfterContraction
public import RuskeySavage.Levels.RemainingPieces

@[expose] public section

/-!
# The pieces of a forest

* `exists_pieces`: the pieces of `P` are indexed by a finite type `ι`, with their two places `a x`, `b x`.
* `PcIdx.card_type`, `Wiring.balance`: the numbers of places of each type.

The first contractions, which make these numbers divisible, are in `Levels/Divisibility.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ}

/-! ## Indexing the pieces -/

/-- The pieces of `P`, indexed by `ι`. `sd a b s x` is the place of `x` on the side `s`. -/
structure PcIdx (P : Finset (Sym2 (V n))) {ι : Type} (a b : ι → Place n) : Prop where
  inj : ∀ x y s s', sd a b s x = sd a b s' y → x = y ∧ s = s'
  act : ∀ p, Active P p ↔ ∃ x s, sd a b s x = p
  same : ∀ x, SamePiece P (a x) (b x)

theorem exists_pieces {P : Finset (Sym2 (V n))} (hP : IsLinearForest P) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → Place n), PcIdx P a b := by
  let idx : Place n → ℕ := fun p => Fintype.equivFin (Place n) p
  have hidx : Function.Injective idx := fun p q h =>
    (Fintype.equivFin (Place n)).injective (Fin.val_injective h)
  have hm := fun p (hp : Active P p) => existsUnique_mate hP hp
  let mate : Place n → Place n := fun p => if hp : Active P p then (hm p hp).choose else p
  have hmate : ∀ p, Active P p → SamePiece P p (mate p) := fun p hp => by
    simp only [mate, dif_pos hp]; exact (hm p hp).choose_spec.1
  have huniq : ∀ p q, SamePiece P p q → q = mate p := fun p q h => by
    simp only [mate, dif_pos h.1]; exact (hm p h.1).choose_spec.2 q h
  have hinv : ∀ p, Active P p → mate (mate p) = p := fun p hp => (huniq _ _ (hmate p hp).symm).symm
  let ι := {p : Place n // Active P p ∧ idx p < idx (mate p)}
  let a : ι → Place n := fun x => x.1
  let b : ι → Place n := fun x => mate x.1
  have hab : ∀ x y : ι, a x ≠ b y := by
    intro x y h
    have h1 : x.1 = mate y.1 := h
    have h2 : mate x.1 = y.1 := by rw [h1]; exact hinv _ y.2.1
    have h3 := x.2.2
    have h4 := y.2.2
    rw [h2] at h3
    rw [← h1] at h4
    omega
  refine ⟨ι, inferInstance, a, b, ⟨fun x y s s' h => ?_, fun p => ⟨fun hp => ?_, ?_⟩, fun x => hmate _ x.2.1⟩⟩
  · cases s <;> cases s'
    · exact ⟨Subtype.ext h, rfl⟩
    · exact absurd h (hab x y)
    · exact absurd h.symm (hab y x)
    · refine ⟨Subtype.ext ?_, rfl⟩
      have h1 : mate x.1 = mate y.1 := h
      rw [← hinv _ x.2.1, h1, hinv _ y.2.1]
  · have hq := hmate p hp
    have hne : idx p ≠ idx (mate p) := fun h => hq.2.2.1 (hidx h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨p, hp, h⟩, false, rfl⟩
    · refine ⟨⟨mate p, hq.2.1, by rw [hinv p hp]; exact h⟩, true, ?_⟩
      exact hinv p hp
  · rintro ⟨x, s, rfl⟩
    cases s
    · exact x.2.1
    · exact (hmate _ x.2.1).2.1

section Idx

variable {P : Finset (Sym2 (V n))} {ι : Type} [Fintype ι] {a b : ι → Place n} (hI : PcIdx P a b)
include hI

lemma PcIdx.active (x : ι) (s : Bool) : Active P (sd a b s x) := (hI.act _).2 ⟨x, s, rfl⟩

lemma PcIdx.samePiece (x : ι) (s : Bool) : SamePiece P (sd a b s x) (sd a b (!s) x) := by
  cases s
  · exact hI.same x
  · exact (hI.same x).symm

/-- Two places of the same piece have the same index. -/
lemma PcIdx.eq_of_same (hP : IsLinearForest P) {x y : ι} {s s' : Bool}
    (h : SamePiece P (sd a b s x) (sd a b s' y)) : x = y := by
  have h1 := (existsUnique_mate hP h.1).unique h (hI.samePiece x s)
  exact (hI.inj _ _ _ _ h1).1.symm

/-- Sums over the active places. -/
lemma PcIdx.sum_places {A : Type} [AddCommMonoid A] (F : Place n → A) :
    ∑ p ∈ univ.filter (fun p => Active P p), F p = ∑ x, (F (a x) + F (b x)) := by
  have h1 : (univ.filter fun p => Active P p) = (univ : Finset (ι × Bool)).image fun q => sd a b q.2 q.1 := by
    ext p
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨x, s, h⟩ := (hI.act p).1 h
      exact ⟨(x, s), mem_univ _, h⟩
    · rintro ⟨q, -, rfl⟩; exact ⟨mem_univ _, hI.active _ _⟩
  rw [h1, sum_image fun q _ q' _ h => Prod.ext (hI.inj _ _ _ _ h).1 (hI.inj _ _ _ _ h).2,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool, add_comm]; rfl

/-- Number of active places of a type. -/
lemma PcIdx.card_type (o : Option (Fin n)) (t : Bool × Bool) :
    (univ.filter fun p : Place n => Active P p ∧ ptype o p = t).card =
      (univ.filter fun x => ptype o (a x) = t).card + (univ.filter fun x => ptype o (b x) = t).card := by
  have h1 := hI.sum_places fun p => if ptype o p = t then 1 else 0
  rw [← sum_filter, filter_filter, sum_add_distrib, ← card_filter, ← card_filter, sum_const, smul_eq_mul,
    mul_one] at h1
  exact h1

end Idx

/-! ## Balance of the parities in a region -/

section Balance

variable {a B t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {P : Finset (Sym2 (V n))}
  {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool} {A : V n → Finset (V n)}

/-- Along a link the region is kept and the parity changes. -/
lemma Wiring.ptype_eq (hW : Wiring a B t₁ t₄ M o P W Prot priv A) {p q : Place n} (h : W s(p, q) ≠ 0) :
    ptype o q = ((ptype o p).1, !(ptype o p).2) := by
  refine Prod.ext (Wiring.reg_eq hW h).symm ?_
  show decide (IsEvenV q.1) = !decide (IsEvenV p.1)
  have h3 := CubeParity.even_of_adj (mem_freeE.1 (freeHor_free (hW.link _ _ h).2.2.1)).1
  rw [decide_eq_decide.2 h3, decide_not]

/-- **(F1)**: as many even places as odd places in each region. -/
lemma Wiring.balance (hW : Wiring a B t₁ t₄ M o P W Prot priv A) (j : Bool) :
    (univ.filter fun p : Place n => Active P p ∧ ptype o p = (j, true)).card =
      (univ.filter fun p : Place n => Active P p ∧ ptype o p = (j, false)).card := by
  -- the mass of the links, counted from both sides
  have key : ∀ e : Bool, ((univ.filter fun p : Place n => Active P p ∧ ptype o p = (j, e)).card : ℝ) =
      ∑ p : Place n, ∑ q : Place n, if ptype o p = (j, e) then W s(p, q) else 0 := by
    intro e
    rw [card_filter]; push_cast
    refine sum_congr rfl fun p _ => ?_
    by_cases ht : ptype o p = (j, e)
    · simp only [if_pos ht]
      by_cases hp : Active P p
      · rw [if_pos ⟨hp, ht⟩]; exact (hW.deg_one p hp).symm
      · rw [if_neg fun h => hp h.1]
        exact (sum_eq_zero fun q _ => by by_contra h0; exact hp (hW.link _ _ h0).1).symm
    · rw [if_neg fun h => ht h.2]; simp only [if_neg ht, sum_const_zero]
  have h1 : ((univ.filter fun p : Place n => Active P p ∧ ptype o p = (j, true)).card : ℝ) =
      (univ.filter fun p : Place n => Active P p ∧ ptype o p = (j, false)).card := by
    rw [key, key, sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases h0 : W s(q, p) = 0
    · rw [h0, show W s(p, q) = 0 by rw [Sym2.eq_swap]; exact h0]; simp
    · have h2 := Wiring.ptype_eq hW h0
      rw [show s(p, q) = s(q, p) from Sym2.eq_swap]
      refine if_congr ?_ rfl rfl
      rw [h2]
      constructor
      · intro h; rw [h]; rfl
      · intro h
        have h3 := congrArg Prod.fst h
        have h4 := congrArg Prod.snd h
        exact Prod.ext h3 (by revert h4; simp only; cases (ptype o q).2 <;> simp)
  exact_mod_cast h1

end Balance

end Combined.Lev
