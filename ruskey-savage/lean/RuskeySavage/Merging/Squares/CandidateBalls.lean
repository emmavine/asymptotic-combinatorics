module

public import RuskeySavage.Merging.Squares.PieceWalk

@[expose] public section

/-!
# Candidate squares and balls of the graph of the pieces

`exists_candA`, `exists_candZ`: every piece is the first source, resp. the first target, of a candidate square
(from the levels theorem (iii)). `ball_card`: a ball of radius `r` has at most `(4n + 5)^r` pieces.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined
open Classical

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ} {l : ℕ}

section Level

variable (hD : LevelData a B C k M o P Lk inn out lev W l)
include hD

/-- The four links of a square on pieces with the right roles give a candidate. -/
lemma cand_of {s₁ t₁ s₂ t₂ : ι} (h1 : s(out s₁, inn t₁) ∈ Lk) (h2 : s(out s₂, inn t₂) ∈ Lk)
    (h3 : s(out s₁, out s₂) ∈ Lk) (h4 : s(inn t₁, inn t₂) ∈ Lk) (n1 : s₁ ≠ t₂) (n2 : s₂ ≠ t₁)
    (l1 : lev s₂ = lev s₁) (l2 : lev t₁ = lev s₁ + 1) (l3 : lev t₂ = lev s₁ + 1) :
    IsCand Lk inn out lev ⟨s₁, t₁, s₂, t₂⟩ := by
  have hS := hD.pieces
  have hne : ∀ {p q : Place n}, s(p, q) ∈ Lk → p ≠ q := fun h e => (link_adj hD h).ne (congrArg Prod.fst e)
  have m1 : s₁ ≠ t₁ := by
    rintro rfl
    obtain ⟨a1, a2, a3, a4⟩ := hS.same s₁
    exact (hS.link _ _ h1).2.2.2 ⟨a2, a1, a3.symm, a4.symm⟩
  have m2 : s₂ ≠ t₂ := by
    rintro rfl
    obtain ⟨a1, a2, a3, a4⟩ := hS.same s₂
    exact (hS.link _ _ h2).2.2.2 ⟨a2, a1, a3.symm, a4.symm⟩
  have m3 : s₁ ≠ s₂ := fun e => hne h3 (congrArg out e)
  have m4 : t₁ ≠ t₂ := fun e => hne h4 (congrArg inn e)
  refine ⟨?_, l1, l2, l3, h1, h2, h3, h4⟩
  show ({s₁, t₁, s₂, t₂} : Finset ι).card = 4
  rw [card_insert_of_notMem (by simp [m1, m3, n1]), card_insert_of_notMem (by simp [n2.symm, m4]),
    card_insert_of_notMem (by simp [m2]), card_singleton]

theorem exists_candA (u : ι) : ∃ q : SkelSquare ι, IsCand Lk inn out lev q ∧ q.s₁ = u := by
  obtain ⟨q₁, q₂, q₃, ⟨h1, h2, h3, h4, -, -, h7, h8⟩, ⟨t₁, l1, e1⟩, ⟨s₂, l2, e2⟩, ⟨t₂, l3, e3⟩⟩ :=
    hD.squares (out u) (hD.pieces.same u).2.1 (false, lev u + 1) (true, lev u) (false, lev u + 1)
  simp only [Bool.false_eq_true, if_false, if_true] at e1 e2 e3 l1 l2 l3
  subst e1 e2 e3
  refine ⟨⟨u, t₁, s₂, t₂⟩, cand_of hD h1 h4 h2 h3 ?_ ?_ l2 l1 l3, rfl⟩
  · rintro rfl
    obtain ⟨a1, a2, a3, a4⟩ := hD.pieces.same u
    exact h7 ⟨a2, a1, a3.symm, a4.symm⟩
  · rintro rfl
    exact h8 (hD.pieces.same s₂)

theorem exists_candZ (v : ι) : ∃ q : SkelSquare ι, IsCand Lk inn out lev q ∧ q.t₁ = v := by
  obtain ⟨q₁, q₂, q₃, ⟨h1, h2, h3, h4, -, -, h7, h8⟩, ⟨s₁, l1, e1⟩, ⟨t₂, l2, e2⟩, ⟨s₂, l3, e3⟩⟩ :=
    hD.squares (inn v) (hD.pieces.same v).1 (true, lev v - 1) (false, lev v) (true, lev v - 1)
  simp only [Bool.false_eq_true, if_false, if_true] at e1 e2 e3 l1 l2 l3
  subst e1 e2 e3
  refine ⟨⟨s₁, v, s₂, t₂⟩, cand_of hD ?_ ?_ h3 h2 ?_ ?_ (l3.trans l1.symm) (by rw [l1]; ring)
    (by rw [l1, l2]; ring), rfl⟩
  · rw [Sym2.eq_swap]; exact h1
  · rw [Sym2.eq_swap]; exact h4
  · rintro rfl
    obtain ⟨a1, a2, a3, a4⟩ := hD.pieces.same s₁
    exact h8 ⟨a2, a1, a3.symm, a4.symm⟩
  · rintro rfl
    exact h7 (hD.pieces.same s₂)

/-- Two pieces of a candidate square are at distance at most two. -/
lemma cand_near {q : SkelSquare ι} (h : IsCand Lk inn out lev q) {x y : ι} (hx : x ∈ q.pieces)
    (hy : y ∈ q.pieces) : Near inn out 2 x y := by
  have e : ∀ {x y : ι} {p r : Place n}, (p = inn x ∨ p = out x) → (r = inn y ∨ r = out y) → s(p, r) ∈ Lk →
      Near inn out 1 x y := fun {x y p r} hp hr h => by
    rcases near_of_link hD.pieces hp hr (link_adj hD h) with rfl | h1
    · exact near_refl _ _
    · exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil, by simp⟩
  have a1 : Near inn out 1 q.s₁ q.t₁ := e (Or.inr rfl) (Or.inl rfl) h.side₁
  have a2 : Near inn out 1 q.s₂ q.t₂ := e (Or.inr rfl) (Or.inl rfl) h.side₂
  have a3 : Near inn out 1 q.s₁ q.s₂ := e (Or.inr rfl) (Or.inr rfl) h.outs
  have a4 : Near inn out 1 q.t₁ q.t₂ := e (Or.inl rfl) (Or.inl rfl) h.inns
  have up : ∀ {x y : ι}, Near inn out 1 x y → Near inn out 2 x y := near_mono (by norm_num)
  simp only [SkelSquare.pieces, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact near_refl _ _
  · exact up a1
  · exact up a3
  · exact near_trans a1 a4
  · exact up (near_symm a1)
  · exact near_refl _ _
  · exact near_trans (near_symm a1) a3
  · exact up a4
  · exact up (near_symm a3)
  · exact near_trans (near_symm a3) a1
  · exact near_refl _ _
  · exact up a2
  · exact near_symm (near_trans a1 a4)
  · exact up (near_symm a4)
  · exact up (near_symm a2)
  · exact near_refl _ _

end Level

/-! ## Balls -/

lemma dist_le_one {x y : V n} (h : hammingDist x y ≤ 1) : y = x ∨ ∃ j, y = fl j x := by
  rcases Nat.lt_or_ge (hammingDist x y) 1 with h0 | h0
  · exact Or.inl (hammingDist_eq_zero.1 (by omega)).symm
  · right
    have h1 : (univ.filter fun i => x i ≠ y i).card = 1 := le_antisymm h h0
    obtain ⟨j, hj⟩ := card_eq_one.1 h1
    refine ⟨j, funext fun i => ?_⟩
    have h2 : x i ≠ y i ↔ i = j := by
      rw [← mem_singleton, ← hj, mem_filter]; simp
    by_cases hi : i = j
    · subst hi
      have h3 := h2.2 rfl
      show y i = RuskeySavage.flip i x i
      rw [flip_apply_self]
      revert h3; cases x i <;> cases y i <;> simp
    · have h3 : x i = y i := by by_contra h4; exact hi (h2.1 h4)
      show y i = RuskeySavage.flip j x i
      rw [flip_apply_ne hi, h3]

section Balls

variable (hi : Function.Injective inn) (ho : Function.Injective out)
include hi ho

/-- Pieces with a place at distance at most one from a given position. -/
lemma pieces_near (x : V n) : (univ.filter fun y : ι => ∃ q : Place n, (q = inn y ∨ q = out y) ∧
    hammingDist x q.1 ≤ 1).card ≤ 4 * n + 4 := by
  -- pieces at a given position
  have h1 : ∀ z : V n, (univ.filter fun y : ι => (inn y).1 = z ∨ (out y).1 = z).card ≤ 4 := fun z => by
    rw [filter_or]
    exact (card_union_le _ _).trans (add_le_add (mult_two hi z) (mult_two ho z))
  have h2 : (univ.filter fun y : ι => ∃ q : Place n, (q = inn y ∨ q = out y) ∧ hammingDist x q.1 ≤ 1) ⊆
      (univ.filter fun y : ι => (inn y).1 = x ∨ (out y).1 = x) ∪
        (univ : Finset (Fin n)).biUnion fun j => univ.filter fun y : ι => (inn y).1 = fl j x ∨
          (out y).1 = fl j x := by
    intro y hy
    obtain ⟨q, hq, hd⟩ := (mem_filter.1 hy).2
    rw [mem_union, mem_biUnion]
    rcases dist_le_one hd with h | ⟨j, h⟩
    · left
      refine mem_filter.2 ⟨mem_univ y, ?_⟩
      rcases hq with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    · right
      refine ⟨j, mem_univ j, mem_filter.2 ⟨mem_univ y, ?_⟩⟩
      rcases hq with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
  refine (card_le_card h2).trans ((card_union_le _ _).trans ?_)
  have h3 : ((univ : Finset (Fin n)).biUnion fun j => univ.filter fun y : ι => (inn y).1 = fl j x ∨
      (out y).1 = fl j x).card ≤ n * 4 := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 4 fun j _ => h1 _).trans ?_)
    simp
  have := h1 x
  omega

/-- Neighbours of a piece. -/
lemma nbr_card (x : ι) : (univ.filter fun y => y = x ∨ (pieceGraph inn out).Adj x y).card ≤ 8 * n + 9 := by
  have h1 : (univ.filter fun y => y = x ∨ (pieceGraph inn out).Adj x y) ⊆ {x} ∪
      ((univ.filter fun y : ι => ∃ q : Place n, (q = inn y ∨ q = out y) ∧ hammingDist (inn x).1 q.1 ≤ 1) ∪
        univ.filter fun y : ι => ∃ q : Place n, (q = inn y ∨ q = out y) ∧ hammingDist (out x).1 q.1 ≤ 1) := by
    intro y hy
    rw [mem_union, mem_union, mem_singleton]
    rcases (mem_filter.1 hy).2 with h | ⟨-, p, q, hp, hq, hd⟩
    · exact Or.inl h
    · right
      rcases hp with rfl | rfl
      · exact Or.inl (mem_filter.2 ⟨mem_univ y, q, hq, hd⟩)
      · exact Or.inr (mem_filter.2 ⟨mem_univ y, q, hq, hd⟩)
  have h2 := card_le_card h1
  have h3 := card_union_le {x}
    ((univ.filter fun y : ι => ∃ q : Place n, (q = inn y ∨ q = out y) ∧ hammingDist (inn x).1 q.1 ≤ 1) ∪
        univ.filter fun y : ι => ∃ q : Place n, (q = inn y ∨ q = out y) ∧ hammingDist (out x).1 q.1 ≤ 1)
  have h4 := card_union_le
    (univ.filter fun y : ι => ∃ q : Place n, (q = inn y ∨ q = out y) ∧ hammingDist (inn x).1 q.1 ≤ 1)
    (univ.filter fun y : ι => ∃ q : Place n, (q = inn y ∨ q = out y) ∧ hammingDist (out x).1 q.1 ≤ 1)
  have h5 := pieces_near hi ho (inn x).1
  have h6 := pieces_near hi ho (out x).1
  rw [card_singleton] at h3
  omega

/-- **Size of the balls.** -/
theorem ball_card (r : ℕ) (x : ι) : (univ.filter fun y => Near inn out r x y).card ≤ (8 * n + 9) ^ r := by
  induction r generalizing x with
  | zero =>
    rw [pow_zero]
    refine card_le_one.2 fun y hy z hz => ?_
    have h : ∀ y, Near inn out 0 x y → y = x := fun y ⟨w, hw⟩ =>
      (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hw)).symm
    rw [h y (mem_filter.1 hy).2, h z (mem_filter.1 hz).2]
  | succ r ih =>
    have h1 : (univ.filter fun y => Near inn out (r + 1) x y) ⊆
        (univ.filter fun y => y = x ∨ (pieceGraph inn out).Adj x y).biUnion fun z =>
          univ.filter fun y => Near inn out r z y := by
      intro y hy
      obtain ⟨w, hw⟩ := (mem_filter.1 hy).2
      rw [mem_biUnion]
      cases w with
      | nil => exact ⟨x, mem_filter.2 ⟨mem_univ x, Or.inl rfl⟩, mem_filter.2 ⟨mem_univ _, near_refl _ _⟩⟩
      | @cons _ z _ h w =>
        refine ⟨z, mem_filter.2 ⟨mem_univ z, Or.inr h⟩, mem_filter.2 ⟨mem_univ _, w, ?_⟩⟩
        rw [SimpleGraph.Walk.length_cons] at hw; omega
    refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun z _ => ih z).trans ?_))
    rw [smul_eq_mul, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (nbr_card hi ho x)

end Balls

end Combined.Skel
