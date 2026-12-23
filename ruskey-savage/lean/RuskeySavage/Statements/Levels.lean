module

public import RuskeySavage.Statements.PreparedForest
public import RuskeySavage.Merging.Exchanges

@[expose] public section

/-!
# Statements: levels, and the single cycle

The pieces are indexed by a finite type `ι`. `inn x` and `out x` are the entry and exit places of the piece
`x`, `lev x` its level in `ZMod k`. `Lk` is the set of allowed links: the squares are made of these links.
`W` is the union of the bistochastic weights of the sectors: a place belongs to one sector only (for `k ≥ 3`),
so a single weight is enough.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- The pieces of the forest `P`, oriented and indexed by `ι`. -/
structure PieceSystem (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (P : Finset (Sym2 (V n)))
    (Lk : Finset (Sym2 (Place n))) {ι : Type} (inn out : ι → Place n) : Prop where
  sub : M ⊆ P
  le : P ⊆ M ∪ freeE M
  forest : IsLinearForest P
  inn_inj : Function.Injective inn
  out_inj : Function.Injective out
  inn_ne_out : ∀ x y, inn x ≠ out y
  active : ∀ p, Active P p ↔ (∃ x, inn x = p) ∨ ∃ x, out x = p
  same : ∀ x, SamePiece P (inn x) (out x)
  /-- a link joins two active places of different pieces, along a horizontal free edge -/
  link : ∀ p q, s(p, q) ∈ Lk →
    Active P p ∧ Active P q ∧ s(p.1, q.1) ∈ freeHor M o ∧ ¬ SamePiece P p q

/-- Role of a place: `(true, i)` = exit at level `i`, `(false, i)` = entry at level `i`. -/
def HasRole {ι : Type} {k : ℕ} (inn out : ι → Place n) (lev : ι → ZMod k) (p : Place n)
    (ρ : Bool × ZMod k) : Prop :=
  ∃ x, lev x = ρ.2 ∧ p = if ρ.1 then out x else inn x

/-- A square of links `p, q₁, q₃, q₂`: distinct positions and pieces. `q₁, q₂` are the neighbours of `p`, `q₃`
is the opposite place. -/
def IsSquare (P : Finset (Sym2 (V n))) (Lk : Finset (Sym2 (Place n))) (p q₁ q₂ q₃ : Place n) :
    Prop :=
  s(p, q₁) ∈ Lk ∧ s(p, q₂) ∈ Lk ∧ s(q₁, q₃) ∈ Lk ∧ s(q₂, q₃) ∈ Lk ∧
    p.1 ≠ q₃.1 ∧ q₁.1 ≠ q₂.1 ∧ ¬ SamePiece P p q₃ ∧ ¬ SamePiece P q₁ q₂

/-- Places of the sector `(i, t)`: exits of type `t` at level `i`, entries of type `t̄` at level `i + 1`. -/
def InSector {ι : Type} {k : ℕ} (o : Option (Fin n)) (inn out : ι → Place n) (lev : ι → ZMod k)
    (i : ZMod k) (t : Bool × Bool) (p : Place n) : Prop :=
  (∃ x, lev x = i ∧ p = out x ∧ ptype o p = t) ∨
    ∃ x, lev x = i + 1 ∧ p = inn x ∧ ptype o p = (t.1, !t.2)

open Classical in
/-- **Conclusion of the levels theorem**: `l` is the number of places per level, role and parity. A concrete
realization is in `Tests/Realize/Levels.lean`. -/
structure LevelData (a B C : ℝ) (k : ℕ) (M : Finset (Sym2 (V n))) (o : Option (Fin n))
    (P : Finset (Sym2 (V n))) (Lk : Finset (Sym2 (Place n))) {ι : Type} [Fintype ι]
    (inn out : ι → Place n) (lev : ι → ZMod k) (W : Sym2 (Place n) → ℝ) (l : ℕ) : Prop where
  pieces : PieceSystem M o P Lk inn out
  /-- (i) -/
  l_low : (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ l
  l_high : l ≤ 2 ^ n
  count_inn : ∀ i e, (univ.filter fun x => lev x = i ∧ (ptype o (inn x)).2 = e).card = l
  count_out : ∀ i e, (univ.filter fun x => lev x = i ∧ (ptype o (out x)).2 = e).card = l
  count_type : ∀ i e, ∀ j j' : Bool, (o = none → j = false ∧ j' = false) →
    (l : ℝ) * (n : ℝ) ^ (-C) ≤ (univ.filter fun x => lev x = i ∧ ptype o (inn x) = (j, e) ∧
      ptype o (out x) = (j', !e)).card
  /-- (ii) -/
  nonneg : ∀ e, 0 ≤ W e
  supp : ∀ p q, W s(p, q) ≠ 0 → s(p, q) ∈ Lk ∧
    ∃ x y, lev y = lev x + 1 ∧ s(p, q) = s(out x, inn y)
  deg_one : ∀ p, Active P p → wdeg W p = 1
  max_le : ∀ e, W e ≤ (n : ℝ) ^ (-a)
  gap : ∀ i t, HasGap (restrictTo W (univ.filter fun p => InSector o inn out lev i t p))
    ((n : ℝ) ^ (-B))
  /-- (iii): one square per place and per prescription of the roles of the three other places -/
  squares : ∀ p, Active P p → ∀ ρ₁ ρ₂ ρ₃ : Bool × ZMod k, ∃ q₁ q₂ q₃ : Place n,
    IsSquare P Lk p q₁ q₂ q₃ ∧ HasRole inn out lev q₁ ρ₁ ∧ HasRole inn out lev q₂ ρ₂ ∧
      HasRole inn out lev q₃ ρ₃

/-- **The levels theorem.** The exponents `a', B', C'` are chosen before `k`; only the threshold on `n` depends
on `k`. The contractions are the edges of `P' \ P`. -/
def StepLevels : Prop :=
  ∀ a B C : ℝ, 0 < a → ∃ a' B' C' : ℝ, 0 < a' ∧ 1 ≤ B' ∧ 1 ≤ C' ∧ ∀ k : ℕ, 3 ≤ k → ∃ n₀ : ℕ,
    ∀ n ≥ n₀, ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (P : Finset (Sym2 (V n))),
      IsMaximalMatchingOf (Q n) M → InCase M o → FinalData a B C M o P →
      ∃ (P' : Finset (Sym2 (V n))) (Lk : Finset (Sym2 (Place n))) (ι : Type) (_ : Fintype ι)
        (inn out : ι → Place n) (lev : ι → ZMod k) (W : Sym2 (Place n) → ℝ) (l : ℕ),
        P ⊆ P' ∧ LevelData a' B' C' k M o P' Lk inn out lev W l

/-! ## Single cycle, without orientation

The exchanges join two exits and two entries: the orientation of the pieces is no longer used once
the landmark theorem has been applied, and it cannot be kept. -/

/-- The place that carries an end: `(x, true)` is the exit of the piece `x`, `(x, false)` its entry. -/
def plc {ι : Type} (inn out : ι → Place n) (e : ι × Bool) : Place n :=
  if e.2 then out e.1 else inn e.1

/-- The other end of the same piece. -/
def twin {ι : Type} (e : ι × Bool) : ι × Bool := (e.1, !e.2)

/-- **Existence of a single cycle**: for `k` large in terms of `a, B, C`, the pieces can be joined by allowed
links into a single cycle. `g` sends each end to the end it is linked to: it is an involution without fixed
point, and together with `twin` it forms a single cycle. -/
def StepOneCycle : Prop :=
  ∀ a B C : ℝ, 0 < a → 1 ≤ B → 1 ≤ C → ∃ k : ℕ, 3 ≤ k ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (P : Finset (Sym2 (V n)))
      (Lk : Finset (Sym2 (Place n))) (ι : Type) (_ : Fintype ι) (inn out : ι → Place n)
      (lev : ι → ZMod k) (W : Sym2 (Place n) → ℝ) (l : ℕ),
      LevelData a B C k M o P Lk inn out lev W l →
      ∃ g : ι × Bool → ι × Bool, IsMate g ∧ OneCyc twin g ∧
        ∀ e, s(plc inn out e, plc inn out (g e)) ∈ Lk

/-! ## Checks -/

lemma twin_mate {ι : Type} : IsMate (twin (ι := ι)) :=
  ⟨fun x => by simp [twin], fun x h => by
    have := congrArg Prod.snd h; simp [twin] at this⟩

lemma PieceSystem.plc_inj {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {P : Finset (Sym2 (V n))}
    {Lk : Finset (Sym2 (Place n))} {ι : Type} {inn out : ι → Place n}
    (hS : PieceSystem M o P Lk inn out) : Function.Injective (plc inn out) := by
  rintro ⟨x, c⟩ ⟨y, d⟩ h
  cases c <;> cases d <;> simp only [plc, if_true, Bool.false_eq_true, if_false] at h
  · rw [hS.inn_inj h]
  · exact absurd h (hS.inn_ne_out _ _)
  · exact absurd h.symm (hS.inn_ne_out _ _)
  · rw [hS.out_inj h]

/-- Two linked places are at positions of opposite parities. -/
lemma PieceSystem.sgn_of_link {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} {inn out : ι → Place n}
    (hS : PieceSystem M o P Lk inn out) {p q : Place n} (h : s(p, q) ∈ Lk) :
    sgn p.1 = -sgn q.1 := by
  classical
  have h2 : s(p.1, q.1) ∈ freeE M := by
    have := (hS.link _ _ h).2.2.1
    unfold freeHor at this
    exact (mem_filter.1 this).1
  exact sgn_adj (show (Q n).Adj _ _ from (mem_freeE.1 h2).1)

end Combined
