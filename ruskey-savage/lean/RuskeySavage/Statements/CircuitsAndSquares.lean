module

public import RuskeySavage.Statements.Landmarks

@[expose] public section

/-!
# Statements: removal, two targets, circuits, distant squares, disjoint connections

The statements used to join the paths into one cycle:

* `ToolRemoval`: the removal proposition;
* `StepMix`: the two-target lemma;
* `Circuit`: circuits on the rows of a bistochastic matrix (the circuit theorem is stated in `Statements/Circuits`);
* `StepCandidates`: the lemma on distant squares;
* `StepPaths`: the lemma on disjoint connections.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

/-! ## Dispersed removals -/

/-- **The removal proposition**. Places `α` above the cube, at most two per position. We remove the
places of `S` (as many of each parity) and the links of `E₁ ∪ E₂`: `E₁` is counted locally (at most `c₀`
touched places at distance `H₀`), `E₂` has at most `n^{C₅}` links, at most `c₀` per place. The radius `H₀` is
counted in the graph of the links of `Y` and does not depend on `c₀`. -/
def ToolRemoval : Prop :=
  ∀ a B C₅ : ℝ, 0 < a → 0 < B → 0 ≤ C₅ → ∃ H₀ : ℕ, ∀ c₀ : ℝ, 1 ≤ c₀ →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (pos : α → V n) (E : Finset (Sym2 α))
      (Y : Sym2 α → ℝ) (S : Finset α) (E₁ E₂ : Finset (Sym2 α)),
      (∀ x, (univ.filter fun p => pos p = x).card ≤ 2) →
      (∀ p q, s(p, q) ∈ E → (Q n).Adj (pos p) (pos q)) → IsWeight E Y → (∀ p, wdeg Y p = 1) →
      (∀ e, Y e ≤ (n : ℝ) ^ (-a)) → HasGap Y ((n : ℝ) ^ (-B)) →
      ∑ p ∈ S, sgn (pos p) = 0 →
      (∀ p, (Nat.card {q // (q ∈ S ∨ ∃ e ∈ E₁, q ∈ e) ∧
        ∃ w : (edgeGraph (wsupp Y)).Walk p q, w.length ≤ H₀} : ℝ) ≤ c₀) →
      ((E₂.card : ℝ) ≤ (n : ℝ) ^ C₅) → (∀ p, (deg E₂ p : ℝ) ≤ c₀) →
      ∃ Y' : Sym2 α → ℝ, (∀ e, 0 ≤ Y' e) ∧
        (∀ e, Y' e ≠ 0 ↔ Y e ≠ 0 ∧ e ∉ E₁ ∪ E₂ ∧ ∀ p ∈ e, p ∉ S) ∧
        (∀ p, p ∉ S → wdeg Y' p = 1) ∧ (∀ e, Y' e ≠ 0 → |Y' e - Y e| ≤ ε n * Y e) ∧
        ∀ g₀ : ℝ, 0 ≤ g₀ → HasGap Y g₀ → HasGap Y' ((1 - ε n) * g₀)

/-! ## A choice between two ends -/

/-- Entry `(x, y)` of the power `P^j`. -/
def powM {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ι → ℝ) (j : ℕ) (x y : ι) : ℝ :=
  iterP P j (indS {y}) x

open Classical in
/-- **The two-target lemma.** `B_m = B + C + 2`. `Typ` is the set of typical pieces. -/
def StepMix : Prop :=
  ∀ (a B C : ℝ) (k : ℕ), 0 < a → 1 ≤ B → 1 ≤ C → 3 ≤ k → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (P : Finset (Sym2 (V n)))
      (Lk : Finset (Sym2 (Place n))) (ι : Type) (_ : Fintype ι) (inn out : ι → Place n)
      (lev : ι → ZMod k) (W : Sym2 (Place n) → ℝ) (l : ℕ),
      LevelData a B C k M o P Lk inn out lev W l →
      ∃ (T : ℕ) (Typ : Finset ι), 1 ≤ T ∧ (T : ℝ) ≤ (n : ℝ) ^ (B + C + 26) ∧
        ((univ \ Typ).card : ℝ) ≤ 2 * l * (n : ℝ) ^ (-16 : ℝ) ∧
        (∀ s ≥ T, ∀ x y, powM (passM inn out W) s x y ≤ 2 / l) ∧
        ∀ b, 2 * T ≤ b → b < 2 * T + k →
          (∀ x, ∀ y ∈ Typ, ∀ y' ∈ Typ, lev y = lev x + b → lev y' = lev x + b →
            (ptype o (out y)).2 ≠ (ptype o (out y')).2 →
            1 / (4 * l) ≤ powM (passM inn out W) b x y ∨
              1 / (4 * l) ≤ powM (passM inn out W) b x y') ∧
          ∀ y, ∀ x ∈ Typ, ∀ x' ∈ Typ, lev y = lev x + b → lev y = lev x' + b →
            (ptype o (inn x)).2 ≠ (ptype o (inn x')).2 →
            1 / (4 * l) ≤ powM (passM inn out W) b x y ∨
              1 / (4 * l) ≤ powM (passM inn out W) b x' y

/-! ## Reversible circuits -/

/-- A circuit on the rows `ρ`: a cyclic permutation with its support, or a loop at one row. `σ u` is the row that
follows `u`. -/
structure Circuit (ρ : Type) [DecidableEq ρ] [Fintype ρ] where
  σ : Equiv.Perm ρ
  rows : Finset ρ
  valid : (σ.IsCycle ∧ rows = σ.support) ∨ (σ = 1 ∧ ∃ u, rows = {u})

/-- Reversed circuit. -/
def Circuit.rev {ρ : Type} [DecidableEq ρ] [Fintype ρ] (c : Circuit ρ) : Circuit ρ where
  σ := c.σ⁻¹
  rows := c.rows
  valid := by
    rcases c.valid with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.inv, by rw [h2, Equiv.Perm.support_inv]⟩
    · exact Or.inr ⟨by rw [h1, inv_one], h2⟩

/-- `h^C`: each row of the circuit takes the column of the next one. -/
def Circuit.act {ρ χ : Type} [DecidableEq ρ] [Fintype ρ] (c : Circuit ρ) (h : ρ ≃ χ) : ρ ≃ χ :=
  c.σ.trans h

/-- Check: the reversed circuit undoes the circuit. -/
theorem Circuit.act_rev {ρ χ : Type} [DecidableEq ρ] [Fintype ρ] (c : Circuit ρ) (h : ρ ≃ χ) :
    c.rev.act (c.act h) = h := by
  ext u
  simp [Circuit.act, Circuit.rev]

/-! ## Candidate squares and disjoint paths -/

/-- Graph of the pieces: two pieces are adjacent if two of their places are at physical distance at most
one. -/
def pieceGraph {ι : Type} (inn out : ι → Place n) : SimpleGraph ι where
  Adj x y := x ≠ y ∧ ∃ p q : Place n, (p = inn x ∨ p = out x) ∧ (q = inn y ∨ q = out y) ∧
    hammingDist p.1 q.1 ≤ 1
  symm := ⟨fun _ _ ⟨h, p, q, hp, hq, hd⟩ => ⟨h.symm, q, p, hq, hp, by rwa [hammingDist_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `x` and `y` are at distance at most `r` in the graph of the pieces. -/
def Near {ι : Type} (inn out : ι → Place n) (r : ℕ) (x y : ι) : Prop :=
  ∃ w : (pieceGraph inn out).Walk x y, w.length ≤ r

/-- The four pieces of a square. -/
def SkelSquare.pieces {ι : Type} [DecidableEq ι] (q : SkelSquare ι) : Finset ι :=
  {q.s₁, q.t₁, q.s₂, q.t₂}

/-- **Candidate square** (ch. 19): four distinct pieces; `s₁, s₂` of the same level, through their exits;
`t₁, t₂` at the next level, through their entries. The physical cycle is `s₁, t₁, t₂, s₂`: the four links are
`s₁t₁, t₁t₂, t₂s₂, s₂s₁`, and the designated sides are `s₁t₁` and `s₂t₂`. -/
structure IsCand {ι : Type} [DecidableEq ι] {k : ℕ} (Lk : Finset (Sym2 (Place n)))
    (inn out : ι → Place n) (lev : ι → ZMod k) (q : SkelSquare ι) : Prop where
  four : q.pieces.card = 4
  lev_s : lev q.s₂ = lev q.s₁
  lev_t₁ : lev q.t₁ = lev q.s₁ + 1
  lev_t₂ : lev q.t₂ = lev q.s₁ + 1
  side₁ : s(out q.s₁, inn q.t₁) ∈ Lk
  side₂ : s(out q.s₂, inn q.t₂) ∈ Lk
  outs : s(out q.s₁, out q.s₂) ∈ Lk
  inns : s(inn q.t₁, inn q.t₂) ∈ Lk

/-- The three families of retained squares: `sqA u` has the source `u ∈ A`, `sqZ v` has the target `v ∈ Z`, and
`sqM u`, `u ∈ Mn`, is a main square. -/
structure Retained {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (Lk : Finset (Sym2 (Place n)))
    (inn out : ι → Place n) (lev : ι → ZMod k) (Typ : Finset ι) (H : ℕ) (A Z Mn : Finset ι) (sqA sqZ sqM : ι → SkelSquare ι) : Prop where
  candA : ∀ u ∈ A, IsCand Lk inn out lev (sqA u) ∧ (sqA u).s₁ = u
  candZ : ∀ v ∈ Z, IsCand Lk inn out lev (sqZ v) ∧ (sqZ v).t₁ = v
  /-- the opposite parities of the exits of `s₁, s₂` and of the entries of `t₁, t₂`, required by the two-target lemma, are
  automatic (`IsCand.parity`) -/
  candM : ∀ u ∈ Mn, IsCand Lk inn out lev (sqM u) ∧ (sqM u).s₁ = u ∧ lev u = 0 ∧
    (sqM u).pieces ⊆ Typ
  /-- the pieces of two different squares are at distance `> H` -/
  far : ∀ q q', (∃ u, (u ∈ A ∧ q = sqA u) ∨ (u ∈ Z ∧ q = sqZ u) ∨ (u ∈ Mn ∧ q = sqM u)) →
    (∃ u, (u ∈ A ∧ q' = sqA u) ∨ (u ∈ Z ∧ q' = sqZ u) ∨ (u ∈ Mn ∧ q' = sqM u)) → q ≠ q' →
    ∀ x ∈ q.pieces, ∀ y ∈ q'.pieces, ¬ Near inn out H x y
  injA : ∀ u ∈ A, ∀ v ∈ Z, sqA u ≠ sqZ v
  injM : ∀ u ∈ Mn, (∀ v ∈ A, sqM u ≠ sqA v) ∧ ∀ v ∈ Z, sqM u ≠ sqZ v

/-- The set `S` of all the pieces of the retained squares. -/
def Retained.all {ι : Type} [DecidableEq ι] (A Z Mn : Finset ι) (sqA sqZ sqM : ι → SkelSquare ι) :
    Finset ι :=
  A.biUnion (fun u => (sqA u).pieces) ∪ Z.biUnion (fun u => (sqZ u).pieces) ∪
    Mn.biUnion (fun u => (sqM u).pieces)

open Classical in
/-- **The lemma on distant squares.** `d = 10 H + 100`, `χ = n^{-d}`. The hypothesis on `t` ("every product of at least
`t/2` steps has entries `≤ n^{-5d-200}`", see the dispersion lemma (ii)) is written as it stands. -/
def StepCandidates : Prop :=
  ∀ (a B C : ℝ) (H t k : ℕ), 0 < a → 1 ≤ B → 1 ≤ C → 3 ≤ k → Even t → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (P : Finset (Sym2 (V n)))
      (Lk : Finset (Sym2 (Place n))) (ι : Type) (_ : Fintype ι) (inn out : ι → Place n)
      (lev : ι → ZMod k) (W : Sym2 (Place n) → ℝ) (l : ℕ) (Typ : Finset ι),
      LevelData a B C k M o P Lk inn out lev W l →
      ((univ \ Typ).card : ℝ) ≤ 2 * l * (n : ℝ) ^ (-16 : ℝ) →
      (∀ j i, t ≤ 2 * (j + i) → ∀ U ∈ [passM inn out W, fun x y => passM inn out W y x],
        ∀ U' ∈ [passM inn out W, fun x y => passM inn out W y x], ∀ x y,
          iterP U j (iterP U' i (indS {y})) x ≤ (n : ℝ) ^ (-(5 * (10 * (H : ℝ) + 100) + 200))) →
      ∃ (A Z Mn : Finset ι) (sqA sqZ sqM : ι → SkelSquare ι),
        Retained Lk inn out lev Typ H A Z Mn sqA sqZ sqM ∧
        ((A.card + Z.card : ℕ) : ℝ) ≤ 8 * k * l * (n : ℝ) ^ (-(10 * (H : ℝ) + 100)) ∧
        (l : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ^ (-(10 * (H : ℝ) + 100)) / 4 ≤ Mn.card ∧
        ∀ j, t ≤ 2 * j → j ≤ t →
          (∀ x, (n : ℝ) ^ (-(10 * (H : ℝ) + 100)) / 2 ≤ iterP (passM inn out W) j (indS A) x ∧
            iterP (passM inn out W) j (indS A) x ≤ 2 * (n : ℝ) ^ (-(10 * (H : ℝ) + 100)) ∧
            (n : ℝ) ^ (-(10 * (H : ℝ) + 100)) / 2 ≤
              iterP (fun x y => passM inn out W y x) j (indS Z) x ∧
            iterP (fun x y => passM inn out W y x) j (indS Z) x ≤
              2 * (n : ℝ) ^ (-(10 * (H : ℝ) + 100))) ∧
          ∀ i ≤ t, ∀ U ∈ [passM inn out W, fun x y => passM inn out W y x],
            ∀ U' ∈ [passM inn out W, fun x y => passM inn out W y x], ∀ x,
              iterP U j (iterP U' i (indS (Retained.all A Z Mn sqA sqZ sqM))) x ≤
                (n : ℝ) ^ 8 * (n : ℝ) ^ (-(10 * (H : ℝ) + 100))

/-- The parameters: `E₀ = 10 F + 100`, `J₁, J₂, H = 20 J₂`, `t > 2 J₂`. -/
structure PathParams (F E₀ : ℝ) (H₀ J₁ J₂ H t : ℕ) : Prop where
  E₀_eq : E₀ = 10 * F + 100
  J₁_ge : E₀ + H₀ + 3 ≤ J₁
  J₂_ge : J₁ + 3 ≤ J₂
  H_eq : H = 20 * J₂
  t_gt : 2 * J₂ < t

open Classical in
/-- "Every product of at least `j` steps of `P, Pᵀ` has entries `≤ n^{-e}`" (the dispersion lemma (ii)), for the
products of two
powers, the only form that is used. -/
def SpreadAfter {ι : Type} [Fintype ι] (n : ℕ) (P : ι → ι → ℝ) (j : ℕ) (e : ℝ) : Prop :=
  ∀ i i', j ≤ i + i' → ∀ U ∈ [P, fun x y => P y x], ∀ U' ∈ [P, fun x y => P y x], ∀ x y,
    iterP U i (iterP U' i' (indS {y})) x ≤ (n : ℝ) ^ (-e)

open Classical in
/-- **The lemma on disjoint connections.** `Δ` indexes the demands: go from the target `st i` of a square to the
source `gl i`
of another one, the pair being admissible in the sense of the two-target lemma. `path i` is the sequence of pieces. -/
def StepPaths : Prop :=
  ∀ (a B C F E₀ : ℝ) (H₀ J₁ J₂ H t k : ℕ), 0 < a → 1 ≤ B → 1 ≤ C → B + 2 * C + 32 < F →
    PathParams F E₀ H₀ J₁ J₂ H t → Even t → 3 ≤ k → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (P : Finset (Sym2 (V n)))
      (Lk : Finset (Sym2 (Place n))) (ι : Type) (_ : Fintype ι) (inn out : ι → Place n)
      (lev : ι → ZMod k) (W : Sym2 (Place n) → ℝ) (l T : ℕ) (Typ A Z Mn : Finset ι)
      (sqA sqZ sqM : ι → SkelSquare ι) (Δ : Type) (_ : Fintype Δ) (st gl : Δ → ι) (len : Δ → ℕ),
      LevelData a B C k M o P Lk inn out lev W l → 3 * (T : ℝ) + k ≤ (n : ℝ) ^ F →
      Retained Lk inn out lev Typ H A Z Mn sqA sqZ sqM →
      SpreadAfter n (passM inn out W) J₁ (E₀ + 5) →
      SpreadAfter n (passM inn out W) J₂ (E₀ + 5 * J₁ + 20) →
      SpreadAfter n (passM inn out W) (t / 2) (5 * (10 * (H : ℝ) + 100) + 200) →
      -- the bound on the entries, used by the bridge lemma
      (∀ s ≥ T, ∀ x y, powM (passM inn out W) s x y ≤ 2 / l) →
      -- the mass near the target
      (∀ j, t ≤ 2 * j → j ≤ t → ∀ i ≤ t,
        ∀ U ∈ [passM inn out W, fun x y => passM inn out W y x],
        ∀ U' ∈ [passM inn out W, fun x y => passM inn out W y x], ∀ x,
          iterP U j (iterP U' i (indS (Retained.all A Z Mn sqA sqZ sqM))) x ≤
            (n : ℝ) ^ 8 * (n : ℝ) ^ (-(10 * (H : ℝ) + 100))) →
      -- the demands
      Function.Injective st → Function.Injective gl → (∀ i j, st i ≠ gl j) →
      (∀ i, st i ∈ Retained.all A Z Mn sqA sqZ sqM ∧ gl i ∈ Retained.all A Z Mn sqA sqZ sqM) →
      (∀ i, 2 * T ≤ len i ∧ len i < 2 * T + k ∧
        1 / (4 * (l : ℝ)) ≤ powM (passM inn out W) (len i) (st i) (gl i)) →
      ∃ path : Δ → List ι,
        (∀ i, (path i).head? = some (st i) ∧ (path i).getLast? = some (gl i) ∧ (path i).Nodup ∧
          (path i).IsChain fun x y => W s(out x, inn y) ≠ 0) ∧
        (∀ i j, i ≠ j → List.Disjoint (path i) (path j)) ∧
        (∀ i, ∀ x ∈ path i, x ∈ Retained.all A Z Mn sqA sqZ sqM → x = st i ∨ x = gl i) ∧
        -- the local count of the visits, the mass of the touched pieces
        (∀ D : Finset ι, (∀ x, x ∈ D ↔ x ∈ Retained.all A Z Mn sqA sqZ sqM ∨ ∃ i, x ∈ path i) →
          (∀ x, (D.filter fun y => Near inn out H₀ x y).card ≤ 6 * J₂ + 4) ∧
          ∀ j, t ≤ 2 * j → j ≤ t → ∀ U ∈ [passM inn out W, fun x y => passM inn out W y x], ∀ x,
            iterP U j (indS D) x ≤ (n : ℝ) ^ (-(10 * (H : ℝ) + 100)) * (n : ℝ) ^ (F + 15)) ∧
        -- proximity: near a square, one only sees the first steps from this square
        ∀ i, ∀ m : ℕ, ∀ x, (path i)[m]? = some x → ∀ q : SkelSquare ι,
          (∃ u, (u ∈ A ∧ q = sqA u) ∨ (u ∈ Z ∧ q = sqZ u) ∨ (u ∈ Mn ∧ q = sqM u)) →
          (∃ z ∈ q.pieces, Near inn out J₁ x z) → x ∉ q.pieces →
          (st i ∈ q.pieces ∧ m < J₂) ∨ (gl i ∈ q.pieces ∧ (path i).length ≤ m + J₂)

end Combined
