module

public import RuskeySavage.Statements.FlowAndPaths

@[expose] public section

/-!
# Statements: the prepared linear forest

* `Wiring`: (F1), (F2), (F3), with two thresholds: `t₁` rows in lists 1 to 3, `t₄` rows in lists 4. The article
  takes `t₁ = n^{3/5}`, `t₄ = L n^{-3}`; the crossing proposition gives more.
* `ManyTypes`: (F4).
* `FinalData`: (F1) to (F4). These are the properties of a prepared linear forest.
* `StepCross`: the crossing proposition. `StepTypes`: the four types of paths, with two regions. The case of one
  region is proved in `Paths/OneRegion.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

open Classical in
/-- **(F1), (F2), (F3)** for the forest `P`. `W` is the weight on the pairs of places; its links are the pairs
of nonzero weight. `Prot` is the set of positions of the protected pieces, `priv v` the number of the
privileged place of `v`, `A x` the set `A_x`. -/
structure Wiring (a B t₁ t₄ : ℝ) (M : Finset (Sym2 (V n))) (o : Option (Fin n))
    (P : Finset (Sym2 (V n))) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n)) (priv : V n → Bool)
    (A : V n → Finset (V n)) : Prop where
  sub : M ⊆ P
  le : P ⊆ M ∪ freeE M
  forest : IsLinearForest P
  /-- (F1) -/
  nonneg : ∀ e, 0 ≤ W e
  link : ∀ p q, W s(p, q) ≠ 0 →
    Active P p ∧ Active P q ∧ s(p.1, q.1) ∈ freeHor M o ∧ ¬ SamePiece P p q
  deg_one : ∀ p, Active P p → wdeg W p = 1
  max_le : ∀ e, W e ≤ (n : ℝ) ^ (-a)
  floor : ∀ e, W e ≠ 0 → (n : ℝ) ^ (-B) ≤ W e
  /-- (F2) -/
  prot_active : ∀ v ∈ Prot, Active P (v, priv v)
  prot_piece : ∀ p q, SamePiece P p q → p.1 ∈ Prot → q.1 ∈ Prot
  prot_pair : ∀ v ∈ Prot, ∀ v' ∈ Prot, v ≠ v' → regBit o v = regBit o v' → Reach P v v' →
    s(v, v') ∈ M
  A_sub : ∀ x, ∀ y ∈ A x, y ∈ Prot ∧ ∃ i, y = fl i x ∧ Detour M o i x
  A_card : ∀ x, t₁ ≤ (A x).card
  A_link : ∀ p, Active P p → ∀ y ∈ A p.1, W s(p, (y, priv y)) ≠ 0
  /-- (F3) -/
  list2 : ∀ i x, GoodPair M o i x → t₁ ≤ ((list2 M o i x).filter fun j =>
    fl j x ∈ A x ∧ fl i (fl j x) ∈ A (fl i x) ∧
      W s((fl j x, priv (fl j x)), (fl i (fl j x), priv (fl i (fl j x)))) ≠ 0).card
  list3 : ∀ x i i', i ≠ i' → fl i x ∈ A x → fl i' x ∈ A x →
    t₁ ≤ ((list3 M o i i' x).filter fun j =>
      (fl j (fl i x) ∈ Prot ∧ fl j x ∈ Prot ∧ fl j (fl i' x) ∈ Prot) ∧
      W s((fl i x, priv (fl i x)), (fl j (fl i x), priv (fl j (fl i x)))) ≠ 0 ∧
      W s((fl j (fl i x), priv (fl j (fl i x))), (fl j x, priv (fl j x))) ≠ 0 ∧
      W s((fl j x, priv (fl j x)), (fl j (fl i' x), priv (fl j (fl i' x)))) ≠ 0 ∧
      W s((fl j (fl i' x), priv (fl j (fl i' x))), (fl i' x, priv (fl i' x))) ≠ 0).card
  list4 : ∀ j, ∀ i ∈ hdirs o, t₄ ≤ ((list4 M o j i).filter fun x =>
    x ∈ Prot ∧ fl i x ∈ Prot ∧ W s((x, priv x), (fl i x, priv (fl i x))) ≠ 0).card

open Classical in
/-- **(F4)**: for each pair (even type of the region `j`, odd type of the region `j'`), at least `N n^{-C}`
pieces. With one region, `j = j' = false`. -/
def ManyTypes (C : ℝ) (o : Option (Fin n)) (P : Finset (Sym2 (V n))) : Prop :=
  ∀ j j' : Bool, (o = none → j = false ∧ j' = false) →
    (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ (univ.filter fun pq : Place n × Place n =>
      SamePiece P pq.1 pq.2 ∧ ptype o pq.1 = (j, true) ∧ ptype o pq.2 = (j', false)).card

/-- **(F1) to (F4)**: a prepared linear forest. -/
def FinalData (a B C : ℝ) (M : Finset (Sym2 (V n))) (o : Option (Fin n))
    (P : Finset (Sym2 (V n))) : Prop :=
  ManyTypes C o P ∧ ∃ (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n)) (priv : V n → Bool)
    (A : V n → Finset (V n)),
    Wiring a B ((n : ℝ) ^ (3 / 5 : ℝ)) (regSize o * (n : ℝ) ^ (-3 : ℝ)) M o P W Prot priv A

/-- **The crossing proposition (i) and (ii)**: the four positions of each marked couple of prescribed verticals are
protected, and the two horizontal links between their privileged places have nonzero weight. Used by
the last step of the first part. -/
def CouplesReady (s : Fin n) (K : Finset (V n × Fin n)) (W : Sym2 (Place n) → ℝ)
    (Prot : Finset (V n)) (priv : V n → Bool) : Prop :=
  ∀ κ ∈ K, couplePos s κ ⊆ Prot ∧
    W s((κ.1, priv κ.1), (fl κ.2 κ.1, priv (fl κ.2 κ.1))) ≠ 0 ∧
    W s((fl s κ.1, priv (fl s κ.1)), (fl s (fl κ.2 κ.1), priv (fl s (fl κ.2 κ.1)))) ≠ 0

/-- **The crossing proposition** (two regions). `D` is the set of the added vertical free edges. The constant
`c'` of the numbers of rows depends only on the constant `c` of the marking proposition. `(a, B)` becomes
`(a/2, B+1)`. -/
def StepCross : Prop :=
  ∀ c : ℝ, 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ a B : ℝ, 0 < a → a ≤ 1 → 0 < B → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (s : Fin n) (F P : Finset (Sym2 (V n))) (Z : Sym2 (V n) → ℝ)
      (K : Finset (V n × Fin n)), IsMaximalMatchingOf (Q n) M → InCase M (some s) →
      Marks c M (some s) (marked M F) K → PlacesState a B M F P Z →
      ∃ (D : Finset (Sym2 (V n))) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n)) (priv : V n → Bool)
        (A : V n → Finset (V n)), D ⊆ freeVert M (some s) ∧
        Wiring (a / 2) (B + 1) (c' * (n : ℝ) ^ (7 / 10 : ℝ))
          (c' * regSize (some s) * (n : ℝ) ^ (-(1 / 5) : ℝ)) M (some s) (P ∪ D) W Prot priv A ∧
        CouplesReady s K W Prot priv

/-- **The four types of paths**, with two regions: contract one link of a few
couples to create the four types of pieces. The exponent `C` of (F4) depends on `(a, B)` only, and `(a, B)`
becomes `(a/2, B+1)`. -/
def StepTypes : Prop :=
  ∀ a B : ℝ, 0 < a → a ≤ 1 → 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ c c' : ℝ, 0 < c → 0 < c' →
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (M : Finset (Sym2 (V n))) (s : Fin n) (U : Finset (V n)) (K : Finset (V n × Fin n))
      (P : Finset (Sym2 (V n))) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n)) (priv : V n → Bool)
      (A : V n → Finset (V n)), IsMaximalMatchingOf (Q n) M → InCase M (some s) →
      Marks c M (some s) U K →
      Wiring a B (c' * (n : ℝ) ^ (7 / 10 : ℝ))
        (c' * regSize (some s) * (n : ℝ) ^ (-(1 / 5) : ℝ)) M (some s) P W Prot priv A →
      CouplesReady s K W Prot priv →
      ∃ P' : Finset (Sym2 (V n)), P ⊆ P' ∧ FinalData (a / 2) (B + 1) C M (some s) P'

end Combined
