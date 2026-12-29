module

public import Mathlib
public import Decomp.Cycles
public import Decomp.Commutator.Tables

@[expose] public section

/-!
# Small examples: the definitions are satisfied by the expected graphs

`K₄` (one Hamilton cycle and a matching), `K₅` (two Hamilton cycles), and the middle levels `H(5,2)` (twenty vertices, degree
three: one Hamilton cycle, made of two colours of the factorization `F`, and the third colour as matching). In the other
direction, `2 K₂`, the excluded case `v = 2k = 2s` for `k = 2`-element sets, has no Hamilton cycle.
-/

namespace Decomp

open Equiv Equiv.Perm

variable {V : Type}

lemma isRegular_of_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (h : ∀ v, (Finset.univ.filter fun w => G.Adj v w).card = d) : IsRegular G d := by
  intro v
  rw [← h v, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

lemma isCircuit_of_pow {W : Type*} {σ : Perm W} (N : ℕ) (h : ∀ x y, ∃ n : Fin N, (σ ^ (n : ℕ)) x = y) : IsCircuit σ := by
  intro x y
  obtain ⟨n, hn⟩ := h x y
  exact ⟨(n : ℕ), by rw [zpow_natCast, hn]⟩

/-! ## Complete graphs -/

/-- The matching `{0,2}, {1,3}` of `K₄`. -/
def matchingK4 : SimpleGraph (Fin 4) where
  Adj x y := y = x + 2
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel matchingK4.Adj := fun x y => inferInstanceAs (Decidable (y = x + 2))

theorem example_K4 : HasExactDecomposition (⊤ : SimpleGraph (Fin 4)) 3 :=
  hasExactDecomposition_of_circuits (isRegular_of_card _ (by decide)) (by simp) (fun _ => finRotate 4)
    (fun _ => isCircuit_of_pow 4 (by decide)) matchingK4 (fun _ => isRegular_of_card _ (by decide))
    (fun h => absurd h (by decide)) (by decide) (by decide) (by decide)

theorem example_K5 : HasExactDecomposition (⊤ : SimpleGraph (Fin 5)) 4 :=
  hasExactDecomposition_of_circuits (isRegular_of_card _ (by decide)) (by simp) ![finRotate 5, finRotate 5 ^ 2]
    (by
      intro i
      fin_cases i
      · exact isCircuit_of_pow 5 (by decide)
      · exact isCircuit_of_pow 5 (by decide)) ⊥
    (fun h => absurd h (by decide)) (fun _ => rfl) (by simp only [SimpleGraph.bot_adj]; decide)
    (by decide) (fun _ _ _ _ h => h)

/-! ## The middle levels `H(5,2)` -/

open Commutator in
/-- A numbered copy of `H(5,2)`: the left number `a` is the pair `a`, the right number `b` the complement of the pair `b`. -/
def numberedH52 : SimpleGraph (Bool × Fin 10) where
  Adj x y := x.1 ≠ y.1 ∧ Disjoint (pair x.2) (pair y.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel numberedH52.Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 ≠ y.1 ∧ Disjoint (Commutator.pair x.2) (Commutator.pair y.2)))

open Commutator in
/-- The Hamilton cycle alternating the colours `1` and `0` of the factorization `F`. -/
def cycleH52 : Perm (Bool × Fin 10) where
  toFun x := if x.1 then (false, (F 0).symm x.2) else (true, F 1 x.2)
  invFun x := if x.1 then (false, (F 1).symm x.2) else (true, F 0 x.2)
  left_inv := by rintro ⟨_ | _, a⟩ <;> simp
  right_inv := by rintro ⟨_ | _, a⟩ <;> simp

open Commutator in
/-- The third colour. -/
def matchingH52 : SimpleGraph (Bool × Fin 10) where
  Adj x y := (x.1 = false ∧ y.1 = true ∧ F 2 x.2 = y.2) ∨ (y.1 = false ∧ x.1 = true ∧ F 2 y.2 = x.2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro ⟨_ | _, a⟩ <;> simp⟩

instance : DecidableRel matchingH52.Adj := fun x y => inferInstanceAs (Decidable
  ((x.1 = false ∧ y.1 = true ∧ Commutator.F 2 x.2 = y.2) ∨ (y.1 = false ∧ x.1 = true ∧ Commutator.F 2 y.2 = x.2)))

lemma isCircuit_cycleH52 : IsCircuit cycleH52 := by
  have h : IsCircuit ((Commutator.F 0)⁻¹ * Commutator.F 1) := isCircuit_of_pow 10 (by decide +kernel)
  refine h.of_project (fun a => (false, a)) (fun a => ⟨2, ?_⟩) ?_
  · rw [zpow_ofNat, pow_two, Perm.mul_apply]
    simp [cycleH52]
  · rintro ⟨_ | _, a⟩
    · exact ⟨a, SameCycle.refl _ _⟩
    · refine ⟨(Commutator.F 0).symm a, ?_⟩
      simpa [cycleH52] using sameCycle_apply_self cycleH52 (true, a)

theorem example_numberedH52 : HasExactDecomposition numberedH52 3 :=
  hasExactDecomposition_of_circuits (isRegular_of_card _ (by decide +kernel)) (by simp) (fun _ => cycleH52)
    (fun _ => isCircuit_cycleH52) matchingH52 (fun _ => isRegular_of_card _ (by decide +kernel))
    (fun h => absurd h (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Commutator in
/-- The numbered copy is the graph of the middle levels. -/
noncomputable def isoH52 : numberedH52 ≃g middleLevels 2 where
  toEquiv := Equiv.ofBijective
    (fun x : Bool × Fin 10 => (⟨if x.1 then (pair x.2)ᶜ else pair x.2, by revert x; decide +kernel⟩ :
      {A : Finset (Fin (2 * 2 + 1)) // A.card = 2 ∨ A.card = 2 + 1})) (by
    constructor
    · intro x y h
      have h' := congrArg Subtype.val h
      revert x y
      have : ∀ x y : Bool × Fin 10, (if x.1 then (pair x.2)ᶜ else pair x.2) =
        (if y.1 then (pair y.2)ᶜ else pair y.2) → x = y := by decide +kernel
      exact fun x y _ h => this x y h
    · rintro ⟨A, hA⟩
      have : ∀ A : Finset (Fin 5), A.card = 2 ∨ A.card = 2 + 1 →
        ∃ x : Bool × Fin 10, (if x.1 then (pair x.2)ᶜ else pair x.2) = A := by decide +kernel
      obtain ⟨x, hx⟩ := this A hA
      exact ⟨x, Subtype.ext hx⟩)
  map_rel_iff' := by
    intro x y
    have : ∀ x y : Bool × Fin 10, ((if x.1 then (pair x.2)ᶜ else pair x.2) ⊂ (if y.1 then (pair y.2)ᶜ else pair y.2) ∨
      (if y.1 then (pair y.2)ᶜ else pair y.2) ⊂ (if x.1 then (pair x.2)ᶜ else pair x.2)) ↔
      x.1 ≠ y.1 ∧ Disjoint (pair x.2) (pair y.2) := by decide +kernel
    exact this x y

/-- **`H(5,2)` has an exact decomposition**: one Hamilton cycle and one perfect matching. -/
theorem example_H52 : HasExactDecomposition (middleLevels 2) 3 := example_numberedH52.iso isoH52

/-! ## The excluded case -/

/-- For `v = 2k = 2s` the generalized Johnson graph is a perfect matching: it has no exact decomposition into Hamilton cycles
of any degree at least two, since it is not connected (here `k = 2`). -/
theorem not_connected_J422 : ¬ (johnson 4 2 2).Connected := by
  intro h
  let x : Subsets 4 2 := ⟨{0, 1}, rfl⟩
  let y : Subsets 4 2 := ⟨{0, 2}, rfl⟩
  have hstep : ∀ A B : Finset (Fin 4), A.card = 2 → B.card = 2 → (A \ B).card = 2 →
      (A = {0, 1} ∨ A = {2, 3} ↔ B = {0, 1} ∨ B = {2, 3}) := by decide
  have hinv : ∀ a b : Subsets 4 2, (johnson 4 2 2).Reachable a b →
      (a.1 = {0, 1} ∨ a.1 = {2, 3} ↔ b.1 = {0, 1} ∨ b.1 = {2, 3}) := by
    rintro a b ⟨p⟩
    induction p with
    | nil => rfl
    | @cons u v w h _ ih => exact (hstep u.1 v.1 u.2 v.2 h.2).trans ih
  have := (hinv x y (h.preconnected x y)).1 (.inl rfl)
  revert this
  decide

end Decomp
