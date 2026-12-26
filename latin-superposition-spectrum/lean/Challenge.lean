module

public import Mathlib

/-!
# Superpositions with a given Latin square: the statements to read

This file imports only Mathlib. The seven `sorry` are intentional: these are the statements to be proved. They are proved
under the same names in the folder `Spectrum/`, imported by `Solution.lean`, with the same definitions.

`r(J,K)` is the number of different pairs of symbols when the Latin square `J` is superposed with the Latin square `K`.

**`theoremStrong` (Corollary C of the article) assumes `KKMO`**, a theorem of Kang, Kühn, Methuku and Osthus which is not
proved here. The six other statements have no hypothesis of this kind.
-/

@[expose] public section

namespace Spectrum

open Finset

variable {n : ℕ}

def IsLatin (J : Fin n → Fin n → Fin n) : Prop :=
  (∀ x, Function.Injective (J x)) ∧ ∀ y, Function.Injective fun x => J x y

/-- `r(J,K)`. -/
def pairs (J K : Fin n → Fin n → Fin n) : ℕ := (univ.image fun p : Fin n × Fin n => (J p.1 p.2, K p.1 p.2)).card

/-- `r` is a value of `r(J,·)`. -/
def Value (J : Fin n → Fin n → Fin n) (r : ℕ) : Prop := ∃ K, IsLatin K ∧ pairs J K = r

/-- The cells of `J` are divided into `m` partial transversals. -/
def Covering (J : Fin n → Fin n → Fin n) (m : ℕ) : Prop :=
  ∃ col : Fin n × Fin n → Fin m, ∀ p q : Fin n × Fin n, p ≠ q → col p = col q →
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ J p.1 p.2 ≠ J q.1 q.2

/-- Every large Latin square is divided into `n + n ^ e` partial transversals. -/
def Transversals (e : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : Fin n → Fin n → Fin n, IsLatin J → Covering J (n + ⌊(n : ℝ) ^ e⌋₊)

/-- Kang, Kühn, Methuku, Osthus, corollary 1.6, for Latin squares. Used as a hypothesis only. -/
def KKMO : Prop := ∀ γ : ℝ, 0 < γ → γ < 1 / 96 → Transversals (2 / 3 - γ)

/-- The weak form, to be proven from the random greedy procedure. -/
def WeakTransversals : Prop := Transversals (1 - 1 / 10 ^ 6)

/-! ## Asratian–Mirumian -/

variable {h : ℕ}

/-- The number of colours of the edge `xy`. -/
def mult (F : Fin h → Equiv.Perm (Fin n)) (x y : Fin n) : ℕ := (univ.filter fun c => F c x = y).card

/-- One step: the same edges, at most three perfect matchings are replaced. -/
def Step (F G : Fin h → Equiv.Perm (Fin n)) : Prop :=
  (∀ x y, mult F x y = mult G x y) ∧ ∃ S : Finset (Fin h), S.card ≤ 3 ∧ ∀ c ∉ S, F c = G c

/-- Two factorizations of the same regular bipartite multigraph are connected. -/
def AsratianMirumian : Prop :=
  ∀ (n h : ℕ) (F G : Fin h → Equiv.Perm (Fin n)), (∀ x y, mult F x y = mult G x y) → Relation.ReflTransGen Step F G

/-! ## Theorems -/

/-- **Theorem A**, the main theorem: no external hypothesis. `m` is any number such that the cells of `J` are divided into
`n + m` partial transversals; the article takes the least one. -/
def TheoremChi : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : Fin n → Fin n → Fin n, IsLatin J → ∀ m : ℕ, Covering J (n + m) →
    ∀ r : ℕ, n + 8 ≤ r → (r : ℝ) ≤ (n : ℝ) ^ 2 - C * n * (m + Real.sqrt (n * Real.log n)) → Value J r

/-- **Remark 1.1 of the article**, and the values `n` and `n + 6` of Theorem A. No hypothesis. -/
def TheoremWeak : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : Fin n → Fin n → Fin n, IsLatin J →
    Value J n ∧ Value J (n + 6) ∧
      ∀ r : ℕ, n + 8 ≤ r → (r : ℝ) ≤ (n : ℝ) ^ 2 - (n : ℝ) ^ (2 - 1 / 10 ^ 6 : ℝ) → Value J r

/-- **Corollary C**, with the theorem of Kang, Kühn, Methuku and Osthus as a hypothesis. -/
def TheoremStrong : Prop :=
  KKMO → ∀ γ : ℝ, 0 < γ → γ < 1 / 96 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : Fin n → Fin n → Fin n, IsLatin J →
    ∀ r : ℕ, n + 8 ≤ r → (r : ℝ) ≤ (n : ℝ) ^ 2 - (n : ℝ) ^ (5 / 3 - γ : ℝ) → Value J r

/-- **Theorem B.** The bound `n + 8` is optimal for the addition table of a prime order. -/
def TheoremSharp : Prop :=
  ∀ p : ℕ, p.Prime → ∀ K : Fin p → Fin p → Fin p, IsLatin K →
    pairs (fun x y => x + y) K ∉ ({p + 1, p + 2, p + 3, p + 4, p + 5, p + 7} : Finset ℕ)

/-- The multiplication table of a group, with names in `Fin n`. -/
def table {n : ℕ} {G : Type} [Group G] (e : G ≃ Fin n) : Fin n → Fin n → Fin n := fun x y => e (e.symm x * e.symm y)

/-- Theorem A, without the values `n` and `n + 6`: no hypothesis. -/
theorem theoremChi : TheoremChi := by
  sorry

/-- Remark 1.1 and the values `n` and `n + 6`: no hypothesis. -/
theorem theoremWeak : TheoremWeak := by
  sorry

/-- Theorem B: no hypothesis. -/
theorem theoremSharp : TheoremSharp := by
  sorry

/-- Corollary C. **It assumes `KKMO`**: the statement is `KKMO → ...`. -/
theorem theoremStrong : TheoremStrong := by
  sorry

/-- Corollary D, tables of groups: no hypothesis. -/
theorem theoremGroups : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Type) [Group G] [Fintype G] (e : G ≃ Fin n),
    ∀ r : ℕ, n + 8 ≤ r → (r : ℝ) ≤ (n : ℝ) ^ 2 - C * n * Real.sqrt (n * Real.log n) → Value (table e) r := by
  sorry

/-- The value `n + 1` is impossible for every Latin square. -/
theorem pairs_ne (J K : Fin n → Fin n → Fin n) (hJ : IsLatin J) (hK : IsLatin K) : pairs J K ≠ n + 1 := by
  sorry

namespace AM

/-- Theorem A.1 (Asratian and Mirumian): no hypothesis. -/
theorem asratianMirumian : AsratianMirumian := by
  sorry

end AM

end Spectrum
