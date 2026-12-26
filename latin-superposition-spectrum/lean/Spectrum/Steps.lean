module

public import Spectrum.Statement

/-!
# The lots of the proof

A square is given by `J` and by the permutations `F a` : `F a x` is the column of the symbol `a` in the row `x`.
-/

@[expose] public section

namespace Spectrum

open Finset Equiv

variable {n : ℕ}

/-- The squares: `J` is Latin and `F a` is the set of the cells of the symbol `a`. -/
structure Square (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)) : Prop where
  latin : IsLatin J
  cell : ∀ a x, J x (F a x) = a

/-- The number of symbols of `J` on the factor `N`. -/
def nsym (J : Fin n → Fin n → Fin n) (N : Perm (Fin n)) : ℕ := (univ.image fun x => J x (N x)).card

/-- The excess of a factorization. -/
def exc (J : Fin n → Fin n → Fin n) (G : Fin n → Perm (Fin n)) : ℕ := ∑ c, (nsym J (G c) - 1)

/-- The symbols of `S` realise `e`: only the factors with a name in `S` are changed. -/
def Realises (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)) (S : Finset (Fin n)) (e : ℕ) : Prop :=
  ∃ G : Fin n → Perm (Fin n), (∀ c ∉ S, G c = F c) ∧ (∀ x y, mult G x y = mult F x y) ∧ exc J G = e

/-- (proposition 3.1) A bounded number of symbols realises `6, 8, 9, ..., 13`. -/
def SmallExcess : Prop :=
  ∃ M n₀ : ℕ, ∀ n ≥ n₀, ∀ (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)), Square J F →
    ∃ S : Finset (Fin n), S.card ≤ M ∧ ∀ e ∈ ({6, 8, 9, 10, 11, 12, 13} : Finset ℕ), Realises J F S e

/-- (proposition 4.1) -/
def Amplified : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)), Square J F →
    ∃ S : Finset (Fin n), (S.card : ℝ) ≤ 50 * Real.sqrt n ∧ Realises J F S 6 ∧
      ∀ e : ℕ, 8 ≤ e → e ≤ 4 * n → Realises J F S e

/-- (lemma 5.1) `col x y` is the number of the matching which contains the edge `xy`. -/
def Repair : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d b : ℕ, 9 * n ≤ 10 * d → d ≤ n → ∀ H : Fin d → Perm (Fin n),
    (∀ x, Function.Injective fun c => H c x) → ∀ col : Fin n → Fin n → Fin (d + b),
    (∀ (c c' : Fin d) (x x' : Fin n), col x (H c x) = col x' (H c' x') → (x = x' ∨ H c x = H c' x') →
      x = x' ∧ H c x = H c' x') →
    ∃ H' : Fin d → Perm (Fin n), (∀ x y, mult H' x y = mult H x y) ∧ ∃ σ : Fin d → Fin (d + b), Function.Injective σ ∧
      (d : ℝ) * n - C * n * (b + Real.sqrt (n * Real.log n)) ≤
        ((univ.filter fun p : Fin d × Fin n => col p.2 (H' p.1 p.2) = σ p.1).card : ℝ)

/-- The exponent leaves room for the constant of Theorem A. -/
def FewTransversals : Prop := Transversals (1 - 15 / 10 ^ 7)

def StepAmplify : Prop := AsratianMirumian → SmallExcess → Amplified

/-- Theorem A. -/
def StepAssembly : Prop := Amplified → Repair → TheoremChi

end Spectrum
