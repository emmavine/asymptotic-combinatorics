module

public import SpectralFactors.Repair.Statement

@[expose] public section

/-! Reduction to completion and covering by words over an optional alphabet. -/

namespace SpectralFactors.Repair

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {D d s : ℕ}

def first (h : D+s=d) (F : Fin d → Edges V) (i : Fin D) : Edges V :=
  F (Fin.cast h (Fin.castAdd s i))

def word (P : Fin D → Edges V) (e : Finset V) : Option (Fin D) :=
  if h : ∃ i, e ∈ P i then some h.choose else none

/-- Use a generic alphabet so the equality test is the same as in the
finite Hamming covering theorem. -/
def differences {X Z : Type} (E : Finset X) (f g : X → Z) : Finset X :=
  E.filter fun e => f e ≠ g e

def CompletionStep : Prop :=
  ∀ {V : Type} [Fintype V] {G R : Edges V} {d D s : ℕ}
    {b a p ε L t Q h δ η M r : ℝ} {P : Fin D → Edges V}
    (c : Setup d D s b a p ε L t Q h δ η M r), Simple G → Regular G d →
    R ⊆ G → Regular R s → Expands (Double.copies R) univ a →
    Even (Fintype.card V) → Finish V s r → Nibble.Good G (G \ R) b P →
    ∃ F, Factorization G d F ∧
      ((differences (G \ R) (word P) (word (first c.split F))).card : ℝ)
        ≤ 8*p*((Fintype.card V : ℝ)*d/2)

def EncodingStep : Prop :=
  ∀ {V : Type} [Fintype V] {G R : Edges V} {d D s : ℕ}
    {b p : ℝ} (hd : D+s=d), Simple G → Regular G d →
    (∀ P : Fin D → Edges V, Nibble.Good G (G \ R) b P →
      ∃ F, Factorization G d F ∧
        ((differences (G \ R) (word P) (word (first hd F))).card : ℝ)
          ≤ 8*p*((Fintype.card V : ℝ)*d/2)) →
    (Nibble.count G (G \ R) D b : ℝ) ≤ col G d *
      exp ((Fintype.card V : ℝ)*d/2 * (1/((d:ℝ)+1) + 16*p*log ((d:ℝ)+1)))

theorem assemble (hc : CompletionStep) (he : EncodingStep) : Comparison := by
  intro V _ G R d D s b a p ε L t Q h δ η M r c hs hr hR hsR hx hev hf
  exact he c.split hs hr (fun _ => hc c hs hr hR hsR hx hev hf)
end

end SpectralFactors.Repair
