module

public import SpectralFactors.Closeout.Statement

@[expose] public section

/-! Reduction to the signed correction, local flows and an exact partition. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}

def valence (W : Edges V) (x : V) : ℤ := deg W x

def imbalance (A S : Finset V) (g : V → ℤ) :=
  (∑ x ∈ S ∩ A, g x) - ∑ x ∈ S \ A, g x

def cell (f : Zero.Frame G R d) (B : I → V → Bool) (i : I) (a v : Bool) :=
  level f.b a ∩ level (B i) v

def original (f : Zero.Frame G R d) (P : I → Edges V) (i : I) := f.D ∩ P i

def tail (f : Zero.Frame G R d) (P : I → Edges V) (i : I) := f.J ∩ P i

def need (f : Zero.Frame G R d) (U D : I → Edges V) (i : I) (x : V) : ℤ :=
  f.r - valence (U i) x - valence (D i) x

def budget (R d n : ℕ) := tiny R 52 * ((n:ℝ)*per R d)

def Eligible (f : Zero.Frame G R d) (B : I → V → Bool) (D : I → Edges V) :=
  Transfer.Valid f.D (fun i => same f.H (B i)) D

structure Adjusted (f : Zero.Frame G R d) (B : I → V → Bool)
    (U P D : I → Edges V) : Prop where
  eligible : Eligible f B D
  balance : ∀ i a v, imbalance f.A (cell f B i a v) (need f U D i) = 0
  precision : ∀ i x, |(need f U D i x:ℝ) - (1-2*f.c)*deg (tail f P i) x| ≤
    Scale.unit R * (tiny R 30 * per R d)
  loss : ∀ i, (((original f P i) \ D i).card:ℝ) ≤ 2*budget R d (Fintype.card V)

structure Routed (f : Zero.Frame G R d) (U P D K : I → Edges V) : Prop where
  inside : ∀ i, K i ⊆ tail f P i
  degrees : ∀ i x, valence (K i) x = need f U D i x

def Adjustment : Prop :=
  ∀ {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P : I → Edges V},
    Input f B U P → ∃ D, Adjusted f B U P D

def Routing : Prop :=
  ∀ {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P : I → Edges V} {D : I → Edges V},
    Input f B U P → Adjusted f B U P D → ∃ K, Routed f U P D K

def Assembly : Prop :=
  ∀ {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P : I → Edges V} {D K : I → Edges V},
    Input f B U P → Adjusted f B U P D → Routed f U P D K → Output f P

theorem assemble (ha : Adjustment) (hr : Routing) (hp : Assembly) : Conclusion := by
  intro V I _ _ _ G R d f B U P h
  obtain ⟨D,hD⟩ := ha h
  obtain ⟨K,hK⟩ := hr h hD
  exact hp h hD hK
end

end SpectralFactors.Closeout
