module

public import SpectralFactors.Zero.Choice
public import SpectralFactors.Transfer.Final
public import SpectralFactors.Bipartite.Final
public import SpectralFactors.Flow.Final

@[expose] public section

/-! Closing the ordinary rows using a transfer on oriented bridges and four flows per row. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}

/-- An eligible bridge has the given common bit in its proposed row. -/
def E (f : Zero.Frame G R d) (B : I → V → Bool) (i : I) (v : Bool) :=
  induced (Core.bridge G f.A f.b) (level (B i) v)

/-- Output of the preceding sampling and internal adjustment. -/
structure Input (f : Zero.Frame G R d) (B : I → V → Bool) (U P : I → Edges V) : Prop where
  rows : Fintype.card I = Scale.rows R
  balanced : ∀ i, Balanced f.A f.k (B i)
  internal : Transfer.Valid f.F (fun i => apart f.F (B i)) U
  counts : ∀ i, (f.X ∩ U i).card = (f.Y ∩ U i).card + f.a*f.r
  cross : Transfer.Valid f.H (fun i => same f.H (B i)) P
  degree : ∀ i x, (deg (P i) x : ℝ) ≤ weight R * per R d
  approx : ∀ i x, |(f.r:ℝ) - deg (U i) x - deg (f.D ∩ P i) x -
    (1-2*f.c)*deg (f.J ∩ P i) x| ≤ 4*tiny R 60*per R d
  expansion : ∀ i a v, Expands
    (induced (f.J ∩ P i) (level f.b a ∩ level (B i) v))
    (level f.b a ∩ level (B i) v) (tiny R 30 * per R d)
  bridges : ∀ i j, i ≠ j → ∀ v w, tiny R 8*((Fintype.card V:ℝ)*per R d) ≤
    (((E f B i v ∩ E f B j w) ∩ P i).card:ℝ)

/-- Only edges originally assigned to ordinary crossing rows enter the loss. -/
def Output (f : Zero.Frame G R d) (P : I → Edges V) : Prop :=
  ∃ Q : Option I → Edges V, Bipartite.Partition G (Shares.allot I f.r f.r₀) Q ∧
    (∑ i, (((P i) \ Q (some i)).card:ℝ)) ≤
      2*tiny R 52 * ((Fintype.card V:ℝ)*d) + ((Fintype.card V:ℝ)*f.r₀)/2

def Conclusion : Prop :=
  ∀ {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P : I → Edges V},
    Input f B U P → Output f P
end

end SpectralFactors.Closeout
