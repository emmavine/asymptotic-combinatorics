module

public import SpectralFactors.Closeout.Adjustment
public import SpectralFactors.Closeout.Flows
public import SpectralFactors.Closeout.Loss

@[expose] public section

/-! Closing a partition of the crossing and internal edges with a controlled loss. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}

theorem closeout : Conclusion := assemble adjustment routing assembly

/-- Only the original crossing labels are compared with the completed parts. -/
theorem finish [Nonempty V] (h : Input f B U P) :
    ∃ Q : Option I → Edges V, Bipartite.Partition G (Shares.allot I f.r f.r₀) Q ∧
      (∑ i, (((P i) \ Q (some i)).card:ℝ)) ≤
        2*tiny R 52 * ((Fintype.card V:ℝ)*d) + ((Fintype.card V:ℝ)*f.r₀)/2 :=
  closeout h
end

end SpectralFactors.Closeout
