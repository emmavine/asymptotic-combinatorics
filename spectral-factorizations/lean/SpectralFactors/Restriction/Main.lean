module

public import SpectralFactors.Restriction.Test

@[expose] public section

/-! Preserving edge expansion under simultaneous vertex restrictions. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Restrict

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G : Edges V} {U T S K : Finset V} {x y : V} {d j : ℕ}
variable {R : Sample P V} {w D a B p q h k t : ℝ}

/-- A common product may contain many such restrictions, with other tests:
their per-coordinate budgets simply add. -/
theorem expansion (b : Rules d r w D a B p q h k t) (z : Input G U R D a B p q) :
    Cert P r (fun _ => 2*w)
      (fun ω => Expands (induced G (R.sel U ω)) (R.sel U ω) h) := by
  let m (x : V) := R.mass (nbr G x)
  let g (S : Finset V) (ω : P.Outcome) := Seed.Pass G U (R.sel U ω) m k h S
  have ht := all_seeds z.simple (cap_degree b z) b.size (cap_block b z) g b.cost b.ww
    (fun _ _ hj => seed_pass b z hj.1)
  apply (((degrees b z).both ht).mono (c := fun _ => 2*w) (fun _ => by linarith)).imp
  intro ω hω
  exact Seed.criterion z.simple (R.sel_sub U ω) b.h0 (by linarith [b.kk] : 0 < k)
    (fun _ hx => b.minGap.trans (expected_lb b z hx)) (covers b z) hω.1 hω.2

end Restrict

end

end SpectralFactors
