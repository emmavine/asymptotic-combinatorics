module

public import SpectralFactors.Skeleton
public import SpectralFactors.Graph.Boundary

@[expose] public section

/-! The bipartite double cover and lifts of a bisection. -/

namespace SpectralFactors.Double

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type}

/-- Both copies of each vertex. -/
def tube (U : Finset V) : Finset (V × Bool) := U ×ˢ univ

def arc (x y : V) : Finset (V × Bool) := link (x,false) (y,true)

/-- The two edges above each ordinary edge. -/
def sheet (e : Finset V) : Edges (V × Bool) :=
  e.biUnion fun x => (e.erase x).image (arc x)

def copies (G : Edges V) : Edges (V × Bool) := G.biUnion sheet

def project (e : Finset (V × Bool)) : Finset V := e.image Prod.fst

/-- Select the first copy on one side and the second on the other. -/
def embed (A : Finset V) (x : V) : V × Bool := (x, if x ∈ A then false else true)

def transversal (U A : Finset V) : Finset (V × Bool) := U.image (embed A)

def LowerBound : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {d : ℕ} {u : ℝ},
    Simple G → Regular G d → 0 < u → u ≤ 1 →
    Expands G univ (u*d/2) → ¬ Near G u →
      Expands (copies G) univ (u^2*d/8)

def Descent : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {U : Finset V} {b : ℝ},
    Simple G → Carried G U → Expands (copies G) (tube U) b → Expands G U b

def Transfer : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {U A : Finset V} {b : ℝ},
    Simple G → Carried G U →
    Expands (induced (copies G) (transversal U A)) (transversal U A) b →
    Expands (cut G A) U b
end

end SpectralFactors.Double
