module

public import SpectralFactors.Zero.Move
public import SpectralFactors.Core.Bridge

@[expose] public section

/-! A joint frame for the remaining internal graphs and the crossing graph. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits

namespace Zero

variable {V : Type} [Fintype V] {G : Edges V} {e : Finset V} {b : V → Bool}
variable {d R r r₀ k a : ℕ} {c N : ℝ} {C : Bool → Edges V}
variable {A : Finset V}

/-- The oriented maximum cut, its first bisection and the internal reserve. -/
structure Frame (G : Edges V) (R d : ℕ) where
  A : Finset V
  b : V → Bool
  k : ℕ
  a : ℕ
  r : ℕ
  r₀ : ℕ
  c : ℝ
  j : ℕ
  L : Edges V
  M : Edges V
  base : Core.Base G A R d k a
  initial : Core.Initial G A b R d k
  plan : Plan R d r r₀ c
  quota : Quota R c (induced G (univ \ A)).card j
  left : Selected (induced G A) b R d (j+a*r₀) c L
  right : Selected (induced G (univ \ A)) b R d j c M

theorem construct [Nonempty V] (f : Core.Base G A R d k a) :
    Nonempty (Frame G R d) := by
  obtain ⟨b,hb⟩ := Core.initial f
  obtain ⟨r,r₀,c,p⟩ := Shares.plan f.scale
  obtain ⟨j,hj,hj'⟩ := quotas p f.diff
  obtain ⟨L,hl⟩ := select p (f.simple.induced A) (f.upper (induced_sub _ _))
    hb.left hb.count_left hj'
  obtain ⟨M,hm⟩ := select p (f.simple.induced (univ \ A)) (f.upper (induced_sub _ _))
    hb.right hb.count_right hj
  exact ⟨⟨A,b,k,a,r,r₀,c,j,L,M,f,hb,p,hj,hl,hm⟩⟩

namespace Frame

variable (f : Frame G R d)

def B := univ \ f.A
def H := cut G f.A
def D := apart f.H f.b
def J := same f.H f.b
def Z := f.L ∪ f.M
def X := induced G f.A \ f.L
def Y := induced G f.B \ f.M
def F := f.X ∪ f.Y

include f

lemma scale : Large R d := f.base.scale
lemma simple : Simple G := f.base.simple
lemma subH : f.H ⊆ G := cut_sub _ _
lemma subX : f.X ⊆ induced G f.A := sdiff_subset
lemma subY : f.Y ⊆ induced G f.B := sdiff_subset
lemma subD : f.D ⊆ f.H := apart_sub _ _
lemma subJ : f.J ⊆ f.H := same_sub _ _
lemma subL : f.L ⊆ induced G f.A := f.left.sub
lemma subM : f.M ⊆ induced G f.B := f.right.sub
lemma subZ : f.Z ⊆ Core.inner G f.A := by
  rw [Core.parts f.simple]
  exact union_subset_union f.subL f.subM
lemma subF : f.F ⊆ Core.inner G f.A := by
  rw [Core.parts f.simple]
  exact union_subset_union f.subX f.subY

lemma inX : f.X ⊆ G := f.subX.trans (induced_sub _ _)
lemma inY : f.Y ⊆ G := f.subY.trans (induced_sub _ _)
lemma inF : f.F ⊆ G := f.subF.trans (Core.inner_sub _ _)
lemma inZ : f.Z ⊆ G := f.subZ.trans (Core.inner_sub _ _)
lemma inD : f.D ⊆ G := f.subD.trans f.subH
lemma inJ : f.J ⊆ G := f.subJ.trans f.subH

lemma disj : Disjoint (induced G f.A) (induced G f.B) := Gap.internal_disjoint f.simple _
lemma splitF : Disjoint f.X f.Y := f.disj.mono f.subX f.subY
lemma splitZ : Disjoint f.L f.M := f.disj.mono f.subL f.subM
lemma splitH : Disjoint f.J f.D := sdiff_disjoint
lemma coverH : f.J ∪ f.D = f.H := Bits.partition _ _
lemma diffF : f.X.card = f.Y.card + f.a*(rows R*f.r) := by
  rw [X,Y,card_sdiff_of_subset f.subL,card_sdiff_of_subset f.subM,f.left.size,f.right.size]
  exact residual f.plan f.base.diff f.quota

end Frame

end Zero

end

end SpectralFactors
