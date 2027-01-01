module

public import SpectralFactors.Core.Size
public import SpectralFactors.Half.Graphs
public import SpectralFactors.Reach.Apply

@[expose] public section

/-! One simultaneous realization of the first bisection. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Budget Scale Bits

namespace Core

variable {V : Type} [Fintype V] {A S T : Finset V} {R d k a : ℕ}
variable {x y : V} {G H : Edges V} {e : Finset V} {b : V → Bool}

/-- The properties of the first row used in all later choices. -/
structure Initial (G : Edges V) (A : Finset V) (b : V → Bool) (R d k : ℕ) : Prop where
  balance : Balanced A k b
  first : Reach.First (cut G A) b R d
  many : Half.Many A b R
  cross : Half.Split (cut G A) b R d
  left : Half.Split (induced G A) b R d
  right : Half.Split (induced G (univ \ A)) b R d
  count_left : Half.EvenSize (induced G A) b R
  count_right : Half.EvenSize (induced G (univ \ A)) b R

theorem initial [Nonempty V] (f : Base G A R d k a) :
    ∃ b, Initial G A b R d k := by
  have z := f.scale
  have hm := Half.fair_margin (V:=V) z
  have ht := Bits.uniform_total A f.order
  obtain ⟨P,⟨L⟩⟩ := Rows.build Unit f.left_tile f.right_tile hm z.tile_slack ht
  let T := Letters.row L hm ()
  have hp : Reach.Interior R (Half.fair (V:=V)) := by
    intro x v
    cases v <;> simp only [Half.fair,yes,no] <;> linarith only [z.unit_le]
  have hc := f.simple.sub (cut_sub G A)
  have he := Reach.first L z hp hc (f.upper (cut_sub _ _)) f.expansion ()
  have hl := f.simple.induced A
  have hr := f.simple.induced (univ \ A)
  have hh := ((((((he.both (Half.many z T f.order_ge A)).both
    (Half.stars z T hc (f.upper (cut_sub _ _)))).both
    (Half.stars z T hl (f.upper (induced_sub _ _)))).both
    (Half.stars z T hr (f.upper (induced_sub _ _)))).both
    (Half.graphs z T hl (f.upper (induced_sub _ _)))).both
    (Half.graphs z T hr (f.upper (induced_sub _ _))))
  obtain ⟨ω,_,⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩⟩ := hh.exists_pos (by linarith only [f.pay])
  exact ⟨fun x => L.bit () x ω,L.total () ω,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Core

end

end SpectralFactors
