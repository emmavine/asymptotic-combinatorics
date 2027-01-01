module

public import SpectralFactors.Core.Setup

@[expose] public section

/-! Elementary bounds for the oriented maximum cut. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Budget Scale Bits

namespace Core

variable {V : Type} [Fintype V] {A S T : Finset V} {R d k a : ℕ}
variable {x y : V} {G H : Edges V} {e : Finset V} {b : V → Bool}

namespace Base

variable (f : Base G A R d k a)
include f

lemma upper (hh : H ⊆ G) (x : V) : deg H x ≤ d :=
  (deg_mono hh x).trans_eq (f.reg _)

lemma half (x : V) : d ≤ 2*deg (cut G A) x := by
  rw [← f.reg x]
  exact f.max.degrees f.simple x

lemma smaller (x : V) : 2*deg (inner G A) x ≤ d := by
  have hh := inner_degree G A x
  rw [f.reg] at hh
  have := f.half x
  omega

lemma sum_eq : Fintype.card V * d = 2*G.card := f.simple.size f.reg

lemma half_edges : (G.card : ℝ) = (Fintype.card V : ℝ)*d/2 := by
  have he : (Fintype.card V:ℝ)*d = 2*G.card := by exact_mod_cast f.sum_eq
  linarith

lemma total : A.card + (univ \ A).card = Fintype.card V := by
  have := f.left
  have := f.right
  have := f.order
  omega

lemma major : Fintype.card V ≤ 2*A.card := by
  have := f.left
  have := f.order
  omega

lemma inner_near {v : ℝ} (hn : Near G v) : ((inner G A).card : ℝ) ≤ v*G.card :=
  f.max.near hn

lemma deg_base (x : V) : deg (inner G A) x + deg (cut G A) x = d :=
  (inner_degree G A x).trans (f.reg x)

lemma deg_left (hx : x ∈ A) : deg (inner G A) x = deg (induced G A) x := by
  rw [parts f.simple,deg_add (Gap.internal_disjoint f.simple A),
    deg_zero (induced_carried _ (univ \ A)) (x:=x) (by simp [hx]),Nat.add_zero]

lemma deg_right (hx : x ∉ A) : deg (inner G A) x = deg (induced G (univ \ A)) x := by
  rw [parts f.simple,deg_add (Gap.internal_disjoint f.simple A),
    deg_zero (induced_carried _ A) hx,Nat.zero_add]

end Base

end Core

end

end SpectralFactors
