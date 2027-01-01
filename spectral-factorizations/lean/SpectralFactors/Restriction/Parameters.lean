module

public import SpectralFactors.Restriction.Family
public import SpectralFactors.Vertex.Support
public import SpectralFactors.Cover.Choice

@[expose] public section

/-! Explicit parameters for simultaneous restrictions. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Restrict

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G : Edges V} {U T S K : Finset V} {x y : V} {d j : ℕ}
variable {R : Sample P V} {w D a B p q h k t : ℝ}

/-- Sufficient inequalities for an expansion certificate.
The integer d bounds degrees and block sizes, D is the degree scale,
a is the input expansion in edges per vertex, h is the output expansion. -/
structure Rules (d : ℕ) (r w D a B p q h k t : ℝ) : Prop where
  degree : D ≤ d
  cap : B ≤ d
  size : 1 ≤ d
  b0 : 0 ≤ B
  d0 : 0 < D
  p0 : 0 < p
  a0 : 0 < a
  h0 : 0 < h
  rr : 0 ≤ r
  kk : 1 ≤ k
  tt : 1 ≤ t
  cost : 2 * (((d:ℝ)+1)^10 * exp (-t)) ≤ w
  ww : w ≤ 1
  pay : 2*r*((d:ℝ)+1)^2 ≤ t
  collision : 2*B ≤ a
  minGap : 64*h ≤ p*a
  degreeGap : 32*h ≤ D
  gap : 64*h*q ≤ p^2*a
  amend : 4*k*D*exp (-(2*t)) ≤ 1
  cover : 2*t*D ≤ (p*a/(12*k))^2
  localTest : 2*t*(B*D) ≤ (p*a/4)^2
  boundaryTest : 18*t*B*D^3 ≤ h^2*k*(p*a)

/-- The hypotheses on the graph and on the draw. -/
structure Input (G : Edges V) (U : Finset V) (R : Sample P V) (D a B p q : ℝ) : Prop where
  simple : Simple G
  inside : Carried G U
  upper : ∀ x, (deg G x : ℝ) ≤ D
  lower : ∀ x ∈ U, a ≤ deg G x
  expansion : Expands G U a
  blocks : ∀ i, ((R.bag U i).card : ℝ) ≤ B
  density : ∀ x ∈ U, p ≤ R.density x ∧ R.density x ≤ q

variable (b : Rules d r w D a B p q h k t)

include b in
lemma cap_degree (z : Input G U R D a B p q) (x : V) : deg G x ≤ d :=
  Nat.cast_le.mp ((z.upper x).trans b.degree)

include b in
lemma cap_block (z : Input G U R D a B p q) (i : P.ι) : (R.bag U i).card ≤ d :=
  Nat.cast_le.mp ((z.blocks i).trans b.cap)

include b in
lemma expected_lb (z : Input G U R D a B p q) (hx : x ∈ U) :
    p*a ≤ R.mass (nbr G x) := by
  have hh := (R.interval (S:=nbr G x) (fun y hy => z.density y (z.inside.nbr_sub x hy))).1
  rw [card_nbr z.simple x] at hh
  exact (mul_le_mul_of_nonneg_left (z.lower x hx) b.p0.le).trans hh

include b in
lemma pay_rank {n : ℕ} (hm : n ≤ (d+1)^2*j) : 2*r*n ≤ t*j := by
  have hcast : (n : ℝ) ≤ ((d:ℝ)+1)^2*j := by exact_mod_cast hm
  apply (mul_le_mul_of_nonneg_left hcast (by linarith [b.rr] : 0 ≤ 2*r)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right b.pay (Nat.cast_nonneg _)

include b in
lemma variance (hj : 0 < j) (hs : p*a*T.card ≤ 6*k*(D*j)) :
    2*(t*j)*(6*B*D^2*T.card) ≤ (2*h*k*j)^2 := by
  have ht := b.tt
  have hk := b.kk
  have hB := b.b0
  have hd := b.d0
  have ha := b.a0
  have hp := b.p0
  apply le_of_mul_le_mul_left _ (show 0 < p*a by positivity)
  have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ 12*t*j*B*D^2 by positivity)
  have hu := mul_le_mul_of_nonneg_right b.boundaryTest (show 0 ≤ 4*k*(j:ℝ)^2 by positivity)
  linarith only [he,hu]

end Restrict

end

end SpectralFactors
