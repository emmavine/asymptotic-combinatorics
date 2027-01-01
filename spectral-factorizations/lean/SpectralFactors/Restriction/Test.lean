module

public import SpectralFactors.Restriction.Degrees

@[expose] public section

/-! Cost of a fixed connected seed. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Restrict

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G : Edges V} {U T S K : Finset V} {x y : V} {d j : ℕ}
variable {R : Sample P V} {w D a B p q h k t : ℝ}

variable (b : Rules d r w D a B p q h k t) (z : Input G U R D a B p q)
include b z

lemma seed_pass (hj : S.Nonempty) :
    Cert P r (fun i => if i ∈ R.uses (area G U S d) then exp (-(t * S.card)) else 0)
      (fun ω => Seed.Pass G U (R.sel U ω) (fun x => R.mass (nbr G x)) k h S) := by
  let m (x : V) := R.mass (nbr G x)
  let K := Seed.region G U m k S
  let T := Seed.side U K
  let Y := area G U S d
  have hp := b.p0
  have ha := b.a0
  have hh := b.h0
  have hk : 0 < k := by linarith [b.kk]
  have hc : K ⊆ S.biUnion (nbr G) := Seed.region_close fun x hx =>
    (show 0 < p*a by positivity).trans_le (expected_lb b z hx)
  have hu : K ⊆ U := Seed.region_sub
  have hs : T ⊆ U := Seed.side_sub hu
  obtain ⟨hy,hz⟩ := region_area z.inside z.simple (cap_degree b z) hc hu
  have ht : 1 ≤ t*(S.card : ℝ) :=
    one_le_mul_of_one_le_of_one_le b.tt (by exact_mod_cast card_pos.mpr hj)
  have hpay := pay_rank b ((R.uses_card Y).trans
    (area_size z.simple (cap_degree b z) b.size U S))
  have hsize : p*a*T.card ≤ 6*k*(D*S.card) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Seed.side_card U K)) (by positivity)).trans
      (Seed.region_card (P:=S) z.simple z.upper (fun x hx => expected_lb b z hx) hk.le)
  have hpos : 0 < 2*h*k*(S.card : ℝ) := by have := card_pos.mpr hj; positivity
  apply (R.one_test z.simple z.inside z.blocks b.b0 hp.le z.density z.upper b.degreeGap
    z.expansion b.collision hh.le b.gap hs (Seed.side_small hu) Y hy hz ht hpay
    hpos (variance b (card_pos.mpr hj) hsize)).imp
  intro ω hω
  change 32*h*(R.sel T ω).card ≤ R.wall G T ω + 2*h*k*S.card at hω
  rw [R.wall_eq z.inside, ← R.sel_inter hs] at hω
  change 32*h*(T ∩ R.sel U ω).card ≤
    (cut (induced G (R.sel U ω)) (K ∩ R.sel U ω)).card + 2*h*k*S.card
  rw [Seed.side_cut (K:=K) z.simple (R.sel_sub U ω)] at hω
  exact hω

end Restrict

end

end SpectralFactors
