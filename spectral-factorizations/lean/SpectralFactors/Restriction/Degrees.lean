module

public import SpectralFactors.Restriction.Parameters

@[expose] public section

/-! Degree controls and the deterministic covering interface. -/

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

lemma covers : Seed.Cover G U (fun x => R.mass (nbr G x)) k := by
  have hp := b.p0
  have ha := b.a0
  have hk : 0 < k := by linarith [b.kk]
  refine Toss.cover z.simple z.upper b.kk
    (fun x hx => lt_of_lt_of_le (by positivity) (expected_lb b z hx)) b.tt ?_ b.amend
  intro x hx
  exact b.cover.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (expected_lb b z hx) (by positivity)) 2)

lemma degrees :
    Cert P r (fun _ => w) (fun ω =>
      Seed.DegreeControl G U (R.sel U ω) (fun x => R.mass (nbr G x))) := by
  let g (x : V) (ω : P.Outcome) :=
    |((R.sel (nbr G x) ω).card : ℝ) - R.mass (nbr G x)| ≤ p*a/4
  have hv (x : V) (_hx : x ∈ U) :
      Cert P r (fun i => if i ∈ R.uses (nbr G x) then exp (-t) else 0) (g x) := by
    have hc : (R.uses (nbr G x)).card ≤ (d+1)^2*1 := by
      exact (R.uses_card _).trans ((card_nbr z.simple x).le.trans
        ((cap_degree b z x).trans (by nlinarith)))
    have hh := pay_rank b hc
    rw [Nat.cast_one,mul_one] at hh
    have hd : ((nbr G x).card : ℝ) ≤ D := by rw [card_nbr z.simple]; exact z.upper x
    have hp := b.p0
    have ha := b.a0
    refine R.count_cert b.b0 (fun i => (Nat.cast_le.mpr
      (card_le_card (R.bag_mono (z.inside.nbr_sub x) i))).trans (z.blocks i))
      (by positivity) b.tt hh ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd b.b0)
      (by linarith [b.tt] : 0 ≤ 2*t)).trans b.localTest
  apply (all_neighbors z.simple z.inside (cap_degree b z) (cap_block b z) g b.cost hv).imp
  intro ω hω x hx
  rw [R.sel_inter (z.inside.nbr_sub _)]
  have he := expected_lb b z hx
  have h₁ := abs_le.mp (hω x hx)
  constructor <;> linarith only [he,h₁.1,h₁.2]

end Restrict

end

end SpectralFactors
