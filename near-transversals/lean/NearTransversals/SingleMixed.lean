module

public import NearTransversals.SingleExpansion
public import NearTransversals.SingleProfileBound
public import NearTransversals.SingleAssembly
public import NearTransversals.ChoiceParameters

@[expose] public section

/-! Decay from the free letters for each nonconstant axis. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n k d : ℕ} {u : Point n} {lam : ℝ} {E : System n} {s : Savings} {p : Parameters}

theorem mixed_decay (hp : AdmissibleParameters s p) (hE : IsSteiner E) (hk : k < n/3)
    (hu : Uniform u) (hz : ZeroMeans u) (hf : Stationary (incidence E) u lam)
    (hl : 1-p.ε ≤ lam) (hd : d ≤ 4) (hd' : d ≤ n-3*k) :
    ‖contribution (incidence E) k p.α u‖ ≤ p.C / (Real.sqrt n)^d := by
  rw [mixed_eq hE hf hu hz hk]
  exact (series_bound hE (hf.frame (by omega)) hp.fits hl hk hd hd').trans
    (div_le_div_of_nonneg_right hp.mixed (by positivity))

theorem mixed (hp : AdmissibleParameters s p) : Mixed p := by
  intro n _ E hE _ k hk u hu hz hpeak
  have he (d : ℕ) := mixed_decay (d := d) hp hE hk hu hz hpeak.2 hpeak.1.2
  apply refined_piece
  · have hb := he (d := 3) (by decide) (by omega)
    rwa [pow_succ,Real.sq_sqrt (by positivity)] at hb
  · intro hh
    have hb := he 4 (le_refl 4) hh
    rwa [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)] at hb

end

end NearTransversals.OneBlock
