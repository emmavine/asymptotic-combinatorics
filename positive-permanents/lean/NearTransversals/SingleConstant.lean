module

public import NearTransversals.SingleCenter
public import NearTransversals.MatchWeights
public import NearTransversals.ChoiceParameters

@[expose] public section

/-! Evaluation of the constant sector on a single alphabet. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Reveal

variable {n k : ℕ} {s : Savings} {p : Parameters} {E : System n}

theorem third_bounds (p : Parameters) (n : ℕ) :
    ((⌊p.α*n⌋₊/3 : ℕ):ℝ) ≤ 3*p.α*n ∧ p.α*n ≤ 3*(((⌊p.α*n⌋₊/3 : ℕ):ℝ)+1) := by
  constructor
  · exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (floor_cut_bounds p n).1
  · refine (Nat.lt_floor_add_one (p.α*n)).le.trans ?_
    exact_mod_cast (show ⌊p.α*n⌋₊+1 ≤ 3*(⌊p.α*n⌋₊/3+1) by omega)

theorem triple_leading (n k : ℕ) :
    Real.exp (linearRate n k 2 - quadraticRate n k 6/2) = main n k := by
  rw [main,linearRate,quadraticRate]
  congr 1
  ring

theorem center_bound (hE : IsSteiner E) (hk : k < n/3) (hs : s.Fits p.α p.ε) :
    ‖contribution (incidence E) k p.α (center n) - (main n k:ℂ)‖ ≤
      constantCost s p.α / n := by
  obtain ⟨hl,hu⟩ := third_bounds p n
  rw [center_series hE hk,← triple_leading]
  exact (triple_source hE (by omega)).estimate hs p.alpha_pos p.epsilon_pos.le
    (by omega) hl hu

theorem constant (hp : AdmissibleParameters s p) : Constant p := by
  intro n _ E hE _ k hk
  exact (center_bound hE hk hp.fits).trans (div_le_div_of_nonneg_right hp.main (Nat.cast_nonneg _))

end

end NearTransversals.OneBlock
