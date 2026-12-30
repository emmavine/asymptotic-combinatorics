module

public import PositivePermanents.Noise.Bounds

@[expose] public section

/-! Extrema over admissible arrays are finite at positive orders. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Mixture Filter Real
open scoped Topology

namespace Noise

variable {d n : ℕ} {w W : Weights d n} {δ ρ C ε : ℝ}

theorem errors_nonempty (d : ℕ) (hn : 0 < n) (hr : δ ≤ 1) : (errors d n δ).Nonempty :=
  ⟨_,_,uniform d hn hr,rfl⟩

theorem deficits_nonempty (d : ℕ) (hn : 0 < n) (hr : δ ≤ 1) : (deficits d n δ).Nonempty :=
  ⟨_,_,uniform d hn hr,rfl⟩

theorem values_nonempty (d : ℕ) (hn : 0 < n) (hr : δ ≤ 1) : (values d n δ).Nonempty :=
  ⟨_,_,uniform d hn hr,rfl⟩

theorem errors_bdd (hd : 0 < d) (hn : 0 < n) (δ : ℝ) (hw : IsMaximizer w) :
    BddAbove (errors d n δ) := by
  refine ⟨normalized w n + 1,?_⟩
  rintro _ ⟨W,hW,rfl⟩
  have hh := Extrema.multiplier_range hW.1 hd hn
  exact abs_le.mpr ⟨by linarith [nonnegative hw.1,nonnegative hW.1],
    by linarith [upper hd hn hw hW.1]⟩

theorem deficits_bdd {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (δ : ℝ) :
    BddAbove (deficits d n δ) := by
  refine ⟨1,?_⟩
  rintro _ ⟨W,hW,rfl⟩
  exact max_le (by linarith [(Extrema.multiplier_range hW.1 hd hn).2,nonnegative hW.1]) zero_le_one

theorem values_bdd (d n : ℕ) (δ : ℝ) : BddBelow (values d n δ) := by
  refine ⟨0,?_⟩
  rintro _ ⟨W,hW,rfl⟩
  exact nonnegative hW.1

theorem worst_nonneg (hd : 0 < d) (hn : 0 < n) (hr : δ ≤ 1) (hw : IsMaximizer w) :
    0 ≤ worst d n δ := by
  obtain ⟨x,hx⟩ := errors_nonempty d hn hr
  have hh := le_csSup (errors_bdd hd hn δ hw) hx
  obtain ⟨W,hW,rfl⟩ := hx
  exact (abs_nonneg _).trans hh

theorem shortfall_nonneg (hd : 0 < d) (hn : 0 < n) (hr : δ ≤ 1) :
    0 ≤ shortfall d n δ := by
  obtain ⟨x,hx⟩ := deficits_nonempty d hn hr
  have hh := le_csSup (deficits_bdd hd hn δ) hx
  obtain ⟨W,hW,rfl⟩ := hx
  exact (le_max_right _ _).trans hh

end Noise

end

end PositivePermanents
