module

public import ProperPlex.Phases.Equivalence
public import ProperPlex.Phases.Sublevels

/-! # Uniform phase separation and packing for the two incidence structures -/

@[expose] public section

noncomputable section

namespace ProperPlex

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {A : E → Finset V} {ok : ℕ → Prop}

/-- Bundle of estimates at one order. The logarithmic threshold may depend on K. -/
structure PhaseBounds (C c : ℝ) (D : ℝ → ℝ) (N : ℝ → ℕ)
    (n : ℕ) (A : E → Finset V) (Γ : Gauges A ok) : Prop where
  small : SmallPacking C c n A Γ
  log : ∀ {K : ℝ}, 1 ≤ K → N K ≤ n → LogPacking C K (D K) n A Γ
  short : ShortClose C c n A Γ
  trans : CloseTrans C c n A Γ

theorem Phases.Slice.bounds {Γ : Gauges A ok} (s : Phases.Slice n A Γ) (hn : phaseOrder ≤ n) :
    PhaseBounds phaseC phasec phaseLogC phaseLogOrder n A Γ where
  small := s.smallPacking hn
  log := fun hK hN => s.logPacking hK hN
  short := s.shortClose hn
  trans := s.closeTrans hn

namespace IsLatin

variable {L : Square n} (hL : IsLatin L) (hn : phaseOrder ≤ n)
include hL hn

theorem phaseBounds :
    PhaseBounds phaseC phasec phaseLogC phaseLogOrder n (latin L) (latinGauges L) :=
  (hL.phaseSlice (lt_of_lt_of_le (by decide : 0 < phaseOrder) hn) 0).bounds hn

theorem shortClose : ShortClose phaseC phasec n (latin L) (latinGauges L) :=
  (hL.phaseBounds hn).short

theorem closeTrans : CloseTrans phaseC phasec n (latin L) (latinGauges L) :=
  (hL.phaseBounds hn).trans

end IsLatin

namespace IsSteiner

variable {B : System n} (hB : IsSteiner B) (hn : phaseOrder ≤ n)
include hB hn

theorem phaseBounds :
    PhaseBounds phaseC phasec phaseLogC phaseLogOrder n (steiner B) (steinerGauges hB) :=
  (hB.phaseSlice hn).bounds hn

theorem shortClose : ShortClose phaseC phasec n (steiner B) (steinerGauges hB) :=
  (hB.phaseBounds hn).short

theorem closeTrans : CloseTrans phaseC phasec n (steiner B) (steinerGauges hB) :=
  (hB.phaseBounds hn).trans

end IsSteiner

/-- All constants and thresholds can be chosen independently of the incidence structure. -/
theorem uniform_phase_bounds :
    ∃ (C c : ℝ) (n₀ : ℕ) (D : ℝ → ℝ) (N : ℝ → ℕ), 0 < C ∧ 0 < c ∧ 1 ≤ n₀ ∧
      (∀ K : ℝ, 1 ≤ K → 0 < D K ∧ n₀ ≤ N K) ∧
      (∀ n ≥ n₀, c * n ≤ c * (n : ℝ) ^ 2 ∧
        (∀ K : ℝ, 1 ≤ K → N K ≤ n → K * n * Real.log n ≤ c * (n : ℝ) ^ 2) ∧
        (∀ L : Square n, IsLatin L → PhaseBounds C c D N n (latin L) (latinGauges L)) ∧
        (∀ B : System n, ∀ hB : IsSteiner B,
          PhaseBounds C c D N n (steiner B) (steinerGauges hB))) :=
  ⟨phaseC, phasec, phaseOrder, phaseLogC, phaseLogOrder, phaseC_pos, phasec_pos, by decide,
    fun K hK => ⟨phaseLogC_pos hK, phaseOrder_le_phaseLogOrder K⟩,
    fun n hn => ⟨phase_linear_le_quadratic n, fun _ hK hN => phase_log_le_quadratic hK hN,
      fun _ hL => hL.phaseBounds hn, fun _ hB => hB.phaseBounds hn⟩⟩

end ProperPlex

end
