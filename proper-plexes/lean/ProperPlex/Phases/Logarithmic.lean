module

public import ProperPlex.Phases.Small
public import ProperPlex.Phases.Symmetric
public import ProperPlex.Phases.LogParameters
import Mathlib.Tactic.Linarith

/-! # Packing at logarithmically enlarged energy -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Phases

variable {n : ℕ} {K : ℝ}

theorem phaseOrder_le_phaseLogOrder (K : ℝ) : phaseOrder ≤ phaseLogOrder K :=
  le_max_left _ _

namespace Phases.Slice

variable {V E : Type} [Fintype V] [Fintype E] {A : E → Finset V} {ok : ℕ → Prop}
    {Γ : Gauges A ok} (s : Slice n A Γ)

include s in
theorem logPacking (hK : 1 ≤ K) (hn : phaseLogOrder K ≤ n) :
    LogPacking phaseC K (phaseLogC K) n A Γ := by
  intro I _ θ he hs
  obtain ⟨r, hr, hrn, ht, hl⟩ := log_degree hK hn
  have hn' := (phaseOrder_le_phaseLogOrder K).trans hn
  have hn'' : 2 ≤ n := le_trans (by decide : 2 ≤ phaseOrder) hn'
  have hC := phaseC_pos
  have hT : 0 ≤ phaseC * (4 * (K * n * Real.log n) + 1) := by
    have : 0 ≤ Real.log n := zero_le_one.trans (log_lower hn')
    have : 0 ≤ K := zero_le_one.trans hK
    positivity
  exact log_card_bound hn'' hl
    (symmetric_packing (s.samples θ) (s.samples_norm θ) (by omega) hT
      (s.samples_corr θ he hs) r (power_threshold hr hrn hT ht))

end Phases.Slice

theorem IsLatin.logPacking {L : Square n} (hL : IsLatin L) (hK : 1 ≤ K)
    (hn : phaseLogOrder K ≤ n) : LogPacking phaseC K (phaseLogC K) n (latin L) (latinGauges L) :=
  have hn' := (phaseOrder_le_phaseLogOrder K).trans hn
  (hL.phaseSlice (lt_of_lt_of_le (by decide : 0 < phaseOrder) hn') 0).logPacking hK hn

theorem IsSteiner.logPacking {B : System n} (hB : IsSteiner B) (hK : 1 ≤ K)
    (hn : phaseLogOrder K ≤ n) :
    LogPacking phaseC K (phaseLogC K) n (steiner B) (steinerGauges hB) :=
  (hB.phaseSlice ((phaseOrder_le_phaseLogOrder K).trans hn)).logPacking hK hn

end ProperPlex

end
