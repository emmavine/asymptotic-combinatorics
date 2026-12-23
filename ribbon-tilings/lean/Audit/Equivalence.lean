module

public import Audit.Statement
public import RibbonTilings

/-!
# The statements of `Audit/Statement.lean`, proved from the library

The library counts tilings with a finite set of tilings, the statements with `Set.ncard`. The two counts agree.
-/

@[expose] public section

open scoped Real Topology

namespace RibbonStatement

lemma tilingCount_eq (n : ℕ) (R : Finset Cell) : tilingCount n R = RibbonTilings.tilingCount n R := by
  unfold tilingCount RibbonTilings.tilingCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext T
  exact RibbonTilings.mem_tilings.symm

lemma entropyPerTile_eq (n : ℕ) (R : Finset Cell) :
    entropyPerTile n R = RibbonTilings.entropyPerTile n R := by
  unfold entropyPerTile RibbonTilings.entropyPerTile
  rw [tilingCount_eq]

lemma tau_eq : tau = RibbonTilings.tau := by
  funext n
  unfold tau RibbonTilings.tau RibbonTilings.regionValues
  simp only [tilingCount_eq, entropyPerTile_eq]

lemma mu_eq : mu = RibbonTilings.mu := by
  funext n
  unfold mu RibbonTilings.mu RibbonTilings.rectValues
  simp only [tilingCount_eq, entropyPerTile_eq]
  rfl

lemma U_eq : U = RibbonTilings.U := rfl

/-- The finite bounds. -/
theorem finiteBounds : FiniteBounds := by
  refine ⟨fun n hn R hR => ?_, fun n hn => ?_⟩
  · rw [entropyPerTile_eq]
    exact RibbonTilings.entropyPerTile_le n (by omega) R hR
  · rw [mu_eq, tau_eq]
    exact ⟨RibbonTilings.logb_le_mu' n hn, RibbonTilings.mu_le_tau n (by omega),
      RibbonTilings.tau_le n (by omega), RibbonTilings.U_lt_log n hn⟩

/-- The explicit lower bound. -/
theorem explicitLowerBound : ExplicitLowerBound := by
  intro n hn
  rw [mu_eq]
  exact RibbonTilings.log_le_mu n hn

/-- The two limits. -/
theorem limits : Limits := by
  unfold Limits
  rw [tau_eq, mu_eq]
  exact ⟨RibbonTilings.tendsto_tau, RibbonTilings.tendsto_mu⟩

end RibbonStatement
