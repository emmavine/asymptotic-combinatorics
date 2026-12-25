module

public import Marginals.Factor.Common
public import Marginals.Checks

@[expose] public section

/-! # Checks of the statement -/

namespace Marginals.Factor
open Finset Marginals.Full

/-- `FactorMainTheorem` with its definitions unfolded: only the vocabulary of `Marginals/Statement.lean` remains. -/
theorem interior_of_main (H : FactorMainTheorem) (c : ℝ) (hc : 0 < c) : ∃ κ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∀ w : Edge N → Fin (N - 1) → ℝ, (∀ e, ∑ j, w e j = 1) → (∀ v j, ∑ e with v ∈ e.1, w e j = 1) →
      (∀ e j, c / N ≤ w e j) → (∀ e j, w e j ≤ κ / Real.log N) →
      ∃ p : OneFactorization N → ℝ, (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧ ∀ e j, ∑ C with C.1 e = j, p C = w e j := by
  obtain ⟨κ, hκ, N₀, H⟩ := H c hc
  exact ⟨κ, hκ, N₀, fun N hN he w h1 h2 hl hu => H N hN he w ⟨h1, h2⟩ hl hu⟩

/-- The hypotheses are consistent: the constant weight satisfies them with `c = 1`, for every `κ > 0` and `N` large. -/
theorem hypotheses_consistent (κ : ℝ) (hκ : 0 < κ) : ∃ N₁ : ℕ, ∀ N ≥ N₁, ∃ w : Edge N → Fin (N - 1) → ℝ, Admissible w ∧
    (∀ e j, 1 / (N : ℝ) ≤ w e j) ∧ ∀ e j, w e j ≤ κ / Real.log N := by
  have h1 := ((isLittleO_log_rpow_atTop one_pos).bound (show 0 < κ / 2 by positivity)).natCast_atTop
  obtain ⟨n₁, h1⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max n₁ 2, fun N hN => ⟨fun _ _ => 1 / ((N : ℝ) - 1), ?_, fun _ _ => ?_, fun _ _ => ?_⟩⟩
  · exact ⟨(factorization_hypotheses_const (by omega)).1, (factorization_hypotheses_const (by omega)).2.1⟩
  all_goals
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    have h3 : (0 : ℝ) < N - 1 := by linarith
  · exact one_div_le_one_div_of_le h3 (by linarith)
  · have h4 := h1 N (by omega)
    have hlog : 0 < Real.log N := Real.log_pos (by linarith)
    rw [Real.rpow_one, Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by linarith)] at h4
    rw [div_le_div_iff₀ h3 hlog]
    nlinarith

/-- `K_4` has six one-factorizations with named colours. -/
theorem card_four : (univ.filter fun C : Edge 4 → Fin 3 => ∀ e f : Edge 4, e ≠ f → (∃ v, v ∈ e.1 ∧ v ∈ f.1) → C e ≠ C f).card = 6 := by
  decide +kernel

end Marginals.Factor
