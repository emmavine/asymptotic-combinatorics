module

public import LatinPlexes.Series.Analytic

@[expose] public section

/-! Compactness and convergence at each strictly interior parameter. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Series

open Topology Filter

theorem extract {f : ℕ → ℕ → ℝ} (hf : ∀ i, Box (f i)) :
    ∃ g : ℕ → ℝ, Box g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 g) := by
  let s : ℕ → Set ℝ := fun _ => Set.Icc (0:ℝ) 2
  have hc : IsCompact (Set.univ.pi s) := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨g,hg,h⟩ := hc.tendsto_subseq (x:=f) (fun i j _ => hf i j)
  exact ⟨g,fun j => hg j (Set.mem_univ _),h⟩

theorem converge {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hf : ∀ i, Box (f i))
    (hf' : Tendsto f atTop (𝓝 g)) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Tendsto (fun m => value (f m) t) atTop (𝓝 (value g t)) := by
  have hz : 0 ≤ 1 - t^2 := by nlinarith
  have hz' : 1 - t^2 < 1 := by nlinarith
  have hs := (summable_geometric_of_lt_one hz hz').mul_left 2
  unfold value
  refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
  · intro j
    exact (tendsto_pi_nhds.mp hf' j).mul_const _
  · refine Eventually.of_forall fun m j => ?_
    have h := hf m j
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h.1 (pow_nonneg hz _))]
    exact mul_le_mul_of_nonneg_right h.2 (pow_nonneg hz _)

end Series

end

end LatinPlexes
