module

public import Mathlib

@[expose] public section

/-! Scalar thresholds for the unscaled and scaled endpoint masses. -/

namespace PositivePermanents.Rates

open Filter Topology

noncomputable section

/-- Both thresholds and both finite-window limits allow arbitrary sequences in [0,1]. -/
def ScalarRates : Prop :=
  ∀ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n ∧ δ n ≤ 1) →
    (Tendsto (fun n : ℕ => (n:ℝ)*(1-δ n)^n) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (n:ℝ)*δ n - Real.log n) atTop atTop) ∧
    (Tendsto (fun n : ℕ => (1-δ n)^n) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (n:ℝ)*δ n) atTop atTop) ∧
    ∀ c : ℝ,
      (Tendsto (fun n : ℕ => (n:ℝ)*δ n - Real.log n) atTop (𝓝 c) →
        Tendsto (fun n : ℕ => (n:ℝ)*(1-δ n)^n) atTop (𝓝 (Real.exp (-c)))) ∧
      (Tendsto (fun n : ℕ => (n:ℝ)*δ n) atTop (𝓝 c) →
        Tendsto (fun n : ℕ => (1-δ n)^n) atTop (𝓝 (Real.exp (-c))))

end

end PositivePermanents.Rates
