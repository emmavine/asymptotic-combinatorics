module

public import RuskeySavage.Statements.CircuitsAndSquares
public import RuskeySavage.Tools.Removal

@[expose] public section

/-!
# The removal proposition, as stated in `Statements/CircuitsAndSquares.lean`
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology Proofs

/-- **The removal proposition** as stated in `RuskeySavage/Statements/CircuitsAndSquares`. -/
theorem toolRemoval : ToolRemoval := by
  intro a B C₅ ha hB hC₅
  set j := ⌊2 * ((B + max 1 C₅ + 6) + 1) / a⌋₊ + 1 with hj
  refine ⟨j + 1, fun c₀ hc => ?_⟩
  set K := 16 * (j : ℝ) ^ 2 * c₀ + 8 * j * c₀ + 2 * c₀ with hK
  set ε : ℕ → ℝ := fun n => K * (n : ℝ) ^ (-a) + 16 * (n : ℝ)⁻¹ with hε
  have hlim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    simpa using (h1.const_mul K).add (h2.const_mul 16)
  refine ⟨ε, hlim, ?_⟩
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (((hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
    (hcast.eventually_ge_atTop ((8 * j * 4 : ℝ) ^ ((j : ℝ) / 2)))).and
    (hcast.eventually_ge_atTop (3 * c₀ + 2)))
  refine ⟨n₀, fun n hn α _ _ pos E Y S E₁ E₂ hfib hadj hY hdeg hsm hgap hbal hloc hfew hfd => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn₀ n hn
  exact removal_core (n := n) (a := a) (B := B) (C₅ := C₅) (c₀ := c₀)
    ⟨fun x => by convert hfib x, hadj, hY, hdeg, hsm, hbal, hloc, hfew, hfd⟩ ha hB hc hj h2 h3 hgap
    rfl h1

end Combined
