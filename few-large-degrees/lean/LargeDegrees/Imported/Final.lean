module

public import LargeDegrees.Imported.Rep

@[expose] public section

/-!
# `Z_d(H)` = prefactor × (2 · integral over the box + error)
-/

namespace LargeDegrees.Imported

open Finset BoundedDegree BoundedDegree.Local MeasureTheory LargeDegrees.Spectral
open scoped Classical Real ENNReal

noncomputable section

/-- **Localisation, final form.** For `Nd` even, `Z_d(H)` is the prefactor times twice the integral over the box
`|θ_v| ≤ N^(-1/2+ε)`, up to an error at most `exp(-N^ε)` times the Gaussian value `Gm H Λ`
(see `Gm_eq` for its determinant formula). -/
theorem localised_count (ω : ℕ → ℝ) (hω : SlowFunction ω) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s d : ℕ, (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ (s : ℝ) - d →
      Even (N * d) → ∀ H ∈ regs N s, SpecBound H (specT N) →
        ∃ E : ℂ, ‖E‖ ≤ Real.exp (-(N : ℝ) ^ ε) * Gm H (Lam s d) ∧
          (Zf H d : ℂ)
            = (((2 * π) ^ N * ((d : ℝ) / s) ^ (N * d / 2) * (1 - (d : ℝ) / s) ^ (N * (s - d) / 2) : ℝ) : ℂ)⁻¹
              * (2 * (∫ θ in box0 N ((N : ℝ) ^ (-1 / 2 + ε)), Fint H ((d : ℝ) / s) θ ∂cubeM N) + E) := by
  obtain ⟨N₁, h1⟩ := localisation ω hω hε hε4
  refine ⟨max N₁ 16, fun N hN s d hd hsd hpar H hHm hr => ?_⟩
  obtain ⟨hd0, hds, _, hloc⟩ := h1 N (le_trans (le_max_left _ _) hN) s d hd hsd H hHm hr
  have hH : IsRegular H s := (mem_filter.1 hHm).2
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right N₁ 16) hN
  have hNnat : 0 < N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  set a : ℝ := (N : ℝ) ^ (-1 / 2 + ε) with ha
  set l : ℝ := (d : ℝ) / s with hl
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hl0 : 0 < l := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    positivity
  have hl1 : l < 1 := by
    rw [hl, div_lt_one hs0]; exact_mod_cast hds
  have hls : l * s = d := by rw [hl]; field_simp
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  set O := (box0 N a ∪ boxPi N a)ᶜ with hO
  have hdisj : Disjoint (box0 N a) (boxPi N a) := by
    refine Set.disjoint_left.2 fun θ h0 h2 => ?_
    have := (h2 ⟨0, hNnat⟩).trans (h0 ⟨0, hNnat⟩)
    linarith [Real.pi_gt_three]
  have hint := integrable_Fint (N := N) H hl0.le hl1.le
  set E := ∫ θ in O, Fint H l θ ∂cubeM N with hE
  have hsplit : ∫ θ, Fint H l θ ∂cubeM N
      = 2 * (∫ θ in box0 N a, Fint H l θ ∂cubeM N) + E := by
    rw [hE, ← integral_add_compl ((measurableSet_box0 (N := N) a).union (measurableSet_boxPi a)) hint,
      setIntegral_union hdisj (measurableSet_boxPi a) hint.integrableOn hint.integrableOn,
      setIntegral_boxPi hH hl1 hls hpar, two_mul]
  refine ⟨E, ?_, ?_⟩
  · have h2 : ‖E‖ ≤ ∫ θ in O, fmod H l θ ∂cubeM N := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [norm_Fint]
    have h3 : ∫ θ in O, fmod H l θ ∂cubeM N = (∫⁻ θ in O, fE H l θ ∂cubeM N).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun θ => fmod_nonneg H l θ)
        (continuous_fmod H l).aestronglyMeasurable
    have h4 : 0 ≤ Real.exp (-(N : ℝ) ^ ε) * Gm H (Lam s d) :=
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
    have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hloc
    rw [ENNReal.toReal_ofReal h4] at h5
    exact h2.trans (h3 ▸ h5)
  · rw [repr_cube hH hd0 hds hpar, ← hl, hsplit]

end

end LargeDegrees.Imported
