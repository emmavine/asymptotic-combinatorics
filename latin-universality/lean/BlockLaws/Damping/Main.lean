module

public import BlockLaws.Damping.Product
public import BlockLaws.Damping.Pairs
public import BlockLaws.Damping.Low
public import BlockLaws.Transform.Words

@[expose] public section

/-!
# Damping of tilted transforms and normalized kernels

The real normalization of the kernel is the same at every frequency.
Its modulus at zero frequency is assumed bounded in the final two
corollaries only.
-/

namespace BlockLaws.Damping

open Transform Real

noncomputable section

/-- Damping under a uniformly small real tilt, for a single reference
contrast or for all ordered pairs in the quadratic regime. -/
theorem damping : Transform.Damping := of_scalar scalarDamping

variable {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
    {F : Fin n → Colour k → ι → ℝ} {w t : ι → ℝ} {h H : ℝ} {M : Matrix ι ι ℝ}

theorem low_decay (hr : IsLaw r) (hh : 1 ≤ h) (hm : ∀ c, 1 ≤ h * r c)
    (hc : centred r F) (hw : ∀ z c, |w ⬝ᵥ F z c| ≤ 1/8)
    (hlow : (∀ z c d, |t ⬝ᵥ F z c - t ⬝ᵥ F z d| ≤ 3) ∨ ∃ c, (n:ℝ)/32 ≤ contrast F t c) :
    ‖raw r F w t‖ ≤ ‖raw r F w 0‖ *
      (exp (-ss r F t / 64) + exp (-(n:ℝ) / (128*h^2))) := by
  rcases hlow with ha | ⟨c,hc'⟩
  · exact (damping.all hr hc hw ha).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) (norm_nonneg _))
  · refine (damping.one hr hh hm hw t c).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [exp_le_exp]
    exact (div_le_div_of_nonneg_right (neg_le_neg hc') (by positivity)).trans_eq (by ring)

theorem normalized {b : ℝ} (hb : 0 ≤ b) (hzero : ‖kernel M r F w 0‖ ≤ 2)
    (hd : ‖raw r F w t‖ ≤ ‖raw r F w 0‖ * b) :
    ‖kernel M r F w t‖ ≤ 2 * b := by
  rw [kernel_norm] at hzero ⊢
  exact (mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hzero hb))

theorem low_kernel (hr : IsLaw r) (hh : 1 ≤ h) (hm : ∀ c, 1 ≤ h * r c)
    (hc : centred r F) (hw : ∀ z c, |w ⬝ᵥ F z c| ≤ 1/8)
    (hlow : (∀ z c d, |t ⬝ᵥ F z c - t ⬝ᵥ F z d| ≤ 3) ∨ ∃ c, (n:ℝ)/32 ≤ contrast F t c)
    (hzero : ‖kernel M r F w 0‖ ≤ 2)
    (hss : H^2 / 2 ≤ ss r F t) (hn : H^2 * h^2 ≤ n) :
    ‖kernel M r F w t‖ ≤ 4 * exp (-(H^2)/128) := by
  have he := low_decay hr hh hm hc hw hlow
  have ha : exp (-ss r F t / 64) ≤ exp (-(H^2)/128) :=
    exp_le_exp.mpr (by linarith)
  have hb : exp (-(n:ℝ)/(128*h^2)) ≤ exp (-(H^2)/128) := by
    rw [exp_le_exp,div_le_iff₀ (by positivity : 0 < 128*h^2)]
    linarith
  exact (normalized (by positivity) hzero he).trans (by linarith)

theorem high_kernel (hr : IsLaw r) (hh : 1 ≤ h) (hm : ∀ c, 1 ≤ h * r c)
    (hw : ∀ z c, |w ⬝ᵥ F z c| ≤ 1/8) (hzero : ‖kernel M r F w 0‖ ≤ 2)
    (t : ι → ℝ) (c : Fin k) :
    ‖kernel M r F w t‖ ≤ 2 * exp (-contrast F t c / (4*h^2)) :=
  normalized (exp_pos _).le hzero (damping.one hr hh hm hw t c)

end
end BlockLaws.Damping
