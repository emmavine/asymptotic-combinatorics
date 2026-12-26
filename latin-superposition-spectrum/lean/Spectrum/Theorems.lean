module

public import Spectrum.Assembly.Main

/-!
# The theorems
-/

@[expose] public section

namespace Spectrum

/-- **Theorem A.** -/
theorem theoremChi : TheoremChi := chi_of results

/-- **Remark 1.1 of the article**, and the values `n` and `n + 6`. -/
theorem theoremWeak : TheoremWeak := weak_of results

/-- **Corollary C**, with the theorem of Kang, Kühn, Methuku and Osthus as a hypothesis. -/
theorem theoremStrong : TheoremStrong := strong_of results

/-- **Theorem B.** -/
theorem theoremSharp : TheoremSharp := sharp

/-- The general form: any exponent for which the partial transversals are known. -/
theorem theoremGeneral : ∃ C : ℝ, ∀ e : ℝ, Transversals e → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ J : Fin n → Fin n → Fin n, IsLatin J → ∀ r : ℕ, n + 8 ≤ r →
      (r : ℝ) ≤ (n : ℝ) ^ 2 - C * n * ((n : ℝ) ^ e + Real.sqrt (n * Real.log n)) → Value J r :=
  general_of results

end Spectrum
