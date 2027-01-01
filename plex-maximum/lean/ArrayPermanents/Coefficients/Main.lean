module

public import ArrayPermanents.Coefficients.Extraction
public import ArrayPermanents.Coefficients.Central

@[expose] public section

/-! Combined statements for extraction and for the origin sector. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}


theorem identities (hd : 4 ≤ d) :
    Extraction d ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → Central d α :=
  ⟨extraction (by omega),central hd⟩

end

end ArrayPermanents.Coefficients
