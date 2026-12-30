module

public import SteinerMatchings.Laws.Forms
public import SteinerMatchings.Design.Genuine
public import SteinerMatchings.Design.Count

@[expose] public section

/-! Completed densities, the genuine law and exact extraction for Steiner systems. -/

namespace SteinerMatchings.Design

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n d : ℕ} {E : System n}

/-- The completed density has nonnegative entries and all line sums equal to the order. -/
theorem balanced (hd : 4 ≤ d) (hn : d ≤ n) (hE : IsDesign d E) :
    Laws.Balanced (Laws.completion d E) :=
  completion_balanced hn hE

/-- Slot permutations preserve the completed density. -/
theorem symmetric (hd : 4 ≤ d) (hn : d ≤ n) (hE : IsDesign d E) :
    Laws.Symmetric (Laws.completion d E) :=
  completion_symmetric d E

/-- The ordered blocks induce sampling without replacement on every proper marginal. -/
theorem genuine (hd : 4 ≤ d) (hn : d ≤ n) (hE : IsDesign d E) :
    DistinctLaw (Laws.genuine d E) :=
  genuine_law (by omega) hn hE

/-- The normalized Gaussian pairing gives the exact matching ratio after deleting any set. -/
theorem extraction (hd : 4 ≤ d) (hn : d ≤ n) (hE : IsDesign d E)
    (D : Finset (Fin n)) (k h : ℕ) (hk : d * k + h + D.card = n) :
    Localization.bracket (n - D.card) (Laws.power (Laws.completion d E) k h) (Laws.test D) =
      (((count E D k : ℝ) / mainTerm d n D.card k : ℝ) : ℂ) :=
  extraction_of hk (integrated _ (by omega) D hk) (counted (by omega) hE D hk)

end

end SteinerMatchings.Design
