module

public import GrayFine.Defs
public import GrayFine.Equivalence

/-!
# The skeleton of the proof

Every step of the paper is a named proposition. The theorem follows from them. A step that depends on earlier ones is
stated as an implication, so that the steps can be proved independently.
-/

@[expose] public section

open SimpleGraph Finset

namespace GrayFine

/-- Lemma 3.3 follows from Proposition 3.1, by local reflection. -/
def HoledStep : Prop := PerfectMatchingLower → PerfectMatchingUpper → HoledUpper

/-- Proposition 7.1 follows from Lemmas 3.4, 5.1, 5.2 and Proposition 6.1. -/
def CountStep : Prop := Capacity → Saturation → Room → Completion → LayerCount

/-- Section 8 follows from Lemma 3.3. -/
def CycleStep : Prop := HoledUpper → FewCycles

/-- Proposition 2.2 follows from Proposition 7.1 and Section 8. -/
def LayerStep : Prop := LayerCount → FewCycles → OneLayer

/-- The estimates of Section 10, with Lemma 9.1. -/
def FinalStep : Prop := Contacts → OneLayer → Gluing → LowerBound

/-- The upper bound of the theorem follows from Proposition 3.1. -/
def UpperStep : Prop := PerfectMatchingUpper → UpperBound

/-- **The theorem follows from the steps.** -/
theorem main_of_steps
    (h₁ : PerfectMatchingUpper) (h₂ : PerfectMatchingLower) (h₃ : HoledStep) (h₄ : Capacity)
    (h₅ : Contacts) (h₆ : Saturation) (h₇ : Room) (h₈ : Completion) (h₉ : CountStep) (h₁₀ : CycleStep)
    (h₁₁ : LayerStep) (h₁₂ : Gluing) (h₁₃ : FinalStep) (h₁₄ : UpperStep) :
    Statement.MainTheorem ∧ Statement.RootEstimate := by
  have hlo : LowerBound :=
    h₁₃ h₅ (h₁₁ (h₉ h₄ h₆ h₇ h₈) (h₁₀ (h₃ h₂ h₁))) h₁₂
  have hmain : Statement.MainTheorem := by
    obtain ⟨C₁, n₁, hl⟩ := hlo
    obtain ⟨C₂, n₂, hu⟩ := h₁₄ h₁
    refine ⟨max C₁ C₂, max (max n₁ n₂) 1, fun n hn => ?_⟩
    have hn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn₂ : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn₃ : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    rw [Statement.H_eq]
    constructor
    · refine le_trans ?_ (hl n hn₁)
      gcongr
      exact le_max_left _ _
    · refine (hu n hn₂).trans ?_
      have : 0 ≤ Real.log n := Real.log_nonneg hn₃
      gcongr
      exact le_max_right _ _
  exact ⟨hmain, Statement.rootEstimate_of_main hmain⟩

end GrayFine
