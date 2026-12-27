module

public import OneFactorizations.Sequential.Lower
public import OneFactorizations.Sequential.Analytic

@[expose] public section

/-!
# Assembly: the lower bound and the comparison of logarithms
-/

namespace OneFactorizations.Sequential

theorem stepComparison_of_templates (tpl : Templates) : StepComparison :=
  fun inc nr nc zf => comparison_of_taylor nr nc zf (taylorComparison inc tpl)

end OneFactorizations.Sequential
