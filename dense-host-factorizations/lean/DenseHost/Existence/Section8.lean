module

public import DenseHost.Inclusion.Final
public import DenseHost.Existence.Main

@[expose] public section

/-!
# Proposition 8.1, without hypothesis
-/

namespace DenseHost

/-- **Proposition 8.1.** -/
theorem section8 : Section8 := section8_of_weak Existence.section7aWeak

end DenseHost
