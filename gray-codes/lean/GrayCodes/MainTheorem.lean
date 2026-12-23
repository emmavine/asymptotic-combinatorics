module

public import GrayCodes.ConditionalTheorem
public import GrayCodes.Bregman
public import GrayCodes.VanDerWaerden

@[expose] public section

/-!
# The main theorem, without hypotheses

The two classical bounds assumed in `GrayCodes/ConditionalTheorem.lean` are proved in `GrayCodes/Bregman.lean` (Schrijver's
argument) and `GrayCodes/VanDerWaerden.lean` (Gurvits's Bethe bound, ported from `nimaanari/formalization-beyond-bethe`,
Apache 2.0, folder `GrayCodes/VdW/`).

The number `H n` of Hamiltonian cycles of `Q_n` satisfies `|log(H n)/2^n − (log n − 1)| ≤ K log n / n` for all large `n`.
-/

namespace GrayCodes

theorem main_unconditional :
    ∃ K n0, ∀ n ≥ n0, |Real.log (H n) / 2 ^ n - (Real.log n - 1)| ≤ K * Real.log n / n :=
  main bregmanBound_proved vdwBound_proved

end GrayCodes
