module

public import SteinerMatchings.Signs.Obstruction

@[expose] public section

namespace SteinerMatchings

/-- Uniform incompatibility of the phase conditions for each fixed block size. -/
theorem phase_gap (d : ℕ) (hd : 4 ≤ d) : PhaseGap d :=
  Signs.gap_of d hd Signs.rounding Signs.balancing Signs.obstruction

end SteinerMatchings
