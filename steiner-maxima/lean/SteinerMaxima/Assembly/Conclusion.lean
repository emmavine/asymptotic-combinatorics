module

public import SteinerMaxima.Assembly.Reduction
public import SteinerMaxima.Assembly.Network
public import SteinerMaxima.Assembly.Count

@[expose] public section

/-! Global uniform counting from one bound per sector. -/

namespace SteinerMaxima

theorem assemble (h : SectorLaw) : MainSum :=
  Assembly.sufficient Assembly.extension Assembly.readout Assembly.aggregate h

end SteinerMaxima
