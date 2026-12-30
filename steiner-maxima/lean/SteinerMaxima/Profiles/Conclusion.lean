module

public import SteinerMaxima.Profiles.Bounds
public import SteinerMaxima.Profiles.Capture
public import SteinerMaxima.Profiles.Ceiling
public import SteinerMaxima.Profiles.Seed

@[expose] public section

/-! Consequences of the uniform expansion for the extremal problem. -/

namespace SteinerMaxima

theorem consequences (h : MainSum) : Deletions ∧ Estimates ∧ Saturation := by
  have he := Profiles.expansion h
  exact Profiles.sufficient Geometry.designs (Profiles.lower he Profiles.aligned)
    (Profiles.upper he Profiles.ceiling) (Profiles.removed he) (Profiles.capture_of he Profiles.ceiling)

end SteinerMaxima
