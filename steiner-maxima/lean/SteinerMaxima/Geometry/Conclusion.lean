module

public import SteinerMaxima.Geometry.Designs
public import SteinerMaxima.Geometry.Transport
public import SteinerMaxima.Geometry.Comparison

@[expose] public section

/-! The three models and strict local comparison under the deletion estimates. -/

namespace SteinerMaxima

theorem models : Models :=
  Geometry.sufficient Geometry.existence Geometry.designs Geometry.transport

theorem gap_of_deletions (h : Deletions) : Gap :=
  Geometry.strict_of Geometry.designs Geometry.ratio Geometry.comparison h

end SteinerMaxima
