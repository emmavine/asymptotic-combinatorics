module

public import SteinerMaxima.Rigid.Group
public import SteinerMaxima.Rigid.Decode
public import SteinerMaxima.Rigid.Coordinates

@[expose] public section

/-! Reconstruction in the three prescribed arithmetic families. -/

namespace SteinerMaxima

theorem reconstruction : Reconstruction :=
  Rigid.sufficient Rigid.dichotomy Rigid.assemble Rigid.identify Rigid.classify

end SteinerMaxima
