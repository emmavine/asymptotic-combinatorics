module

public import DenseHost.Blocks.Assembly
public import DenseHost.Blocks.Labels
public import DenseHost.Blocks.Bij
public import DenseHost.Blocks.Simple

@[expose] public section

/-!
# `Section5` from the three Gaussian estimates

Here `StepSimple`, `StepLam` and `StepBij` are used; `StepOne`, `StepPerm` and `StepTyp` are proved in later files.
-/

namespace DenseHost.Blocks

theorem section5_of_gauss (h1 : StepOne) (h2 : StepPerm) (h3 : StepTyp) : Section5 :=
  section5_of_steps h1 h2 h3 stepSimple stepLam stepBij

end DenseHost.Blocks
