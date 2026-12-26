module

public import Resolutions.Statement
public import Groups.Assembly
public import Groups.Labels.Finish

/-!
# What is used from `Groups/` without any change

A check by the compiler: these statements do not mention the table of a group, or are applied to `abModel W` with ANY finite set of
indices (in `Groups/` the number of indices is the order of the group; here it is about one half of it).
-/

@[expose] public section

namespace Resolutions.Reuse

open Groups

theorem rect : RectLists := RectProof.stepRect (Lists.stepSparse (Lists.stepDense Network.networks))
theorem carry : CarryLists := CarryProof.stepCarry Network.networks
theorem alphabet : Alphabet := AlphabetProof.alphabet
theorem freedman : Freedman := Freed.freedman

section
variable (W ι : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] (B : Labels.Base (abModel W) ι)
example := @Labels.finish (abModel W) ι _ _ B
example := @Labels.exists_last (abModel W) ι _ _ B
example := @Labels.generate (abModel W) ι _ _ B
end

example := @Grd.Par.many
example := @Grd.Par.stay
example := @PathsProof.cyc_all
example := @Typ.count_conc

end Resolutions.Reuse
