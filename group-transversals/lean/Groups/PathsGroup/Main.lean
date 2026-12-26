module

public import Groups.PathsGroup.Common
public import Groups.PathsGroup.Realise
public import Groups.PathsGroup.Defects
public import Groups.PathsGroup.Counts
public import Groups.PathsGroup.Final
public import Groups.PathsGroup.MixMain
public import Groups.PathsGroup.LawMain

/-!
# `PathsGroup`, without hypothesis
-/

@[expose] public section

namespace Groups.PG

theorem pathsGroup : PathsGroup :=
  pathsGroup_of walkMix pathLawStep (assembly_of partCommon partRealise partDefects partCounts)

end Groups.PG
