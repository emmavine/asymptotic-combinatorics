module

public import Splitting.Skeleton
public import Splitting.Latin
public import Splitting.Steiner
public import Splitting.Duality
public import Splitting.Law

@[expose] public section

/-! # Ordered partitions of Latin squares and Steiner triple systems, with no large part -/

namespace Splitting

/-- For every number of parts and every positive lower density, each large Latin square and each
large Steiner triple system has ordered partitions into plexes of all admissible sizes, and
their number is given by the entropy. No part is required to be large. -/
theorem ordered_splittings_all : OrderedSplittings :=
  ordered_splittings latin_core steiner_core duality assembly

/-- Each large Latin square of order divisible by eight splits into four plexes of size n / 4. -/
theorem four_quarters_all : FourQuarters :=
  ordered_splittings_all.four_quarters

end Splitting
