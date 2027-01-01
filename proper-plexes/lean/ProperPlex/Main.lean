module

public import ProperPlex.Final.Closure

/-! # Proper plexes in Latin squares and Steiner triple systems -/

@[expose] public section

namespace ProperPlex

/-- Theorem 1.3. Existence and uniform counting of ordered partitions. -/
theorem ordered_partitions : OrderedPartitions :=
  ordered_of_products Central.central_products

/-- Theorem 1.1. Existence and uniform counting of individual plexes. -/
theorem dense_plexes : DensePlexes :=
  dense_of_ordered ordered_partitions

/-- Corollary 1.2. Two complementary proper plexes for every sufficiently large square. -/
theorem proper_plexes : Pula :=
  pula_of_dense dense_plexes

/-- The quantitative lower bound in the final paragraph of the counting proof,
together with the exact entropy upper bound. -/
theorem ordered_rate : Rate.OrderedRate :=
  Rate.ordered_rate Central.quantitative

/-- Binary specialization of the quantitative count. -/
theorem dense_rate : Rate.DenseRate :=
  Rate.single_rate ordered_rate

/-- The two existence and counting statements, the proper-plex corollary
and the two obstructions use only the incidence definitions. -/
theorem main_results :
    OrderedPartitions ∧ DensePlexes ∧ Pula ∧ LatinObstruction ∧ SteinerObstruction :=
  all_of_products Central.central_products

end ProperPlex
