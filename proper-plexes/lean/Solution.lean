module

public import ProperPlex.Flows.Conclusion

/-!
# Proper plexes in Latin squares and Steiner triple systems

The proofs in namespace `ProperPlex` are imported independently of Challenge.

* `dense_plexes`, `proper_plexes` and `ordered_partitions` are Theorem 1.1,
  Corollary 1.2 and Theorem 1.3.
* `zero_sum_flows` gives existence and the counting bounds of Corollary 1.4.
* `dense_rate` and `ordered_rate` give both bounds in (7.2).
* `cyclic_no_odd` and `latin_obstruction` use the cyclic square.
  `steiner_obstruction` counts incidences of points and blocks.
* `ordered_existence` and `dense_existence` state existence without an error
  parameter. `odd_split` gives the two complementary degrees in odd order.
-/
