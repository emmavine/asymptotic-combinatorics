module

public import PositivePermanents.Main

/-!
# Positive permanents of polystochastic arrays with diffuse mass

The upper bound in Theorem 1.2 follows from Proposition 3.1.
The identity for all partial diagonals in Lemma 6.2 is
`PositivePermanents.Mixture.partial_identity`.

| Paper | Proof imported here |
| --- | --- |
| Theorem 1.1 | `PositivePermanents.diffuse` |
| Proposition 3.1 | `PositivePermanents.bounded` |
| Equation (1.2) | `PositivePermanents.dense_counting` |
| Equation (1.2) above the dyadic threshold | `PositivePermanents.dyadic_counting` |
| Theorem 1.2, lower bound | `PositivePermanents.dyadic_lower` |
| Theorem 1.2, equality example | `PositivePermanents.dyadic_example` |
| Theorem 2.1, spectral estimate | `PositivePermanents.spectral` |
| Theorem 2.1, second moment estimate | `PositivePermanents.centered_bound` |
| Theorem 2.1, estimate below two | `PositivePermanents.below_two` |
| Theorem 2.1, necessary condition for a zero | `PositivePermanents.zero_condition` |
| Lemma 6.2, identity at full size | `PositivePermanents.mixture_identity` |
| Lemma 6.2, both profiles | `PositivePermanents.mixture_profiles` |
| Theorem 6.1, both thresholds | `PositivePermanents.noise_thresholds` |
| Theorem 6.1, critical window | `PositivePermanents.noise_window` |
| Theorem 6.1, limiting minimum | `PositivePermanents.minimum_limit` |
| Proposition 6.3, uniform error | `PositivePermanents.minimum_error` |
-/
