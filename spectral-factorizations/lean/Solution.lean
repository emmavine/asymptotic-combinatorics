module

public import SpectralFactors.Main

/-!
# One-factorizations under a one-sided spectral gap

All names below are in the namespace `SpectralFactors`.

* `eigen_existence` and `eigen_counting` prove Theorems 1.1 and 1.2.
* `boundary_existence` and `boundary_counting` prove Theorem 1.3.
* `existence` and `counting` use the Rayleigh inequality on the
  orthogonal complement of the constants.

The imports include the argument from the ordered spectrum to Rayleigh's
inequality, the passage to edge boundaries and the two counting arguments.
The proof of existence is independent of the counting argument using a reserve.
-/
