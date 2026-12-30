module

public import RainbowMatchings.Main
public import RainbowMatchings.Returns.Conclusion
public import RainbowMatchings.Orders.Reduction
public import RainbowMatchings.Multiplier.Conclusion
public import RainbowMatchings.OrderTail.Conclusion
public import RainbowMatchings.Euler.Conclusion

@[expose] public section

/-! The two leading statements and the expansion to arbitrary fixed order. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The development is uniform over all one-factorizations once h is fixed.
The same polynomials work at every precision. -/
theorem all_orders : AllOrders :=
  Orders.sufficient first_returns HighTail.all_orders_tail
    OrderPoly.polynomials OrderPoly.product_estimate euler_estimate

end

end RainbowMatchings
