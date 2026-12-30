module

public import PositivePermanents.Cyclic.Edges

@[expose] public section

/-! Equality at every dyadic threshold and a vanishing model at every even order. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema Applications

namespace Cyclic

variable {d n m q : ℕ}

theorem dyadic (hd : Odd d) : DyadicExample d := by
  intro t m ht hm n hn
  have he : Even (2^t : ℕ) := even_two.pow_of_ne_zero (by omega)
  obtain ⟨E,hE,hc,hw,hs,hp⟩ := example_at hd (by positivity) he hm hn
  refine ⟨E,hE,hc,hw,?_,hp⟩
  rw [Nat.cast_pow,Nat.cast_ofNat] at hs
  exact hs

theorem vanishing (hd : Odd d) (hn : 0 < n) (he : Even n) :
    ∃ w : Weights d n, Polystochastic w ∧ density w = 1 ∧ normalized w n = 0 := by
  obtain ⟨E,_,_,hw,hs,hp⟩ := example_at hd hn he odd_one (show n = n*1 by simp)
  refine ⟨_,hw,?_,by rw [normalized,hp]; simp⟩
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
  rwa [mul_one]

end Cyclic

end

end PositivePermanents
