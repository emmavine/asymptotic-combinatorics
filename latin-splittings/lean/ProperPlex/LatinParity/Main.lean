module

public import ProperPlex.LatinParity.Lift
public import ProperPlex.LatinParity.Sparse

/-! # Parity from sparse signed weights and modular labels -/

@[expose] public section

namespace ProperPlex

variable {E : Type} [Fintype E] {n K : ℕ} [NeZero n]

namespace LatinParity

/-- A large multiplicity gives three integer pair sums with common value
an odd multiple of the signed degree. -/
theorem Data.heavy_even (d : Data E n K) (a : Fin 3) (x : ZMod n)
    (hx : n < 4 * K * d.mult a x) : Even d.J := by
  obtain ⟨N, ho, R, h⟩ := d.lifted_stars a x hx
  have he := common_even
    (h (i := 0) (b := 1) (c := 2) (by constructor <;> decide))
    (h (i := 1) (b := 0) (c := 2) (by constructor <;> decide))
    (h (i := 2) (b := 0) (c := 1) (by constructor <;> decide))
  rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_mul, Int.cast_natCast, ho.natCast_zmod_two,
    one_mul, ZMod.intCast_eq_zero_iff_even] at he
  exact he

theorem Data.even (d : Data E n K) : Even d.J :=
  parity_cases d d.sparse_even d.heavy_even

theorem wide_of_large (hK : 1 ≤ K) (hn : (10000 * K) ^ 10 ≤ n) :
    (2 * (4 * K)) ^ 3 < n := by
  calc
    _ < (10000 * K) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ (10000 * K) ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ n := hn

end LatinParity

/-- In a Latin square of sufficiently large odd order, small total absolute
weight, equal signed star sums, and additive labels modulo the order imply
that the common signed degree is even. -/
theorem latin_odd_even (p : Fin 3 → E → Fin n)
    (hp : ∀ i b, i ≠ b → Function.Bijective (fun e => (p i e, p b e)))
    (ψ : Fin 3 → Fin n → ZMod n) (J : ℤ) (j : E → ℤ)
    (hmod : ∀ e, (∑ i, ψ i (p i e)) = (j e : ZMod n))
    (hstar : ∀ i v, (∑ e, if p i e = v then j e else 0) = J)
    (hs : (∑ e, (j e).natAbs) ≤ n * K) (hK : 1 ≤ K)
    (hn : (10000 * K) ^ 10 ≤ n) (ho : Odd n) : Even J :=
  LatinParity.Data.even (E := E) (n := n) (K := K)
    ⟨p, hp, ψ, J, j, hmod, hstar, hs, hK, LatinParity.wide_of_large hK hn, ho⟩

end ProperPlex
