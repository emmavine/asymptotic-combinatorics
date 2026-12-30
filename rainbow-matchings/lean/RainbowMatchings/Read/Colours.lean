module

public import RainbowMatchings.Read.Star

@[expose] public section

/-! Exact weight of a sequence of real colours. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model NearTransversals.Moments

namespace Reading

variable {n j m : ℕ} {s : Fin n}

def cword (s : Fin n) (f : Fin j → Fin n) (m : ℕ) (w : Plane n) :=
  (∏ i, letter w (f i)) * alt s w^(m-j) * Laws.linear w^m

def price (n m j : ℕ) : ℂ :=
  (m:ℂ)/n * p n^(m-j) * weight n (j+1)

def scalar (n m k : ℕ) : ℂ := (1/(n:ℂ))^k * (p n)⁻¹^(m-k) * m.choose k

theorem cword_expansion (hm : n = 2*m) (hj : j ≤ m) (s : Fin n) (f : Fin j → Fin n) :
    cword s f m = fun w => ∑ i ∈ range (m+1), scalar n m i * marked s f i w := by
  have hn := Fin.pos s
  funext w
  rw [cword,split_linear (by omega) s,add_pow,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  rw [scalar,marked,show n-(j+k) = (m-j)+(m-k) by omega,pow_add,mul_pow,mul_pow]
  ring

theorem scalar_price (hm : n = 2*m) (hj : j ≤ m) (hn : 2 ≤ n) :
    scalar n m 1 * (weight n (j+1) * p n^(n-(j+1))) = price n m j := by
  have hp := pow_ne_zero (m-1) (p_ne hn)
  rw [scalar,price,Nat.choose_one_right,show n-(j+1) = m-1+(m-j) by omega,pow_add,inv_pow]
  field_simp

theorem cword_read (hm : n = 2*m) (hj : j ≤ m) {f : Fin j → Fin n}
    (hs : ∀ i, f i ≠ s) :
    reading (cword s f m) = if Function.Injective f then price n m j else 0 := by
  have hn := Fin.pos s
  rw [cword_expansion hm hj,reading_sum _ _ _ (fun i _ => marked_poly s f i),
    sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · rw [marked_one (by omega) hs,mul_ite,mul_zero,scalar_price hm hj (by omega)]
  · intro k hk hk'
    have h := mem_range.mp hk
    rw [marked_zero (by omega) hs hk',mul_zero]

end Reading

end

end RainbowMatchings
