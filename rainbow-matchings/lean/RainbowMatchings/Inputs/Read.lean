module

public import RainbowMatchings.Inputs.Support

@[expose] public section

/-! The value at one and all coefficients of the generating polynomial. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model Reading Packing

namespace Inputs

variable {n j m : ℕ} {s : Fin n} {χ : Coloring n}

def term (s : Fin n) (χ : Coloring n) (m j : ℕ) (u : PairVec n) :=
  (colour χ u - fixed s u)^j * fixed s u^(m-j) * Laws.linear (blocks u 1)^m

def contribution (s : Fin n) (χ : Coloring n) (m j : ℕ) : ℂ :=
  (j.factorial:ℂ) * ((2/(n:ℂ))^j * (b s χ j:ℂ)) * readFactor n m j

theorem term_value (hm : n = 2*m) (hj : j ≤ m) (h : Factorization s χ) :
    ArrayPermanents.Multi.pair (term s χ m j) ArrayPermanents.Multi.test =
      contribution s χ m j := by
  have hn := Fin.pos s
  have he : term s χ m j = weightedPower s (canon (diff s χ)) m j := by
    funext u
    rw [term,weightedPower,diff_eval (by omega) h]
  rw [he,Packing.evaluate hm hj (signed_support h),sum_signed,contribution]

theorem term_poly (s : Fin n) (χ : Coloring n) (m j : ℕ) :
    Contour.Poly (term s χ m j) :=
  ((((Circle.colour_poly χ).sub (Circle.fixed_poly s)).pow j).mul
    ((Circle.fixed_poly s).pow (m-j))).mul ((block_poly 1 Laws.linear_poly).pow m)

theorem at_one (hm : n = 2*m) (h : Factorization s χ) :
    Circle.value s χ m 1 = (m.factorial:ℂ) *
      ((2/(n:ℂ)^2)^m * (rainbowCount s χ m:ℂ)) * readFactor n m m := by
  have he : Circle.mainPower s χ m 1 = weightedPower s (canon (exactLaw χ)) m m := by
    funext u
    simp [Circle.mainPower,weightedPower,exact_eval h]
  rw [Circle.value,he,Packing.evaluate hm le_rfl (actual_support h),sum_actual]

theorem binomial (s : Fin n) (χ : Coloring n) (m : ℕ) (z : ℂ) :
    Circle.mainPower s χ m z = fun u =>
      ∑ j ∈ range (m+1), (z^j * m.choose j) * term s χ m j u := by
  funext u
  rw [Circle.mainPower,add_comm,add_pow,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [term,mul_pow]
  ring

theorem polynomial (hm : n = 2*m) (h : Factorization s χ) (z : ℂ) :
    Circle.value s χ m z =
      ∑ j ∈ range (m+1), (z^j * m.choose j) * contribution s χ m j := by
  rw [Circle.value,binomial,ArrayPermanents.Multi.pair_sum _ (term s χ m) _
    (fun j _ => term_poly _ _ _ j) ArrayPermanents.Multi.test_poly]
  exact sum_congr rfl fun j hj => congrArg (z^j * m.choose j * ·)
    (term_value hm (Nat.le_of_lt_succ (mem_range.mp hj)) h)

end Inputs

end

end RainbowMatchings
