module

public import SteinerMaxima.Read.Insertion

@[expose] public section

/-! The deletion rule on every homogeneous form. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour SteinerMatchings SteinerMatchings.Directions SteinerMatchings.Localization SteinerMatchings.Design Shift Tensor

namespace Read

variable {n : ℕ}
variable {v : Vec (Fin n)} {m q : ℕ} {P Q : Vec (Fin n) → ℂ} {H : Site n}

theorem Plain.shift (h : Plain n m P) (hn : 0 < n) (hm : H.card + (m+1) = n)
    (x : Fin n) :
    bracket (m+1) (fun z => scaled z x * P z) (Laws.test H) =
      if x ∈ H then 0 else
        (n:ℂ)/((m:ℂ)+1) * bracket m P (Laws.test (insert x H)) := by
  induction h with
  | basis f hc => exact basis_read hn hm f hc x
  | linear a F h ih =>
    let G := fun i z => scaled z x * F i z
    have he (z : Vec (Fin n)) :
        scaled z x * (∑ i, a i * F i z) = ∑ i, a i * G i z := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    simp only [he]
    rw [Sectors.bracket_sum _ G _ (fun i _ => ((h i).letter hn x).poly) (test_poly H),
        Sectors.bracket_sum _ F _ (fun i _ => (h i).poly) (test_poly (insert x H))]
    by_cases hx : x ∈ H
    · simp [G, ih, hm, hx]
    rw [if_neg hx, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [G]
    rw [ih i hm, if_neg hx, mul_left_comm]

def factor (n m q : ℕ) : ℂ := (n:ℂ)^q / (m.descFactorial q : ℂ)

theorem factor_succ (n m q : ℕ) :
    factor n (m+1) (q+1) = (n:ℂ)/((m:ℂ)+1) * factor n m q := by
  rw [factor, factor, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, div_mul_eq_div_div]
  ring

lemma axis_read (hn : 0 < n) (H : Site n) (v : Vec (Fin n)) (m : ℕ)
    (hm : H.card + m = n) :
    bracket m (fun z => herm v z ^ m) (Laws.test H) = free (Directions.scaled v) H := by
  have he := Reading.axis_product hn H (Reading.axialCoefficients v)
  rw [show n-H.card=m by omega] at he
  simpa only [Reading.axial_linear hn, Reading.axialCoefficients, free] using he

end Read

end

end SteinerMaxima
