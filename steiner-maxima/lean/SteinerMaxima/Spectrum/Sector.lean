module

public import SteinerMaxima.Spectrum.Powers
public import SteinerMatchings.Sectors.Estimates

@[expose] public section

/-! From transverse order to the exact sector series. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour SteinerMatchings SteinerMatchings.Directions SteinerMatchings.Localization SteinerMatchings.Design Shift Tensor NearTransversals.Prox Read Equations

namespace Spectrum

variable {n : ℕ}
variable {v : Vec (Fin n)} {t : Table n} {q m s d l j k : ℕ} {Q : Vec (Fin n) → ℂ}
  {M : Read.End n} {H : Site n}

def term (u : Phase n) (t : Table n) (τ : ℝ) (H : Site n) (k l j : ℕ) : ℂ :=
  ((k.descFactorial j:ℂ)/(n:ℂ)^j) * ((1-τ:ℝ):ℂ)^(k-j) *
    X u t (test n (n-H.card) l) j 0 H ∅

variable {w : Laws.Table d n} {τ : ℝ}

def weight (n k j : ℕ) (τ : ℝ) :=
  (k.choose j:ℂ) * ((1-τ:ℝ):ℂ)^(k-j) * (n:ℂ)⁻¹^j

theorem expansion (he : ∀ z, Laws.form w z =
    ((1-τ:ℝ):ℂ)*herm v z^d + (n:ℂ)⁻¹ * high d t v z) (k : ℕ) :
    Laws.power w k 0 = fun z =>
      ∑ j ∈ range (k+1), weight n k j τ * (herm v z^(d*(k-j)) * high d t v z ^ j) := by
  funext z
  rw [Laws.power,pow_zero,mul_one,he,add_comm,add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [weight,pow_mul,mul_pow,mul_pow]
  ring

theorem sector_eq (hn : 0 < n) (hv : energy v = 1) (ht : Centered (Directions.scaled v) t)
    (hd : 3 ≤ d) (hz : d = 3 → four t = 0)
    (he : ∀ z, Laws.form w z =
      ((1-τ:ℝ):ℂ)*herm v z^d + (n:ℂ)⁻¹ * high d t v z)
    (hm : d*k+H.card=n) (α : ℝ) :
    Sectors.sector w H k 0 α v =
      ∑ j ∈ range (k+1), term (Directions.scaled v) t τ H k ⌊α*n⌋₊ j := by
  rw [Sectors.sector,expansion he,Sectors.bracket_sum _ _ _
    (fun j _ => ((Sectors.herm_poly v).pow _).mul ((high_poly d hn t v).pow j))
    (Sectors.project_poly H _ v)]
  refine sum_congr rfl fun j hj => ?_
  have hk := Nat.le_of_lt_succ (mem_range.mp hj)
  have he' : d*(k-j)+d*j=n-H.card := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hk]
    omega
  rw [order hn hv ht hd hz (by omega) _ he', term,weight,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,inv_pow,div_eq_mul_inv]
  ring

end Spectrum

end

end SteinerMaxima
