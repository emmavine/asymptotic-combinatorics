module

public import SteinerMatchings.Diagonal.Recursion
public import SteinerMatchings.Diagonal.Phases

@[expose] public section

/-! An exact expansion after two distinct positions are removed. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

theorem phase_product (v : Vec (Fin n)) (x : Fin n) :
    Directions.phase v x * conj (Directions.scaled v x) = (amplitude v x:ℂ) := by
  rw [← Saturation.recompose, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj',
    Saturation.phase_unit, Complex.ofReal_one, one_pow, mul_one]

theorem removed_product (v : Vec (Fin n)) (hx : x ∈ S) :
    product v (S.erase x) = Directions.phase v x * product v S +
      slip v x * product v (S.erase x) := by
  have he : product v S = conj (Directions.scaled v x) * product v (S.erase x) :=
    (mul_prod_erase _ _ hx).symm
  rw [he, ← mul_assoc, phase_product, slip]
  ring

theorem single_expansion (v : Vec (Fin n)) (S : Finset (Fin n)) :
    singleFree v S = phaseSum v S * product v S +
      ∑ i ∈ S, slip v i * product v (S.erase i) := by
  rw [singleFree, phaseSum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ hi => removed_product v hi

theorem phase_erase (v : Vec (Fin n)) (hx : x ∈ S) :
    phaseSum v (S.erase x) = phaseSum v S - Directions.phase v x := by
  rw [eq_sub_iff_add_eq]
  exact sum_erase_add _ _ hx

theorem exchange (v : Vec (Fin n)) (S : Finset (Fin n)) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, slip v j * product v ((S.erase i).erase j)) =
      ∑ j ∈ S, slip v j * singleFree v (S.erase j) := by
  have hs (i j : Fin n) : i ∈ S ∧ j ∈ S.erase i ↔ i ∈ S.erase j ∧ j ∈ S := by
    simp only [mem_erase, ne_comm (a := j) (b := i)]
    tauto
  rw [sum_comm' hs]
  apply sum_congr rfl
  intro j _
  rw [singleFree, mul_sum]
  apply sum_congr rfl
  intro i _
  have he : (S.erase i).erase j = (S.erase j).erase i := by
    ext x
    simp only [mem_erase]
    tauto
  rw [he]

theorem main_sum (v : Vec (Fin n)) (S : Finset (Fin n)) :
    (∑ i ∈ S, phaseSum v (S.erase i) * product v (S.erase i)) =
      (phaseSum v S ^ 2 - squareSum v S) * product v S +
      ∑ i ∈ S, slip v i * (phaseSum v (S.erase i) * product v (S.erase i)) := by
  have he : phaseSum v S ^ 2 - squareSum v S =
      ∑ i ∈ S, phaseSum v (S.erase i) * Directions.phase v i := by
    rw [sq, squareSum]
    conv_lhs => lhs; rhs; rw [phaseSum]
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [phase_erase v hi]
    ring
  rw [he, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  conv_lhs => rhs; rw [removed_product v hi]
  ring

theorem double_expansion (v : Vec (Fin n)) (S : Finset (Fin n)) :
    doubleFree v S + product v S * squareSum v univ =
      (phaseSum v S ^ 2 + squareSum v Sᶜ) * product v S +
      ∑ i ∈ S, slip v i * (phaseSum v (S.erase i) * product v (S.erase i) +
        singleFree v (S.erase i)) := by
  have he : squareSum v univ = squareSum v S + squareSum v Sᶜ :=
    (sum_add_sum_compl _ _).symm
  conv_lhs => lhs; simp only [doubleFree, single_expansion, sum_add_distrib]
  rw [exchange, main_sum, he]
  simp only [mul_add, sum_add_distrib]
  ring

end

end SteinerMatchings.Diagonal
