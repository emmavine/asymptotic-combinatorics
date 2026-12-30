module

public import SteinerMatchings.Diagonal.Remove

@[expose] public section

/-! Exact reduction of the quadratic form modulo squares of single letters. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

variable {G : Vec (Fin n) → ℂ}

def reduced (v z : Vec (Fin n)) : ℂ := herm v z * tilted v z

def residue (v : Vec (Fin n)) (x : Fin n) : ℂ :=
  -(n:ℂ) * conj (Directions.scaled v x) ^ 2

def cubic (v : Vec (Fin n)) (i : Fin n) : ℂ :=
  conj (Directions.scaled v i) * (2 * (amplitude v i : ℂ)^2)

theorem cross_eq (hn : 0 < n) (v z : Vec (Fin n)) (i : Fin n) :
    Sectors.cross v z i = (n:ℂ) * coord i z - Directions.scaled v i * herm v z := by
  rw [coord, ← Reading.letter_eq hn z i, Reading.letter_split, add_sub_cancel_right]

theorem tilted_eq (hn : 0 < n) (v z : Vec (Fin n)) :
    tilted v z = (∑ i, cubic v i * coord i z) - (fourth v:ℂ) * herm v z := by
  rw [tilted, ← Reading.axial_linear hn v z]
  simp only [Reading.linearForm, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Reading.axialCoefficients, coord, correction, cubic, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

theorem scalar_expansion (N u t A : ℂ) (hN : N ≠ 0) :
    -(conj u ^ 2 * (N*t-u*A)^2) / N =
      -N * conj u ^ 2 * t ^ 2 + A * (conj u * (2 * (‖u‖:ℂ)^2) * t) -
      ((‖u‖:ℂ)^4 / N) * A^2 := by
  rw [show (‖u‖:ℂ)^4 = ((‖u‖:ℂ)^2)^2 by ring, ← Complex.conj_mul']
  field_simp
  ring

theorem pair_eq (hn : 0 < n) (v z : Vec (Fin n)) :
    pair v z = reduced v z + ∑ i, residue v i * coord i z ^ 2 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (i : Fin n) :
      -(conj (Directions.scaled v i) ^ 2 * Sectors.cross v z i ^ 2) / (n:ℂ) =
      residue v i * coord i z ^ 2 + herm v z * (cubic v i * coord i z) -
      ((amplitude v i:ℂ)^4 / n) * herm v z ^ 2 := by
    rw [cross_eq hn]
    exact scalar_expansion _ _ _ _ hn'
  rw [pair, ← sum_neg_distrib, sum_div]
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_div]
  rw [reduced, tilted_eq hn, fourth, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]
  simp only [Complex.ofReal_pow]
  ring

def squares (v z : Vec (Fin n)) : ℂ := ∑ i, residue v i * coord i z ^ 2

theorem squares_span (v : Vec (Fin n)) : Span 2 (squares v) :=
  Span.sum univ (F := fun i z => residue v i * coord i z ^ 2)
    fun i => Span.scale _ ((coord_span i).powers 2)

theorem reduced_span (hn : 0 < n) (v : Vec (Fin n)) : Span 2 (reduced v) :=
  (herm_span hn v).mul (tilted_span hn v)

theorem pair_span (hn : 0 < n) (v : Vec (Fin n)) : Span 2 (pair v) := by
  rw [show pair v = fun z => reduced v z + squares v z from funext (pair_eq hn v)]
  exact (reduced_span hn v).add (squares_span v)

theorem squares_zero (hn : 0 < n) (v : Vec (Fin n)) (hg : Span k G) (hk : k+2 = S.card) :
    readOn S (fun z => squares v z * G z) = 0 := by
  simp only [squares, sum_mul, mul_assoc]
  rw [readOn, Sectors.bracket_sum _ (fun i z => coord i z ^ 2 * G z) (residue v)
    (fun i _ => (((coord_span i).powers 2).mul hg).poly) (Design.test_poly _)]
  exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (repeated_zero hn i hg hk)

theorem contract (hn : 0 < n) (v : Vec (Fin n)) (hg : Span k G) (hk : k+2 = S.card) :
    readOn S (fun z => pair v z * G z) = readOn S (fun z => reduced v z * G z) := by
  rw [show pair v = fun z => reduced v z + squares v z from funext (pair_eq hn v)]
  simp only [add_mul]
  rw [readOn_add S ((reduced_span hn v).mul hg) ((squares_span v).mul hg),
    squares_zero hn v hg hk, add_zero]

end

end SteinerMatchings.Diagonal
