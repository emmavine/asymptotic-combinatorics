module

public import Duplex.Words.Sector

@[expose] public section

/-!
# The matrix of the pairs at a stationary point
-/

namespace Duplex.Words
open Finset Duplex.Pairs NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section
variable {n K : ℕ} {α : Point n} {w : Array3 n} {lam : ℝ}

lemma turn11 : ∀ p : Fin 3, p + 1 + 1 = p + 2 := by decide
lemma turn12 : ∀ p : Fin 3, p + 1 + 2 = p := by decide
lemma turn21 : ∀ p : Fin 3, p + 2 + 1 = p := by decide
lemma turn22 : ∀ p : Fin 3, p + 2 + 2 = p + 1 := by decide
lemma turns : ∀ i p : Fin 3, i = p ∨ i = p + 1 ∨ i = p + 2 := by decide

/-- The coefficients of the pairs, without phases. -/
def rem (w : Array3 n) (α : Point n) (lam : ℝ) (v v' : Coord n) : ℂ :=
  if v'.1 = v.1 + 1 then pairRem w α lam (v.1 + 2) (v.2, v'.2)
  else if v.1 = v'.1 + 1 then pairRem w α lam (v'.1 + 2) (v'.2, v.2) else 0

/-- The matrix of the pairs, rotated by the phases. -/
def pairMatrix (w : Array3 n) (α : Point n) (lam : ℝ) : Matrix (Coord n) (Coord n) ℂ :=
  Matrix.of fun v v' => phase (α v) * phase (α v') * rem w α lam v v' / n

lemma rem_symm (v v' : Coord n) : rem w α lam v v' = rem w α lam v' v := by
  obtain ⟨p, y⟩ := v
  obtain ⟨q, z⟩ := v'
  simp only [rem]
  have h : ∀ p q : Fin 3, q = p + 1 → ¬ p = q + 1 := by decide
  by_cases a : q = p + 1
  · rw [if_pos a, if_neg (h p q a), if_pos a]
  · rw [if_neg a]
    by_cases c : p = q + 1
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c, if_neg a]

lemma rem_same (p : Fin 3) (y z : Fin n) : rem w α lam (p, y) (p, z) = 0 := by
  have h : ¬ p = p + 1 := by revert p; decide
  simp [rem, h]

lemma rem_next (p : Fin 3) (y z : Fin n) : rem w α lam (p, y) (p + 1, z) = pairRem w α lam (p + 2) (y, z) := by
  simp [rem]

lemma rem_last (p : Fin 3) (y z : Fin n) : rem w α lam (p, y) (p + 2, z) = pairRem w α lam (p + 1) (z, y) := by
  rw [rem_symm]
  have h : p = p + 2 + 1 := by revert p; decide
  have h' : p + 2 + 2 = p + 1 := turn22 p
  have e : rem w α lam (p + 2, z) (p, y) = rem w α lam (p + 2, z) (p + 2 + 1, y) := by rw [← h]
  rw [e, rem_next, h']

theorem pairMatrix_symm : (pairMatrix w α lam).IsSymm := by
  ext v v'
  simp only [pairMatrix, Matrix.transpose_apply, Matrix.of_apply]
  rw [rem_symm]; ring

theorem pairMatrix_trace : (pairMatrix w α lam).trace = 0 := by
  refine sum_eq_zero fun v _ => ?_
  obtain ⟨p, y⟩ := v
  simp [pairMatrix, Matrix.diag_apply, rem_same]

lemma sum_three {M : Type} [AddCommMonoid M] (p : Fin 3) (f : Fin 3 → M) : ∑ i, f i = f p + f (p + 1) + f (p + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases p
  · rfl
  · change _ = f 1 + f 2 + f 0; abel
  · change _ = f 2 + f 0 + f 1; abel

/-! ### The kernel -/

lemma put_turn (i : Fin 3) (x y z : Fin n) : put (i + 1) y z x = put i x y z := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

lemma put_back (i : Fin 3) (x y z : Fin n) : put (i + 2) z x y = put i x y z := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

lemma sq_conj (hf : Frame w α lam) (i : Fin 3) : ∑ x, conj (α (i, x)) * α (i, x) = n := by
  have h := hf.square i
  simp only [Complex.conj_mul']
  exact_mod_cast h

lemma pairRem_right (hf : Frame w α lam) (i : Fin 3) (y : Fin n) : ∑ z, pairRem w α lam i (y, z) * α (i + 2, z) = 0 := by
  have c := hf.coord (i + 1) y
  have h1 : i + 1 + 1 = i + 2 := turn11 i
  have h2 : i + 1 + 2 = i := turn12 i
  simp only [contract, NearTransversals.wheel, put_turn, h1, h2] at c
  simp only [pairRem, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, fiber, pairAxis, sum_mul,
    NearTransversals.wheel]
  have e : ∑ z, (lam : ℂ) * (conj (α (i + 1, y)) * conj (α (i + 2, z))) * α (i + 2, z) = n * lam * conj (α (i + 1, y)) := by
    rw [← sq_conj hf (i + 2), sum_mul, sum_mul]; exact sum_congr rfl fun z _ => by ring
  rw [e, ← c, sub_eq_zero]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring

lemma pairRem_left (hf : Frame w α lam) (i : Fin 3) (z : Fin n) : ∑ y, pairRem w α lam i (y, z) * α (i + 1, y) = 0 := by
  have c := hf.coord (i + 2) z
  have h1 : i + 2 + 1 = i := turn21 i
  have h2 : i + 2 + 2 = i + 1 := turn22 i
  simp only [contract, NearTransversals.wheel, put_back, h1, h2] at c
  simp only [pairRem, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib, fiber, pairAxis, sum_mul,
    NearTransversals.wheel]
  have e : ∑ y, (lam : ℂ) * (conj (α (i + 1, y)) * conj (α (i + 2, z))) * α (i + 1, y) = n * lam * conj (α (i + 2, z)) := by
    rw [← sq_conj hf (i + 1), sum_mul, sum_mul]; exact sum_congr rfl fun y _ => by ring
  rw [e, ← c, sub_eq_zero, sum_comm]

theorem pairMatrix_kernel (hf : Frame w α lam) (i : Fin 3) (v : Coord n) :
    ∑ v' with Prod.fst v' = i, pairMatrix w α lam v v' * amps α v' = 0 := by
  obtain ⟨p, y⟩ := v
  have r : ∑ v' : Coord n with Prod.fst v' = i, pairMatrix w α lam (p, y) v' * amps α v' =
      ∑ z, pairMatrix w α lam (p, y) (i, z) * amps α (i, z) := by
    rw [sum_filter, Fintype.sum_prod_type, sum_eq_single i]
    · simp
    · intro j _ hj; exact sum_eq_zero fun z _ => if_neg hj
    · simp
  have t (z : Fin n) : pairMatrix w α lam (p, y) (i, z) * amps α (i, z) =
      phase (α (p, y)) / n * (rem w α lam (p, y) (i, z) * α (i, z)) := by
    have := phase_mul (α (i, z))
    simp only [pairMatrix, Matrix.of_apply, amps]
    calc _ = phase (α (p, y)) / n * (rem w α lam (p, y) (i, z) * (phase (α (i, z)) * ‖α (i, z)‖)) := by ring
      _ = _ := by rw [this]
  rw [r]
  simp only [t]
  rw [← mul_sum]
  have d : i = p ∨ i = p + 1 ∨ i = p + 2 := turns i p
  rcases d with rfl | rfl | rfl
  · simp [rem_same]
  · simp only [rem_next]
    have := pairRem_right hf (p + 2) y
    rw [turn22 p] at this
    rw [this, mul_zero]
  · simp only [rem_last]
    have := pairRem_left hf (p + 1) y
    rw [turn11 p] at this
    rw [this, mul_zero]

lemma amps_square (hf : Frame w α lam) : ∑ v, amps α v ^ 2 = Fintype.card (Coord n) := by
  rw [Fintype.sum_prod_type]
  simp only [amps, hf.square]
  simp

/-! ### The quadratic polynomial -/

/-- The polynomial of the pairs. -/
def pairPoly (w : Array3 n) (α : Point n) (lam : ℝ) : MvPolynomial (Coord n) ℂ := ∑ i, rowPoly w α lam (.pair i)

lemma rowPoly_pair (hn : 0 < n) (i : Fin 3) : rowPoly w α lam (.pair i) = ∑ y, ∑ z,
    MvPolynomial.monomial (Finsupp.single (i + 1, y) 1 + Finsupp.single (i + 2, z) 1) (pairRem w α lam i (y, z) / n ^ 2) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [rowPoly, box_sum_last i]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  have s (x : Fin n) : spots (Kind.pair i).places (put i x y z) = Finsupp.single (i + 1, y) 1 + Finsupp.single (i + 2, z) 1 := by
    have e : (univ : Finset (Fin 3)).erase i = {i + 1, i + 2} := by revert i; decide
    have d : i + 1 ≠ i + 2 := by revert i; decide
    rw [spots, Kind.places, e, sum_pair d, put_second, put_third]
  have c (x : Fin n) : (Kind.pair i).weight w α lam (put i x y z) = pairRem w α lam i (y, z) / n ^ 3 := by
    rw [Kind.weight, pairCoeff, put_second, put_third]
  simp only [s, c]
  rw [sum_const, card_univ, Fintype.card_fin, ← map_nsmul]
  congr 1
  rw [nsmul_eq_mul]; field_simp

/-- Twice the polynomial of the pairs is the quadratic form of the matrix. -/
theorem pairPoly_eq (hn : 0 < n) : 2 * pairPoly w α lam = ∑ v, ∑ v',
    MvPolynomial.monomial (Finsupp.single v 1 + Finsupp.single v' 1) (rem w α lam v v' / n ^ 2) := by
  let G (i : Fin 3) (y z : Fin n) : MvPolynomial (Coord n) ℂ :=
    MvPolynomial.monomial (Finsupp.single (i + 1, y) 1 + Finsupp.single (i + 2, z) 1) (pairRem w α lam i (y, z) / n ^ 2)
  have L : pairPoly w α lam = ∑ i, ∑ y, ∑ z, G i y z := sum_congr rfl fun i _ => rowPoly_pair hn i
  have R (p : Fin 3) (y : Fin n) : ∑ v' : Coord n, MvPolynomial.monomial (Finsupp.single (p, y) 1 + Finsupp.single v' 1)
      (rem w α lam (p, y) v' / n ^ 2) = ∑ z, G (p + 2) y z + ∑ z, G (p + 1) z y := by
    rw [Fintype.sum_prod_type, sum_three p]
    have a : ∑ z, MvPolynomial.monomial (Finsupp.single (p, y) 1 + Finsupp.single (p, z) 1)
        (rem w α lam (p, y) (p, z) / (n : ℂ) ^ 2) = (0 : MvPolynomial (Coord n) ℂ) :=
      sum_eq_zero fun z _ => by rw [rem_same, zero_div, map_zero]
    rw [a, zero_add]
    congr 1
    · refine sum_congr rfl fun z _ => ?_
      have h1 : p + 2 + 1 = p := turn21 p
      have h2 : p + 2 + 2 = p + 1 := turn22 p
      simp only [G, rem_next, h1, h2]
    · refine sum_congr rfl fun z _ => ?_
      have h1 : p + 1 + 1 = p + 2 := turn11 p
      have h2 : p + 1 + 2 = p := turn12 p
      simp only [G, rem_last, h1, h2]
      rw [add_comm (Finsupp.single (p, y) 1)]
  rw [Fintype.sum_prod_type]
  simp only [R, sum_add_distrib]
  have s1 : ∑ p, ∑ y, ∑ z, G (p + 2) y z = ∑ i, ∑ y, ∑ z, G i y z :=
    Equiv.sum_comp (Equiv.addRight (2 : Fin 3)) fun i => ∑ y, ∑ z, G i y z
  have s2 : ∑ p, ∑ y, ∑ z, G (p + 1) z y = ∑ i, ∑ y, ∑ z, G i y z := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun i => ∑ y, ∑ z, G i y z]
    exact sum_congr rfl fun p _ => sum_comm
  rw [s1, s2, ← L, two_mul]

end

end Duplex.Words
