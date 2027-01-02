module

public import Duplex.Pairs.Degree

@[expose] public section

/-!
# Resummation of the pairs

Multiplying by the Gaussian factor `exp (-|x|² / 2)` replaces the matrix `B τ` by `B τ (1 + B τ)⁻¹`, up to a factor
which does not depend on the polynomial and solves a linear differential equation.
-/

namespace Duplex.Pairs
open Finset
open scoped BigOperators Classical

noncomputable section
variable {σ A : Type} [Fintype σ] [CommRing A] [Algebra ℚ A]

/-- The sum of the squares. -/
def squares (σ A : Type) [Fintype σ] [CommRing A] : MvPolynomial σ A := ∑ v, MvPolynomial.X v ^ 2

lemma squares_homogeneous : (squares σ A).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ => by simpa using (MvPolynomial.isHomogeneous_X A v).pow 2

/-- The coefficients of the exponential of one half. -/
def halves (A : Type) [CommRing A] [Algebra ℚ A] (k : ℕ) : A := algebraMap ℚ A (1 / (2 ^ k * k.factorial : ℕ))

lemma half_succ (k : ℕ) : halves A (k + 1) * (2 * ((k : A) + 1)) = halves A k := by
  rw [halves, halves, ← half k]; simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]

lemma damp_eq (N : ℕ) : (damp N : MvPolynomial σ A) = ∑ k ∈ range (N + 1), MvPolynomial.C (halves A k) * (-squares σ A) ^ k := rfl

lemma halves_zero : halves A 0 = 1 := by simp [halves]

lemma damp_zero : (damp 0 : MvPolynomial σ A) = 1 := by
  rw [damp_eq, zero_add, sum_range_one, halves_zero, map_one, pow_zero, one_mul]

lemma damp_succ (N : ℕ) : (damp (N + 1) : MvPolynomial σ A) =
    damp N + MvPolynomial.C (halves A (N + 1)) * (-squares σ A) ^ (N + 1) := by
  rw [damp_eq, sum_range_succ, ← damp_eq]

lemma level_damp (B : Matrix σ σ A) (hB : B.IsSymm) (q : ℕ) (f : MvPolynomial σ A) {N : ℕ} (h : q ≤ N) :
    level B q (damp N * f) = level B q (damp q * f) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [damp_succ, add_mul, map_add, ih, mul_comm (MvPolynomial.C _), mul_assoc,
      level_factor B hB q (2 * (N + 1)) _ _ (squares_homogeneous.neg.pow (N + 1)) (by omega), add_zero]

lemma pderiv_squares (j : σ) : MvPolynomial.pderiv j (squares σ A) = 2 * MvPolynomial.X j := by
  simp only [squares, map_sum, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply]
  simp

lemma pderiv_damp (j : σ) (N : ℕ) :
    MvPolynomial.pderiv j (damp (N + 1) : MvPolynomial σ A) = -(MvPolynomial.X j * damp N) := by
  have t (k : ℕ) : MvPolynomial.pderiv j (MvPolynomial.C (halves A (k + 1)) * (-squares σ A) ^ (k + 1)) =
      -(MvPolynomial.X j * (MvPolynomial.C (halves A k) * (-squares σ A) ^ k)) := by
    have c : (MvPolynomial.C (halves A k) : MvPolynomial σ A) = MvPolynomial.C (halves A (k + 1)) * (2 * ((k : MvPolynomial σ A) + 1)) := by
      rw [← half_succ k]; simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, map_neg, pderiv_squares, c]
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  induction N with
  | zero => rw [damp_succ, map_add, t, damp_zero, MvPolynomial.pderiv_one, halves_zero]; simp
  | succ N ih => rw [damp_succ, map_add, ih, t, damp_succ N]; ring

/-- The value with the Gaussian factor, a series in `τ`. -/
def value (B : Matrix σ σ A) : MvPolynomial σ A →ₗ[A] PowerSeries A where
  toFun f := PowerSeries.mk fun q => level B q (damp q * f)
  map_add' f g := by ext q; simp [mul_add]
  map_smul' c f := by ext q; simp

lemma coeff_value (B : Matrix σ σ A) (q : ℕ) (f) : PowerSeries.coeff q (value B f) = level B q (damp q * f) := by
  simp [value]

lemma coeff_value' (B : Matrix σ σ A) (hB : B.IsSymm) (f) {q N : ℕ} (h : q ≤ N) :
    level B q (damp N * f) = PowerSeries.coeff q (value B f) := by rw [coeff_value, level_damp B hB q f h]

lemma value_X (B : Matrix σ σ A) (hB : B.IsSymm) (i : σ) (f) :
    value B (MvPolynomial.X i * f) + ∑ j, scaled B i j * value B (MvPolynomial.X j * f) =
      ∑ j, scaled B i j * value B (MvPolynomial.pderiv j f) := by
  rw [← eq_sub_iff_add_eq, ← sum_sub_distrib]
  ext q
  have s (q : ℕ) (j) (p : PowerSeries A) : PowerSeries.coeff (q + 1) (scaled B i j * p) = B i j * PowerSeries.coeff q p := by
    rw [scaled, Matrix.of_apply, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have z (j) (p : PowerSeries A) : PowerSeries.coeff 0 (scaled B i j * p) = 0 := by
    rw [scaled, Matrix.of_apply, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
  cases q with
  | zero =>
    rw [coeff_value, damp_zero, one_mul, level_zero_X, map_sum]
    exact (sum_eq_zero fun j _ => by rw [map_sub, z, z, sub_zero]).symm
  | succ q =>
    rw [coeff_value, mul_left_comm, level_X B hB, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_sub, s, s, MvPolynomial.pderiv_mul, pderiv_damp, map_add, ← coeff_value' B hB _ q.le_succ,
      ← coeff_value' B hB _ le_rfl, neg_mul, map_neg, ← mul_sub]
    congr 1
    rw [show MvPolynomial.X j * damp q * f = damp q * (MvPolynomial.X j * f) by ring]
    ring

/-! ### The inverse matrix -/

lemma resolvent_symm {B : Matrix σ σ A} (h : B.IsSymm) : (resolvent B).IsSymm := by
  ext v w q
  simp only [resolvent, Matrix.transpose_apply, Matrix.of_apply, PowerSeries.coeff_mk]
  rw [(h.pow q).apply]

lemma resolvent_eq (B : Matrix σ σ A) : resolvent B + resolvent B * scaled B = scaled B := by
  ext v w q
  rw [Matrix.add_apply, Matrix.mul_apply, map_add, map_sum]
  have s (q : ℕ) (j) : PowerSeries.coeff (q + 1) (resolvent B v j * scaled B j w) =
      (if q = 0 then 0 else (-1) ^ (q - 1) * (B ^ q) v j) * B j w := by
    rw [scaled, Matrix.of_apply, ← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, resolvent,
      Matrix.of_apply, PowerSeries.coeff_mk]
  cases q with
  | zero => simp [resolvent, scaled]
  | succ q =>
    simp only [s]
    simp only [resolvent, scaled, Matrix.of_apply, PowerSeries.coeff_mk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    cases q with
    | zero => simp
    | succ q =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, mul_assoc]
      rw [← mul_sum, pow_succ B (q + 1), Matrix.mul_apply]
      simp [pow_succ]

theorem value_rule (B : Matrix σ σ A) (hB : B.IsSymm) (i : σ) (f) :
    value B (MvPolynomial.X i * f) = ∑ j, resolvent B i j * value B (MvPolynomial.pderiv j f) := by
  let s : σ → PowerSeries A := fun i => value B (MvPolynomial.X i * f)
  let t : σ → PowerSeries A := fun i => value B (MvPolynomial.pderiv i f)
  have e : s + (scaled B).mulVec s = (scaled B).mulVec t := funext fun i => value_X B hB i f
  have r := resolvent_eq B
  have k : s = (resolvent B).mulVec t := by
    have a : (resolvent B).mulVec s + (resolvent B * scaled B).mulVec s = (resolvent B * scaled B).mulVec t := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, e]
    rw [← Matrix.add_mulVec, r] at a
    have b : (resolvent B).mulVec t + (resolvent B * scaled B).mulVec t = (scaled B).mulVec t := by
      rw [← Matrix.add_mulVec, r]
    rw [← a] at b
    have c : s + (scaled B).mulVec s = (resolvent B).mulVec t + (scaled B).mulVec s := by rw [e, b]
    exact add_right_cancel c
  exact congrFun k i

/-- The common factor. -/
def factor (B : Matrix σ σ A) : PowerSeries A := value B 1

/-- The resummation, as an identity of series. -/
theorem value_eq (B : Matrix σ σ A) (hB : B.IsSymm) (f : MvPolynomial σ A) :
    value B f = factor B * pairings (resolvent B) (MvPolynomial.map PowerSeries.C f) := by
  have m (d : ℕ) : ∀ (s : σ →₀ ℕ) (a : A), s.degree = d → value B (MvPolynomial.monomial s a) =
      factor B * total (resolvent B) (resolvent_symm hB) (MvPolynomial.map PowerSeries.C (MvPolynomial.monomial s a)) := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro s a h
      by_cases z : ∃ i, s i ≠ 0
      · obtain ⟨i, hi⟩ := z
        rw [monomial_split hi, value_rule B hB, map_mul, MvPolynomial.map_X, total_X, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_monomial]
        by_cases c : (s - Finsupp.single i 1 : σ →₀ ℕ) j = 0
        · rw [c]; simp
        · rw [ih _ (by have := degree_sub hi; have := degree_sub c; omega) _ _ rfl]; ring
      · push Not at z
        rw [show s = 0 from Finsupp.ext z]
        have l : MvPolynomial.monomial (0 : σ →₀ ℕ) a = a • (1 : MvPolynomial σ A) := by
          rw [MvPolynomial.smul_eq_C_mul, mul_one]; rfl
        have r : MvPolynomial.map (PowerSeries.C (R := A)) (MvPolynomial.monomial (0 : σ →₀ ℕ) a) =
            PowerSeries.C a • (1 : MvPolynomial σ (PowerSeries A)) := by
          rw [MvPolynomial.map_monomial, MvPolynomial.smul_eq_C_mul, mul_one]; rfl
        rw [r, l, map_smul, map_smul, total_one, factor, smul_eq_mul, mul_one, mul_comm, PowerSeries.smul_eq_C_mul]
  change value B f = factor B * total (resolvent B) (resolvent_symm hB) (MvPolynomial.map PowerSeries.C f)
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, map_sum, mul_sum]
  exact sum_congr rfl fun s _ => m _ s _ rfl

/-! ### The equation of the factor -/

lemma factor_zero (B : Matrix σ σ A) : PowerSeries.constantCoeff (factor B) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, factor, coeff_value, damp_zero, mul_one, level_zero, map_one]

lemma lap_damp (B : Matrix σ σ A) (N : ℕ) : lap B (damp (N + 2) : MvPolynomial σ A) =
    (∑ v, ∑ w, MvPolynomial.C (B v w) * (damp N * (MvPolynomial.X v * MvPolynomial.X w))) -
      MvPolynomial.C B.trace * damp (N + 1) := by
  have e (v w : σ) : MvPolynomial.pderiv v (MvPolynomial.pderiv w (damp (N + 2) : MvPolynomial σ A)) =
      damp N * (MvPolynomial.X v * MvPolynomial.X w) - if w = v then damp (N + 1) else 0 := by
    rw [pderiv_damp, map_neg, MvPolynomial.pderiv_mul, pderiv_damp, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> ring
  simp only [lap_apply, laplace, e, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', sum_ite_eq, mem_univ, if_true]
  rw [Matrix.trace, map_sum, sum_mul]
  rfl

/-- The equation of the factor, for any trace. -/
theorem factor_equation (B : Matrix σ σ A) (hB : B.IsSymm) :
    2 * PowerSeries.derivative (factor B) =
      ((∑ v, ∑ w, PowerSeries.C (B v w) * resolvent B w v) - PowerSeries.C B.trace) * factor B := by
  have p (v w : σ) : value B (MvPolynomial.X v * MvPolynomial.X w) = resolvent B w v * factor B := by
    rw [value_rule B hB, sum_eq_single w]
    · rw [MvPolynomial.pderiv_X_self, (resolvent_symm hB).apply]; rfl
    · intro j _ hj; rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hj), map_zero, mul_zero]
    · simp
  ext q
  have l : PowerSeries.coeff q (2 * PowerSeries.derivative (factor B)) = 2 * ((q : A) + 1) * level B (q + 1) (damp (q + 2)) := by
    have t : PowerSeries.coeff (q + 1) (factor B) = level B (q + 1) (damp (q + 2)) := by
      rw [factor, ← coeff_value' B hB 1 (by omega : q + 1 ≤ q + 2), mul_one]
    rw [two_mul, map_add, PowerSeries.coeff_derivative, t]; ring
  rw [l, lap_succ, lap_damp, map_sub, sub_mul, map_sub]
  congr 1
  · simp only [map_sum, sum_mul]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [mul_assoc, ← p, PowerSeries.coeff_C_mul, ← MvPolynomial.smul_eq_C_mul, map_smul, coeff_value' B hB _ le_rfl,
      smul_eq_mul]
  · rw [PowerSeries.coeff_C_mul, ← MvPolynomial.smul_eq_C_mul, map_smul, factor, ← coeff_value' B hB 1 q.le_succ, mul_one,
      smul_eq_mul]

end

end Duplex.Pairs
