module

public import DesignCount.Wick.Stein
public import DesignCount.Wick.Sums

@[expose] public section

/-!
# The first two corrections in terms of sums over blocks

The coefficients of order two and four of the formal exponential are polynomials in the power sums.
Their expectations, and the formal logarithm, give `correction_one` and `correction_two`.
-/

namespace DesignCount

open MeasureTheory ProbabilityTheory Finset

noncomputable section

section Formal

variable {A : Type} [CommRing A] {f : PowerSeries A}

theorem coeff_two_sq (h : PowerSeries.coeff 0 f = 0) :
    PowerSeries.coeff 2 (f ^ 2) = PowerSeries.coeff 1 f ^ 2 := by
  simp only [sq, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    range_zero, sum_empty]
  simp [h]

theorem coeff_three_sq (h : PowerSeries.coeff 0 f = 0) :
    PowerSeries.coeff 3 (f ^ 2) = 2 * PowerSeries.coeff 1 f * PowerSeries.coeff 2 f := by
  simp only [sq, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    range_zero, sum_empty]
  simp [h]; ring

theorem coeff_four_sq (h : PowerSeries.coeff 0 f = 0) : PowerSeries.coeff 4 (f ^ 2) =
    2 * PowerSeries.coeff 1 f * PowerSeries.coeff 3 f + PowerSeries.coeff 2 f ^ 2 := by
  simp only [sq, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    range_zero, sum_empty]
  simp [h]; ring

theorem coeff_low_sq (h : PowerSeries.coeff 0 f = 0) :
    PowerSeries.coeff 0 (f ^ 2) = 0 ∧ PowerSeries.coeff 1 (f ^ 2) = 0 := by
  simp only [sq, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    range_zero, sum_empty]
  simp [h]

theorem coeff_four_cube (h : PowerSeries.coeff 0 f = 0) : PowerSeries.coeff 4 (f ^ 3) =
    3 * PowerSeries.coeff 1 f ^ 2 * PowerSeries.coeff 2 f := by
  rw [pow_succ, PowerSeries.coeff_mul]
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, range_zero, sum_empty]
  simp [(coeff_low_sq h).1, (coeff_low_sq h).2, coeff_two_sq h, coeff_three_sq h, h]; ring

theorem coeff_four_fourth (h : PowerSeries.coeff 0 f = 0) :
    PowerSeries.coeff 4 (f ^ 4) = PowerSeries.coeff 1 f ^ 4 := by
  rw [show f ^ 4 = f ^ 2 * f ^ 2 by ring, PowerSeries.coeff_mul]
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, range_zero, sum_empty]
  simp [(coeff_low_sq h).1, (coeff_low_sq h).2, coeff_two_sq h]; ring

end Formal

variable {t q n lam : ℕ} {p : ℝ}

/-- The power sums of the coordinates. -/
def psum (r : ℕ) (x : EuclideanSpace ℝ (Blocks q n)) : ℝ := ∑ B, x B ^ r

theorem action_coeff (x : EuclideanSpace ℝ (Blocks q n)) {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.coeff m (action q n p x) =
      Complex.I ^ (m + 2) * kappa p (m + 2) / (m + 2).factorial * (psum (m + 2) x : ℂ) := by
  rw [action, PowerSeries.coeff_mk, if_neg hm, psum]; push_cast; rfl

theorem action_zero (x : EuclideanSpace ℝ (Blocks q n)) :
    PowerSeries.coeff 0 (action q n p x) = 0 := by
  rw [action, PowerSeries.coeff_mk, if_pos rfl]

theorem I_pow : Complex.I ^ 3 = -Complex.I ∧ Complex.I ^ 4 = 1 ∧ Complex.I ^ 5 = Complex.I ∧
    Complex.I ^ 6 = -1 := by
  have h := Complex.I_sq
  refine ⟨?_, Complex.I_pow_four, ?_, ?_⟩
  · linear_combination Complex.I * h
  · rw [pow_succ, Complex.I_pow_four, one_mul]
  · rw [show Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 by ring, Complex.I_pow_four, h, one_mul]

theorem expCoeff_zero (x : EuclideanSpace ℝ (Blocks q n)) : expCoeff q n p 0 x = 1 := by
  simp [expCoeff]

theorem expCoeff_one (x : EuclideanSpace ℝ (Blocks q n)) : expCoeff q n p 1 x =
    (-Complex.I * kappa p 3 / 6) * (psum 3 x : ℂ) := by
  simp only [expCoeff, sum_range_succ, range_zero, sum_empty, pow_zero, pow_one]
  rw [action_coeff x one_ne_zero, I_pow.1]
  simp [PowerSeries.coeff_one, Nat.factorial]

theorem expCoeff_two (x : EuclideanSpace ℝ (Blocks q n)) : expCoeff q n p 2 x =
    ((kappa p 4 / 24 * psum 4 x - kappa p 3 ^ 2 / 72 * psum 3 x ^ 2 : ℝ) : ℂ) := by
  simp only [expCoeff, sum_range_succ, range_zero, sum_empty, pow_zero, pow_one]
  rw [coeff_two_sq (action_zero x), action_coeff x one_ne_zero, action_coeff x two_ne_zero, I_pow.1,
    I_pow.2.1]
  simp only [PowerSeries.coeff_one, Nat.factorial]
  push_cast
  linear_combination (kappa p 3 * psum 3 x) ^ 2 / 72 * Complex.I_sq

theorem expCoeff_four (x : EuclideanSpace ℝ (Blocks q n)) : expCoeff q n p 4 x =
    ((-(kappa p 6 / 720) * psum 6 x + kappa p 3 * kappa p 5 / 720 * (psum 5 x * psum 3 x) +
      kappa p 4 ^ 2 / 1152 * psum 4 x ^ 2 -
      kappa p 3 ^ 2 * kappa p 4 / 1728 * (psum 4 x * psum 3 x ^ 2) +
      kappa p 3 ^ 4 / 31104 * psum 3 x ^ 4 : ℝ) : ℂ) := by
  simp only [expCoeff, sum_range_succ, range_zero, sum_empty, pow_zero, pow_one]
  rw [coeff_four_sq (action_zero x), coeff_four_cube (action_zero x), coeff_four_fourth (action_zero x),
    action_coeff x one_ne_zero, action_coeff x two_ne_zero, action_coeff x three_ne_zero,
    action_coeff x four_ne_zero, I_pow.1, I_pow.2.1, I_pow.2.2.1, I_pow.2.2.2]
  simp only [PowerSeries.coeff_one, Nat.factorial]
  push_cast
  linear_combination (-(kappa p 3 * kappa p 5 : ℂ) * psum 3 x * psum 5 x / 720 +
    (kappa p 3 : ℂ) ^ 2 * kappa p 4 * psum 3 x ^ 2 * psum 4 x / 1728 +
    ((kappa p 3 : ℂ) * psum 3 x) ^ 4 / 31104 * (Complex.I ^ 2 - 1)) * Complex.I_sq

/-- The moments of four coordinates of the law of the statement. -/
def moment (t q n : ℕ) (p : ℝ) (B C D E : Blocks q n) (a b c d : ℕ) : ℝ :=
  ∫ x, mono B C D E a b c d x ∂(law t q n p)

theorem moment_rule (hv : 0 < p * (1 - p)) (hP : (gramMat t q n p).PosDef) {h w : ℝ}
    (G : Regular (covar t q n p) h w) : Rule (covar t q n p) h (moment t q n p) where
  symm := G.symm
  diag := G.diag
  one B C D E := by simp [moment, mono]
  s12 B C D E a b c d := by unfold moment mono; congr 1; funext x; ring
  s23 B C D E a b c d := by unfold moment mono; congr 1; funext x; ring
  s34 B C D E a b c d := by unfold moment mono; congr 1; funext x; ring
  stein := stein hv hP

theorem Rule.cubic {κ : Type} {K : κ → κ → ℝ} {h : ℝ} {m : κ → κ → κ → κ → ℕ → ℕ → ℕ → ℕ → ℝ}
    (R : Rule K h m) (B C D E : κ) : m B C D E 3 0 0 0 = 0 := by
  have h₁ : m B C D E 1 0 0 0 = 0 := by rw [R.stein B C D E 0 0 0 0]; simp
  rw [R.stein B C D E 2 0 0 0]
  simp [h₁]

section Integrals

variable (t p)

theorem integral_one (r : ℕ) : Integrable (psum r) (law t q n p) ∧
    ∫ x, psum (q := q) (n := n) r x ∂(law t q n p) = ∑ B, moment t q n p B B B B r 0 0 0 := by
  have e : psum (q := q) (n := n) r = fun x => ∑ B, mono B B B B r 0 0 0 x := by
    funext x; simp [psum, mono]
  have i := fun B : Blocks q n => mono_integrable (t := t) (p := p) B B B B r 0 0 0
  rw [e]
  exact ⟨integrable_finsetSum _ fun B _ => i B, integral_finsetSum _ fun B _ => i B⟩

theorem integral_two (r s : ℕ) : Integrable (fun x => psum r x * psum s x) (law t q n p) ∧
    ∫ x, psum (q := q) (n := n) r x * psum s x ∂(law t q n p) =
      ∑ B, ∑ C, moment t q n p B C C C r s 0 0 := by
  have e : (fun x => psum (q := q) (n := n) r x * psum s x) =
      fun x => ∑ B, ∑ C, mono B C C C r s 0 0 x := by
    funext x; simp [psum, mono, sum_mul_sum]
  have i := fun B C : Blocks q n => mono_integrable (t := t) (p := p) B C C C r s 0 0
  rw [e]
  refine ⟨integrable_finsetSum _ fun B _ => integrable_finsetSum _ fun C _ => i B C, ?_⟩
  rw [integral_finsetSum _ fun B _ => integrable_finsetSum _ fun C _ => i B C]
  exact sum_congr rfl fun B _ => integral_finsetSum _ fun C _ => i B C

theorem integral_three (r s : ℕ) : Integrable (fun x => psum r x * psum s x ^ 2) (law t q n p) ∧
    ∫ x, psum (q := q) (n := n) r x * psum s x ^ 2 ∂(law t q n p) =
      ∑ B, ∑ C, ∑ D, moment t q n p B C D D r s s 0 := by
  have e : (fun x => psum (q := q) (n := n) r x * psum s x ^ 2) =
      fun x => ∑ B, ∑ C, ∑ D, mono B C D D r s s 0 x := by
    funext x; simp only [psum, mono, pow_zero, mul_one, ← mul_sum, ← sum_mul]; ring
  have i := fun B C D : Blocks q n => mono_integrable (t := t) (p := p) B C D D r s s 0
  have i₁ := fun B C : Blocks q n => integrable_finsetSum univ fun D _ => i B C D
  have i₂ := fun B : Blocks q n => integrable_finsetSum univ fun C _ => i₁ B C
  rw [e]
  refine ⟨integrable_finsetSum _ fun B _ => i₂ B, ?_⟩
  rw [integral_finsetSum _ fun B _ => i₂ B]
  refine sum_congr rfl fun B _ => ?_
  rw [integral_finsetSum _ fun C _ => i₁ B C]
  exact sum_congr rfl fun C _ => integral_finsetSum _ fun D _ => i B C D

theorem integral_four (r : ℕ) : Integrable (fun x => psum r x ^ 4) (law t q n p) ∧
    ∫ x, psum (q := q) (n := n) r x ^ 4 ∂(law t q n p) =
      ∑ B, ∑ C, ∑ D, ∑ E, moment t q n p B C D E r r r r := by
  have e : (fun x => psum (q := q) (n := n) r x ^ 4) =
      fun x => ∑ B, ∑ C, ∑ D, ∑ E, mono B C D E r r r r x := by
    funext x
    simp only [psum, mono, ← mul_sum, ← sum_mul]; ring
  have i := fun B C D E : Blocks q n => mono_integrable (t := t) (p := p) B C D E r r r r
  have i₀ := fun B C D : Blocks q n => integrable_finsetSum univ fun E _ => i B C D E
  have i₁ := fun B C : Blocks q n => integrable_finsetSum univ fun D _ => i₀ B C D
  have i₂ := fun B : Blocks q n => integrable_finsetSum univ fun C _ => i₁ B C
  rw [e]
  refine ⟨integrable_finsetSum _ fun B _ => i₂ B, ?_⟩
  rw [integral_finsetSum _ fun B _ => i₂ B]
  refine sum_congr rfl fun B _ => ?_
  rw [integral_finsetSum _ fun C _ => i₁ B C]
  refine sum_congr rfl fun C _ => ?_
  rw [integral_finsetSum _ fun D _ => i₀ B C D]
  exact sum_congr rfl fun D _ => integral_finsetSum _ fun E _ => i B C D E

end Integrals

variable {h w : ℝ}

/-- The mean of the coefficient of order two. -/
def second (p h w M : ℝ) (S₃ : ℝ) : ℝ :=
  kappa p 4 / 24 * (3 * h ^ 2 * M) - kappa p 3 ^ 2 / 72 * (9 * h ^ 2 * (M * w) + 6 * S₃)

theorem mean_two (hv : 0 < p * (1 - p)) (hP : (gramMat t q n p).PosDef)
    (G : Regular (covar t q n p) h w) : ∫ x, expCoeff q n p 2 x ∂(law t q n p) =
      (second p h w (Fintype.card (Blocks q n)) (cubeSum (covar t q n p)) : ℝ) := by
  have R := moment_rule hv hP G
  obtain ⟨i₁, e₁⟩ := integral_one (q := q) (n := n) t p 4
  obtain ⟨i₂, e₂⟩ := integral_two (q := q) (n := n) t p 3 3
  rw [R.sum_four] at e₁
  rw [R.sum_cubes G] at e₂
  have e : ∀ x : EuclideanSpace ℝ (Blocks q n), expCoeff q n p 2 x =
      ((kappa p 4 / 24 * psum 4 x - kappa p 3 ^ 2 / 72 * (psum 3 x * psum 3 x) : ℝ) : ℂ) :=
    fun x => by rw [expCoeff_two]; congr 1; ring
  simp only [e]
  rw [integral_complex_ofReal, integral_sub (i₁.const_mul _) (i₂.const_mul _), integral_const_mul,
    integral_const_mul, e₁, e₂]
  rfl

/-- The connected part of order four. -/
def fourthPart (p h w M : ℝ) (S₃ S₄ T C K : ℝ) : ℝ :=
  -(kappa p 6 / 720) * (15 * (M * h ^ 3)) +
    kappa p 3 * kappa p 5 / 720 * (45 * (M * (h ^ 3 * w)) + 60 * h * S₃) +
    kappa p 4 ^ 2 / 1152 * (72 * (M * (h ^ 3 * w)) + 24 * S₄) -
    kappa p 3 ^ 2 * kappa p 4 / 1728 *
      (324 * (M * (h ^ 3 * w ^ 2)) + 360 * h * w * S₃ + 216 * T) +
    kappa p 3 ^ 4 / 31104 *
      (2592 * (M * (h ^ 3 * w ^ 3)) + 3888 * h * w ^ 2 * S₃ + 1944 * C + 1296 * K)

theorem integral_comb {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ}
    (i₁ : Integrable f₁ μ) (i₂ : Integrable f₂ μ) (i₃ : Integrable f₃ μ) (i₄ : Integrable f₄ μ)
    (i₅ : Integrable f₅ μ) {a b c d e : ℝ} :
    ∫ x, a * f₁ x + b * f₂ x + c * f₃ x - d * f₄ x + e * f₅ x ∂μ =
      a * ∫ x, f₁ x ∂μ + b * ∫ x, f₂ x ∂μ + c * ∫ x, f₃ x ∂μ - d * ∫ x, f₄ x ∂μ +
        e * ∫ x, f₅ x ∂μ := by
  have j₁ := i₁.const_mul a
  have j₂ := i₂.const_mul b
  have j₃ := i₃.const_mul c
  have j₄ := i₄.const_mul d
  have j₅ := i₅.const_mul e
  have h := integral_add (((j₁.add j₂).add j₃).sub j₄) j₅
  have h' := integral_sub ((j₁.add j₂).add j₃) j₄
  have h'' := integral_add (j₁.add j₂) j₃
  have h''' := integral_add j₁ j₂
  simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at h h' h'' h'''
  rw [h, h', h'', h''']

theorem mean_four (hv : 0 < p * (1 - p)) (hP : (gramMat t q n p).PosDef)
    (G : Regular (covar t q n p) h w) : ∫ x, expCoeff q n p 4 x ∂(law t q n p) =
      (second p h w (Fintype.card (Blocks q n)) (cubeSum (covar t q n p)) ^ 2 / 2 +
        fourthPart p h w (Fintype.card (Blocks q n)) (cubeSum (covar t q n p)) (quartSum (covar t q n p))
          (tri3 (covar t q n p)) (ring4 (covar t q n p)) (full4 (covar t q n p)) : ℝ) := by
  have R := moment_rule hv hP G
  obtain ⟨i₁, e₁⟩ := integral_one (q := q) (n := n) t p 6
  obtain ⟨i₂, e₂⟩ := integral_two (q := q) (n := n) t p 5 3
  obtain ⟨i₃, e₃⟩ := integral_two (q := q) (n := n) t p 4 4
  obtain ⟨i₄, e₄⟩ := integral_three (q := q) (n := n) t p 4 3
  obtain ⟨i₅, e₅⟩ := integral_four (q := q) (n := n) t p 3
  rw [R.sum_six] at e₁
  rw [R.sum_fifth G] at e₂
  rw [R.sum_fourths G] at e₃
  rw [R.sum_third G] at e₄
  rw [R.fourth G] at e₅
  have e : ∀ x : EuclideanSpace ℝ (Blocks q n), expCoeff q n p 4 x =
      ((-(kappa p 6 / 720) * psum 6 x + kappa p 3 * kappa p 5 / 720 * (psum 5 x * psum 3 x) +
      kappa p 4 ^ 2 / 1152 * (psum 4 x * psum 4 x) -
      kappa p 3 ^ 2 * kappa p 4 / 1728 * (psum 4 x * psum 3 x ^ 2) +
      kappa p 3 ^ 4 / 31104 * psum 3 x ^ 4 : ℝ) : ℂ) :=
    fun x => by rw [expCoeff_four]; congr 1; ring
  simp only [e]
  rw [integral_complex_ofReal, integral_comb i₁ i₂ i₃ i₄ i₅]
  rw [e₁, e₂, e₃, e₄, e₅]
  congr 1
  unfold second fourthPart
  ring

theorem moments_low (hv : 0 < variance t q n lam)
    (hP : (gramMat t q n (density t q n lam)).PosDef)
    (G : Regular (covar t q n (density t q n lam)) h w) :
    PowerSeries.coeff 0 (moments t q n lam - 1) = 0 ∧
      PowerSeries.coeff 1 (moments t q n lam - 1) = 0 := by
  set p := density t q n lam with hp
  have R := moment_rule hv hP G
  have c : ∀ m, PowerSeries.coeff m (moments t q n lam) =
      ∫ x, expCoeff q n p m x ∂(law t q n p) := fun m => by rw [moments, PowerSeries.coeff_mk]; rfl
  constructor
  · rw [map_sub, c]; simp [expCoeff_zero]
  · rw [map_sub, c]
    simp only [expCoeff_one]
    obtain ⟨i₁, e₁⟩ := integral_one (q := q) (n := n) t p 3
    rw [integral_const_mul, integral_complex_ofReal, e₁]
    have z : ∀ B, moment t q n p B B B B 3 0 0 0 = 0 := fun B => R.cubic B B B B
    simp [z, PowerSeries.coeff_one]

theorem moments_coeff {m : ℕ} (hm : m ≠ 0) : PowerSeries.coeff m (moments t q n lam - 1) =
    ∫ x, expCoeff q n (density t q n lam) m x ∂(law t q n (density t q n lam)) := by
  rw [map_sub, moments, PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg hm, sub_zero]; rfl

/-- **The first correction, as a sum over pairs of blocks.** -/
theorem correction_one (hv : 0 < variance t q n lam)
    (hP : (gramMat t q n (density t q n lam)).PosDef)
    (G : Regular (covar t q n (density t q n lam)) h w) :
    correction t q n lam 1 = second (density t q n lam) h w (Fintype.card (Blocks q n))
      (cubeSum (covar t q n (density t q n lam))) := by
  obtain ⟨z₀, z₁⟩ := moments_low hv hP G
  have c₂ := (moments_coeff (t := t) (q := q) (n := n) (lam := lam) two_ne_zero).trans
    (mean_two hv hP G)
  rw [correction, show Icc 1 (2 * 1) = {1, 2} by decide, sum_pair (by norm_num), pow_one,
    mul_one, coeff_two_sq z₀, z₁, c₂]
  simp

/-- **The second correction, as a sum over at most four blocks.** -/
theorem correction_two (hv : 0 < variance t q n lam)
    (hP : (gramMat t q n (density t q n lam)).PosDef)
    (G : Regular (covar t q n (density t q n lam)) h w) :
    correction t q n lam 2 = fourthPart (density t q n lam) h w (Fintype.card (Blocks q n))
      (cubeSum (covar t q n (density t q n lam))) (quartSum (covar t q n (density t q n lam)))
      (tri3 (covar t q n (density t q n lam))) (ring4 (covar t q n (density t q n lam)))
      (full4 (covar t q n (density t q n lam))) := by
  obtain ⟨z₀, z₁⟩ := moments_low hv hP G
  have c₂ := (moments_coeff (t := t) (q := q) (n := n) (lam := lam) two_ne_zero).trans
    (mean_two hv hP G)
  have c₄ := (moments_coeff (t := t) (q := q) (n := n) (lam := lam) four_ne_zero).trans
    (mean_four hv hP G)
  rw [correction, show Icc 1 (2 * 2) = {1, 2, 3, 4} by decide]
  rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by norm_num)]
  simp only [show 2 * 2 = 4 from rfl]
  rw [pow_one (moments t q n lam - 1), coeff_four_sq z₀, coeff_four_cube z₀, coeff_four_fourth z₀, z₁,
    c₂, c₄]
  refine Eq.trans (congrArg Complex.re ?_) (Complex.ofReal_re _)
  push_cast
  ring

end

end DesignCount
