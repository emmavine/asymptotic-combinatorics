module

public import LatinSeq.Steps
public import OneFactorizations.GaussEstimate.Tail

@[expose] public section

/-!
# Integral representation of the bipartite Gaussian weights

For `π, ρ : Fin n → Perm (Fin (m+1))` the cells have row and column sums `n`, so all the cells of `π` and `ρ` have the
same sizes as soon as the cells `(i, j)` with `i, j ≥ 1` do. Hence the indicator of equality of the sizes is an integral
over `m²` angles only (no change of gauge is needed), and `r! = 2 ∫_{x > 0} x^(2r+1) exp (-x²)` for the radial part
(no polar coordinates are needed).
-/

namespace LatinSeq.Gauss

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate (Mat sq tp per prod_tp per_pow)
open scoped Classical Nat

noncomputable section

variable {n m k : ℕ}

/-! ## Sizes of the cells -/

/-- The size of a cell. -/
def cc (π : Fin n → Perm (Fin k)) (p : Fin k × Fin k) : ℕ := (cell π p.1 p.2).card

lemma cc_row (π : Fin n → Perm (Fin k)) (i : Fin k) : ∑ j, cc π (i, j) = n := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin k)))
    (f := fun v => π v i) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm

lemma cc_col (π : Fin n → Perm (Fin k)) (j : Fin k) : ∑ i, cc π (i, j) = n := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin k)))
    (f := fun v => (π v).symm j) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun i _ => ?_
  unfold cc cell
  congr 1
  refine filter_congr fun v _ => ?_
  rw [Equiv.symm_apply_eq, eq_comm]

/-- Equality of the sizes away from the first row and the first column is enough. -/
lemma cc_eq (π ρ : Fin n → Perm (Fin (m + 1)))
    (h : ∀ q : Fin m × Fin m, cc π (q.1.succ, q.2.succ) = cc ρ (q.1.succ, q.2.succ)) (p) : cc π p = cc ρ p := by
  have h1 : ∀ i : Fin m, cc π (i.succ, 0) = cc ρ (i.succ, 0) := by
    intro i
    have a := cc_row π i.succ
    have b := cc_row ρ i.succ
    rw [Fin.sum_univ_succ] at a b
    have c : ∑ j : Fin m, cc π (i.succ, j.succ) = ∑ j : Fin m, cc ρ (i.succ, j.succ) :=
      sum_congr rfl fun j _ => h (i, j)
    omega
  have h2 : ∀ (i : Fin (m + 1)) (j : Fin m), cc π (i, j.succ) = cc ρ (i, j.succ) := by
    intro i j
    refine Fin.cases ?_ (fun i => h (i, j)) i
    have a := cc_col π j.succ
    have b := cc_col ρ j.succ
    rw [Fin.sum_univ_succ] at a b
    have c : ∑ i : Fin m, cc π (i.succ, j.succ) = ∑ i : Fin m, cc ρ (i.succ, j.succ) :=
      sum_congr rfl fun i _ => h (i, j)
    omega
  have h3 : cc π (0, 0) = cc ρ (0, 0) := by
    have a := cc_row π 0
    have b := cc_row ρ 0
    rw [Fin.sum_univ_succ] at a b
    have c : ∑ j : Fin m, cc π (0, j.succ) = ∑ j : Fin m, cc ρ (0, j.succ) := sum_congr rfl fun j _ => h2 0 j
    omega
  obtain ⟨i, j⟩ := p
  refine Fin.cases ?_ (fun j => h2 i j) j
  exact Fin.cases h3 (fun i => h1 i) i

lemma gaussW_eq (π ρ : Fin n → Perm (Fin k)) :
    gaussW π ρ = ∏ p : Fin k × Fin k, if cc π p = cc ρ p then ((cc π p) ! : ℝ) else 0 := by
  rw [Fintype.prod_prod_type]
  rfl

/-- All the sizes are equal. -/
def Same (π ρ : Fin n → Perm (Fin k)) : Prop := ∀ p, cc π p = cc ρ p

/-- The monomial of a pair of families. -/
def mono (x : Mat k) (π ρ : Fin n → Perm (Fin k)) : ℝ := ∏ p, x p ^ (cc π p + cc ρ p)

lemma mono_eq (x : Mat k) (π ρ : Fin n → Perm (Fin k)) :
    mono x π ρ = (∏ v, tp x (π v)) * ∏ v, tp x (ρ v) := by
  rw [prod_tp, prod_tp, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ => pow_add _ _ _

/-! ## The radial integral -/

/-- The positive orthant with Lebesgue measure. -/
def posM (k : ℕ) : Measure (Mat k) := Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Ioi 0)

lemma posM_eq : posM k = (volume : Measure (Mat k)).restrict (Set.univ.pi fun _ => Set.Ioi 0) := by
  unfold posM
  rw [volume_pi, Measure.restrict_pi_pi]

/-- The radial weight. -/
def rad (x : Mat k) : ℝ := ∏ p, (2 * x p * Real.exp (-x p ^ 2))

lemma radial_one (r : ℕ) : ∫ x in Set.Ioi (0 : ℝ), 2 * x * Real.exp (-x ^ 2) * x ^ (r + r) = r ! := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2 * r + 1) two_pos (by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith)
  have e : ((2 : ℝ) * r + 1 + 1) / 2 = (r : ℝ) + 1 := by ring
  rw [e, Real.Gamma_nat_eq_factorial] at h
  have h2 : ∫ x in Set.Ioi (0 : ℝ), 2 * x * Real.exp (-x ^ 2) * x ^ (r + r) =
      2 * ∫ x in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ) * r + 1) * Real.exp (-x ^ (2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have e2 : x ^ ((2 : ℝ) * r + 1) = x ^ (2 * r + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [e2, Real.rpow_two]
    ring
  rw [h2, h]
  ring

lemma integrable_radial_one (r : ℕ) :
    Integrable (fun x : ℝ => 2 * x * Real.exp (-x ^ 2) * x ^ r) (volume.restrict (Set.Ioi 0)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := ((r + 1 : ℕ) : ℝ))
    (by have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)).const_mul 2
  refine (h.congr (Filter.Eventually.of_forall fun x => ?_)).integrableOn
  simp only [Real.rpow_natCast]
  rw [neg_one_mul]
  ring

lemma integrable_rad_mono (π ρ : Fin n → Perm (Fin k)) :
    Integrable (fun x : Mat k => rad x * mono x π ρ) (posM k) := by
  have h := Integrable.fintype_prod (ι := Fin k × Fin k)
    (f := fun p x => 2 * x * Real.exp (-x ^ 2) * x ^ (cc π p + cc ρ p))
    (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioi 0)) (fun p => integrable_radial_one _)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [rad, mono, prod_mul_distrib]

lemma integral_rad_mono (π ρ : Fin n → Perm (Fin k)) (h : Same π ρ) :
    ∫ x, rad x * mono x π ρ ∂posM k = gaussW π ρ := by
  have e := integral_fintype_prod_eq_prod (ι := Fin k × Fin k) (𝕜 := ℝ)
    (fun p x => 2 * x * Real.exp (-x ^ 2) * x ^ (cc π p + cc ρ p))
    (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioi 0))
  rw [gaussW_eq]
  have e2 : ∀ p, (if cc π p = cc ρ p then ((cc π p) ! : ℝ) else 0) =
      ∫ x in Set.Ioi (0 : ℝ), 2 * x * Real.exp (-x ^ 2) * x ^ (cc π p + cc ρ p) := by
    intro p
    rw [if_pos (h p), ← h p, radial_one]
  rw [prod_congr rfl fun p _ => e2 p, ← e]
  unfold posM
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [rad, mono, prod_mul_distrib]

lemma gaussW_zero (π ρ : Fin n → Perm (Fin k)) (h : ¬ Same π ρ) : gaussW π ρ = 0 := by
  obtain ⟨p, hp⟩ := not_forall.1 h
  rw [gaussW_eq]
  exact prod_eq_zero (mem_univ p) (if_neg hp)

/-- The polynomial of a set of pairs of families. -/
def Wtab (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) (x : Mat k) : ℝ :=
  ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), if A π ρ ∧ Same π ρ then mono x π ρ else 0

lemma integrable_rad_Wtab (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) :
    Integrable (fun x : Mat k => rad x * Wtab A x) (posM k) := by
  unfold Wtab
  simp only [mul_sum]
  refine integrable_finsetSum _ fun π _ => integrable_finsetSum _ fun ρ _ => ?_
  split_ifs
  · exact integrable_rad_mono π ρ
  · simp

theorem sum_gaussW (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) :
    ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), (if A π ρ then gaussW π ρ else 0) =
      ∫ x, rad x * Wtab A x ∂posM k := by
  have i1 : ∀ π ρ : Fin n → Perm (Fin k),
      Integrable (fun x : Mat k => rad x * if A π ρ ∧ Same π ρ then mono x π ρ else 0) (posM k) := by
    intro π ρ
    split_ifs
    · exact integrable_rad_mono π ρ
    · simp
  unfold Wtab
  simp only [mul_sum]
  rw [integral_finsetSum _ fun π _ => integrable_finsetSum _ fun ρ _ => i1 π ρ]
  refine sum_congr rfl fun π _ => ?_
  rw [integral_finsetSum _ fun ρ _ => i1 π ρ]
  refine sum_congr rfl fun ρ _ => ?_
  by_cases hA : A π ρ
  · by_cases hS : Same π ρ
    · simp only [hA, hS, and_self, if_true]
      exact (integral_rad_mono π ρ hS).symm
    · simp [hA, hS, gaussW_zero π ρ hS]
  · simp [hA]

lemma mono_nonneg {x : Mat k} (hx : ∀ p, 0 ≤ x p) (π ρ : Fin n → Perm (Fin k)) : 0 ≤ mono x π ρ :=
  prod_nonneg fun p _ => pow_nonneg (hx p) _

lemma Wtab_nonneg (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) {x : Mat k} (hx : ∀ p, 0 ≤ x p) :
    0 ≤ Wtab A x :=
  sum_nonneg fun π _ => sum_nonneg fun ρ _ => by split_ifs; exacts [mono_nonneg hx π ρ, le_rfl]

lemma sum_mono (x : Mat k) :
    ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), mono x π ρ = per x ^ (2 * n) := by
  simp only [mono_eq]
  rw [two_mul, pow_add, per_pow, sum_mul_sum]

lemma Wtab_le_per (A : (Fin n → Perm (Fin k)) → (Fin n → Perm (Fin k)) → Prop) {x : Mat k} (hx : ∀ p, 0 ≤ x p) :
    Wtab A x ≤ per x ^ (2 * n) := by
  rw [← sum_mono]
  refine sum_le_sum fun π _ => sum_le_sum fun ρ _ => ?_
  split_ifs
  exacts [le_rfl, mono_nonneg hx π ρ]

/-! ## The angular integral -/

/-- The cube of the angles. -/
def cubeM (m : ℕ) : Measure (Mat m) := Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)

lemma cubeM_eq : cubeM m =
    (volume : Measure (Mat m)).restrict (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) := by
  unfold cubeM
  rw [volume_pi, Measure.restrict_pi_pi]

instance : IsFiniteMeasure (cubeM m) := by unfold cubeM; infer_instance

/-- The matrix of angles, completed by a zero row and a zero column. -/
def ext0 (θ : Mat m) : Mat (m + 1) := fun p => Fin.cases 0 (fun i => Fin.cases 0 (fun j => θ (i, j)) p.2) p.1

@[simp] lemma ext0_zero_left (θ : Mat m) (j) : ext0 θ (0, j) = 0 := rfl
@[simp] lemma ext0_zero_right (θ : Mat m) (i) : ext0 θ (i, 0) = 0 := by
  unfold ext0
  refine Fin.cases rfl (fun i => rfl) i
@[simp] lemma ext0_succ (θ : Mat m) (i j : Fin m) : ext0 θ (i.succ, j.succ) = θ (i, j) := rfl

/-- The phase of a permutation. -/
def ph (θ : Mat m) (σ : Perm (Fin (m + 1))) : ℝ := ∑ i, ext0 θ (i, σ i)

lemma sum_ph (θ : Mat m) (π : Fin n → Perm (Fin (m + 1))) :
    ∑ v, ph θ (π v) = ∑ q : Fin m × Fin m, θ q * cc π (q.1.succ, q.2.succ) := by
  unfold ph
  rw [sum_comm]
  have e : ∀ i : Fin (m + 1), ∑ v, ext0 θ (i, π v i) = ∑ j, ext0 θ (i, j) * cc π (i, j) := by
    intro i
    rw [← sum_fiberwise' univ (fun v => π v i) (fun j => ext0 θ (i, j))]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [sum_congr rfl fun i _ => e i, Fin.sum_univ_succ, Fintype.sum_prod_type]
  simp only [ext0_zero_left, zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [ext0_zero_right, zero_mul, zero_add, ext0_succ]

/-- The permanent with phases. -/
def Ec (x : Mat (m + 1)) (θ : Mat m) : ℂ := ∑ σ, (tp x σ : ℂ) * Complex.exp (ph θ σ * Complex.I)

lemma continuous_ph (σ : Perm (Fin (m + 1))) : Continuous fun θ : Mat m => ph θ σ := by
  unfold ph
  refine continuous_finsetSum _ fun i _ => ?_
  unfold ext0
  refine Fin.cases ?_ (fun i => ?_) i
  · exact continuous_const
  · refine Fin.cases ?_ (fun j => ?_) (σ i.succ)
    · exact continuous_const
    · exact continuous_apply (i, j)

lemma continuous_Ec (x : Mat (m + 1)) : Continuous (Ec x) := by
  unfold Ec
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact (Complex.continuous_ofReal.comp (continuous_ph σ)).mul continuous_const

/-- One angle: orthogonality of the characters. -/
lemma char_one (a b : ℕ) : ∫ t in Set.Ioc (-Real.pi) Real.pi, Complex.exp ((t * ((a : ℝ) - b) : ℝ) * Complex.I) =
    if a = b then (2 * Real.pi : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h
    simp
    ring
  · have hz : ((a : ℤ) - b : ℤ) ≠ 0 := by omega
    have hc : (((a : ℤ) - b : ℤ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hz) Complex.I_ne_zero
    have e : ∀ t : ℝ, Complex.exp ((t * ((a : ℝ) - b) : ℝ) * Complex.I) =
        Complex.exp ((((a : ℤ) - b : ℤ) : ℂ) * Complex.I * t) := by
      intro t; congr 1; push_cast; ring
    simp only [e]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨(a : ℤ) - b, by push_cast; ring⟩

lemma norm_Ec_pow (x : Mat (m + 1)) (θ : Mat m) : ((‖Ec x θ‖ ^ (2 * n) : ℝ) : ℂ) =
    ∑ π : Fin n → Perm (Fin (m + 1)), ∑ ρ : Fin n → Perm (Fin (m + 1)), (mono x π ρ : ℂ) *
      ∏ q : Fin m × Fin m, Complex.exp ((θ q * ((cc π (q.1.succ, q.2.succ) : ℝ) - cc ρ (q.1.succ, q.2.succ)) : ℝ) *
        Complex.I) := by
  have h1 : ((‖Ec x θ‖ ^ (2 * n) : ℝ) : ℂ) = Ec x θ ^ n * (starRingEnd ℂ (Ec x θ)) ^ n := by
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    push_cast
    rfl
  have h2 : starRingEnd ℂ (Ec x θ) = ∑ σ, (tp x σ : ℂ) * Complex.exp (-(ph θ σ * Complex.I)) := by
    unfold Ec
    rw [map_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have pw : ∀ f : Perm (Fin (m + 1)) → ℂ, (∑ σ, f σ) ^ n = ∑ π : Fin n → Perm (Fin (m + 1)), ∏ v, f (π v) := by
    intro f
    rw [← Fin.prod_const, Fintype.prod_sum]
  rw [h1, h2, Ec, pw, pw, sum_mul_sum]
  refine sum_congr rfl fun π _ => sum_congr rfl fun ρ _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum, mono_eq]
  push_cast
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  have a := sum_ph θ π
  have b := sum_ph θ ρ
  rw [sum_neg_distrib, ← sum_mul, ← sum_mul, ← sub_eq_add_neg, ← sub_mul]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, a, b]
  push_cast
  rw [← sum_sub_distrib, sum_mul]
  exact sum_congr rfl fun q _ => by ring

/-- The angular mean of `|per (x e^{iθ})|^(2n)` is a polynomial in `x`. -/
theorem angular (x : Mat (m + 1)) :
    ∫ θ, ‖Ec x θ‖ ^ (2 * n) ∂cubeM m =
      (2 * Real.pi) ^ (m * m) * Wtab (n := n) (fun _ _ => True) x := by
  have key : ((∫ θ, ‖Ec x θ‖ ^ (2 * n) ∂cubeM m : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (m * m) * Wtab (n := n) (fun _ _ => True) x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [norm_Ec_pow]
    have ci : ∀ (π ρ : Fin n → Perm (Fin (m + 1))), Integrable (fun θ : Mat m => (mono x π ρ : ℂ) *
        ∏ q : Fin m × Fin m, Complex.exp ((θ q * ((cc π (q.1.succ, q.2.succ) : ℝ) -
          cc ρ (q.1.succ, q.2.succ)) : ℝ) * Complex.I)) (cubeM m) := by
      intro π ρ
      refine Integrable.const_mul ?_ _
      refine Integrable.fintype_prod (ι := Fin m × Fin m) (𝕜 := ℂ)
        (f := fun q t => Complex.exp ((t * ((cc π (q.1.succ, q.2.succ) : ℝ) -
          cc ρ (q.1.succ, q.2.succ)) : ℝ) * Complex.I))
        (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)) fun q => ?_
      refine (Continuous.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      fun_prop
    rw [integral_finsetSum _ fun π _ => integrable_finsetSum _ fun ρ _ => ci π ρ]
    unfold Wtab
    rw [mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [integral_finsetSum _ fun ρ _ => ci π ρ, mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun ρ _ => ?_
    have e := integral_fintype_prod_eq_prod (ι := Fin m × Fin m) (𝕜 := ℂ)
      (fun q t => Complex.exp ((t * ((cc π (q.1.succ, q.2.succ) : ℝ) -
          cc ρ (q.1.succ, q.2.succ)) : ℝ) * Complex.I))
      (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi))
    rw [integral_const_mul]
    unfold cubeM
    rw [e]
    simp only [char_one]
    by_cases hS : Same π ρ
    · have : ∀ q : Fin m × Fin m, (if cc π (q.1.succ, q.2.succ) = cc ρ (q.1.succ, q.2.succ)
          then (2 * Real.pi : ℂ) else 0) = 2 * Real.pi := fun q => if_pos (hS _)
      rw [prod_congr rfl fun q _ => this q, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]
      simp only [hS, and_self, if_true]
      push_cast
      ring
    · have : ∃ q : Fin m × Fin m, cc π (q.1.succ, q.2.succ) ≠ cc ρ (q.1.succ, q.2.succ) := by
        by_contra c
        exact hS (cc_eq π ρ fun q => not_not.1 fun hq => c ⟨q, hq⟩)
      obtain ⟨q, hq⟩ := this
      rw [prod_eq_zero (mem_univ q) (if_neg hq)]
      simp [hS]
  exact_mod_cast key

end

end LatinSeq.Gauss
