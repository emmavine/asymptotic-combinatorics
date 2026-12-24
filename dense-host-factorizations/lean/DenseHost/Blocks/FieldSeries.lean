module

public import Mathlib

@[expose] public section

/-!
# `FieldRem`, part 1: the power series of `P · exp W` for polynomials `P`, `W` with `W(0) = 0`
-/

namespace DenseHost.Blocks.Series

open Finset Filter MvPolynomial
open scoped Nat Topology

noncomputable section

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Total degree of an exponent. -/
def dg (α : K →₀ ℕ) : ℕ := ∑ p, α p

lemma dg_add (α β : K →₀ ℕ) : dg (α + β) = dg α + dg β := by
  simp [dg, sum_add_distrib]

lemma dg_eq_zero (α : K →₀ ℕ) : dg α = 0 ↔ α = 0 := by
  unfold dg
  rw [sum_eq_zero_iff]
  exact ⟨fun h => Finsupp.ext fun p => h p (mem_univ _), fun h p _ => by simp [h]⟩

/-- All monomials of `f` have degree at least `n`. -/
def Low {R : Type} [CommSemiring R] (n : ℕ) (f : MvPolynomial K R) : Prop := ∀ α, dg α < n → f.coeff α = 0

section Low

variable {R : Type} [CommRing R]

lemma Low.add {n : ℕ} {f g : MvPolynomial K R} (hf : Low n f) (hg : Low n g) : Low n (f + g) := fun α h => by
  rw [MvPolynomial.coeff_add, hf α h, hg α h, add_zero]

lemma Low.sub {n : ℕ} {f g : MvPolynomial K R} (hf : Low n f) (hg : Low n g) : Low n (f - g) := fun α h => by
  rw [MvPolynomial.coeff_sub, hf α h, hg α h, sub_zero]

lemma Low.neg {n : ℕ} {f : MvPolynomial K R} (hf : Low n f) : Low n (-f) := fun α h => by
  rw [MvPolynomial.coeff_neg, hf α h, neg_zero]

lemma Low.mono {m n : ℕ} {f : MvPolynomial K R} (hf : Low n f) (h : m ≤ n) : Low m f :=
  fun α ha => hf α (ha.trans_le h)

lemma low_zero (f : MvPolynomial K R) : Low 0 f := fun _ h => absurd h (Nat.not_lt_zero _)

lemma Low.mul {m n l : ℕ} {f g : MvPolynomial K R} (hf : Low m f) (hg : Low n g) (h : l ≤ m + n) :
    Low l (f * g) := by
  intro α ha
  rw [MvPolynomial.coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have := dg_add x.1 x.2
  rw [hx] at this
  rcases lt_or_ge (dg x.1) m with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma low_X (p : K) : Low 1 (X p : MvPolynomial K R) := by
  intro α ha
  have : α = 0 := (dg_eq_zero α).1 (by omega)
  rw [this, MvPolynomial.coeff_zero_X]

lemma low_C_mul {n : ℕ} {f : MvPolynomial K R} (a : R) (hf : Low n f) : Low n (C a * f) := fun α h => by
  rw [MvPolynomial.coeff_C_mul, hf α h, mul_zero]

lemma low_sum {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → MvPolynomial K R) (h : ∀ i ∈ s, Low n (f i)) :
    Low n (∑ i ∈ s, f i) := fun α ha => by
  rw [MvPolynomial.coeff_sum]; exact sum_eq_zero fun i hi => h i hi α ha

lemma low_prod_X (D : Finset K) : Low D.card (∏ p ∈ D, X p : MvPolynomial K R) := by
  induction D using Finset.induction with
  | empty => exact low_zero _
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    exact (low_X a).mul ih (by omega)

lemma Low.pow {f : MvPolynomial K R} (hf : Low 1 f) (j : ℕ) : Low j (f ^ j) := by
  induction j with
  | zero => exact low_zero _
  | succ j ih => rw [pow_succ]; exact ih.mul hf le_rfl

end Low

/-- `F` majorises `f` coefficient by coefficient. -/
def Maj (f : MvPolynomial K ℂ) (F : MvPolynomial K ℝ) : Prop := ∀ α, ‖f.coeff α‖ ≤ F.coeff α

lemma Maj.nonneg {f : MvPolynomial K ℂ} {F} (h : Maj f F) (α : K →₀ ℕ) : 0 ≤ F.coeff α :=
  (norm_nonneg _).trans (h α)

lemma Maj.add {f g : MvPolynomial K ℂ} {F G} (hf : Maj f F) (hg : Maj g G) : Maj (f + g) (F + G) := fun α => by
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact (norm_add_le _ _).trans (add_le_add (hf α) (hg α))

lemma Maj.neg {f : MvPolynomial K ℂ} {F} (hf : Maj f F) : Maj (-f) F := fun α => by
  rw [MvPolynomial.coeff_neg, norm_neg]; exact hf α

lemma Maj.mul {f g : MvPolynomial K ℂ} {F G} (hf : Maj f F) (hg : Maj g G) : Maj (f * g) (F * G) := fun α => by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) (hf.nonneg _)

lemma maj_C (a : ℂ) (b : ℝ) (h : ‖a‖ ≤ b) : Maj (C a : MvPolynomial K ℂ) (C b) := fun α => by
  rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]; split_ifs
  exacts [h, by simp]

lemma maj_one : Maj (1 : MvPolynomial K ℂ) 1 := by
  simpa using maj_C (K := K) 1 1 (by simp)

lemma maj_X (p : K) : Maj (X p) (X p) := fun α => by
  rw [MvPolynomial.coeff_X', MvPolynomial.coeff_X']; split_ifs <;> simp

lemma maj_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial K ℂ) (F : ι → MvPolynomial K ℝ)
    (h : ∀ i ∈ s, Maj (f i) (F i)) : Maj (∑ i ∈ s, f i) (∑ i ∈ s, F i) := fun α => by
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => h i hi α)

lemma maj_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial K ℂ) (F : ι → MvPolynomial K ℝ)
    (h : ∀ i ∈ s, Maj (f i) (F i)) : Maj (∏ i ∈ s, f i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using maj_one
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Maj.pow {f : MvPolynomial K ℂ} {F} (hf : Maj f F) (j : ℕ) : Maj (f ^ j) (F ^ j) := by
  induction j with
  | zero => simpa using maj_one
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul hf

/-- The truncated exponential. -/
def tr {R : Type} [CommSemiring R] [Algebra ℚ R] (W : MvPolynomial K R) (J : ℕ) : MvPolynomial K R :=
  ∑ j ∈ range (J + 1), C (algebraMap ℚ R (j ! : ℚ)⁻¹) * W ^ j

lemma trC (j : ℕ) : algebraMap ℚ ℂ (j ! : ℚ)⁻¹ = ((j ! : ℂ))⁻¹ := by simp

lemma trR (j : ℕ) : algebraMap ℚ ℝ (j ! : ℚ)⁻¹ = ((j ! : ℝ))⁻¹ := by simp

/-- The coefficients of `P · exp W`. -/
def cf {R : Type} [CommSemiring R] [Algebra ℚ R] (P W : MvPolynomial K R) (α : K →₀ ℕ) : R :=
  (P * tr W (dg α)).coeff α

lemma coeff_stable {R : Type} [CommRing R] [Algebra ℚ R] (P W : MvPolynomial K R) (hW : Low 1 W) (α : K →₀ ℕ)
    {J : ℕ} (hJ : dg α ≤ J) : (P * tr W J).coeff α = cf P W α := by
  unfold cf tr
  rw [mul_sum, mul_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  symm
  refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
  rw [mem_range, not_lt] at hj
  exact (low_zero P).mul (low_C_mul _ (hW.pow j)) (l := j) (by omega) α (by omega)

lemma maj_tr {W : MvPolynomial K ℂ} {W'} (h : Maj W W') (J : ℕ) : Maj (tr W J) (tr W' J) := by
  refine maj_sum _ _ _ fun j _ => (maj_C _ _ ?_).mul (h.pow j)
  rw [trC, trR, norm_inv, Complex.norm_natCast]

variable {P W : MvPolynomial K ℂ} {P' W' : MvPolynomial K ℝ}

lemma coeff_tr_mono (hP : Maj P P') (hW : Maj W W') (α : K →₀ ℕ) (J : ℕ) (hW1 : Low 1 W') :
    (P' * tr W' J).coeff α ≤ cf P' W' α := by
  rcases le_total (dg α) J with h | h
  · rw [coeff_stable P' W' hW1 α h]
  unfold cf tr
  rw [mul_sum, mul_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => ?_
  refine (hP.mul ((maj_C (K := K) ((j ! : ℂ))⁻¹ _ ?_).mul (hW.pow j))).nonneg α
  rw [trR, norm_inv, Complex.norm_natCast]

lemma norm_coeff_tr (hP : Maj P P') (hW : Maj W W') (hW1 : Low 1 W') (α : K →₀ ℕ) (J : ℕ) :
    ‖(P * tr W J).coeff α‖ ≤ cf P' W' α :=
  ((hP.mul (maj_tr hW J)) α).trans (coeff_tr_mono hP hW α J hW1)

lemma norm_cf (hP : Maj P P') (hW : Maj W W') (hW1 : Low 1 W') (α : K →₀ ℕ) : ‖cf P W α‖ ≤ cf P' W' α :=
  norm_coeff_tr hP hW hW1 α _

/-- The monomial `t^α`. -/
def mon {R : Type} [CommMonoid R] (t : K → R) (α : K →₀ ℕ) : R := ∏ p, t p ^ α p

lemma eval_eq {R : Type} [CommSemiring R] (t : K → R) (f : MvPolynomial K R) :
    eval t f = ∑ α ∈ f.support, f.coeff α * mon t α := by
  rw [eval_eq']
  rfl

lemma sum_coeff_le (F : MvPolynomial K ℝ) (hF : ∀ α, 0 ≤ F.coeff α) (t : K → ℝ) (ht : ∀ p, 0 ≤ t p)
    (A : Finset (K →₀ ℕ)) : ∑ α ∈ A, F.coeff α * mon t α ≤ eval t F := by
  classical
  have m0 : ∀ α, 0 ≤ mon t α := fun α => prod_nonneg fun p _ => pow_nonneg (ht p) _
  rw [eval_eq]
  have h : ∑ α ∈ A, F.coeff α * mon t α = ∑ α ∈ A ∩ F.support, F.coeff α * mon t α := by
    symm
    refine sum_subset inter_subset_left fun α hα h => ?_
    have : α ∉ F.support := fun c => h (mem_inter.2 ⟨hα, c⟩)
    rw [notMem_support_iff.1 this, zero_mul]
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun α _ _ => mul_nonneg (hF α) (m0 α)

/-- The majorant bound on the coefficients. -/
lemma sum_cf_le (hP : Maj P P') (hW : Maj W W') (hW1 : Low 1 W') (t : K → ℝ) (ht : ∀ p, 0 ≤ t p)
    (A : Finset (K →₀ ℕ)) : ∑ α ∈ A, cf P' W' α * mon t α ≤ eval t P' * Real.exp (eval t W') := by
  set J := A.sup dg with hJ
  have e : ∑ α ∈ A, cf P' W' α * mon t α = ∑ α ∈ A, (P' * tr W' J).coeff α * mon t α :=
    sum_congr rfl fun α hα => by rw [coeff_stable P' W' hW1 α (le_sup hα)]
  have nnP : ∀ α, 0 ≤ P'.coeff α := hP.nonneg
  have nn : ∀ α, 0 ≤ (P' * tr W' J).coeff α := (hP.mul (maj_tr hW J)).nonneg
  have ev0 : ∀ (F : MvPolynomial K ℝ), (∀ α, 0 ≤ F.coeff α) → 0 ≤ eval t F := fun F hF => by
    have := sum_coeff_le F hF t ht ∅
    simpa using this
  rw [e]
  refine (sum_coeff_le _ nn t ht A).trans ?_
  rw [map_mul]
  refine mul_le_mul_of_nonneg_left ?_ (ev0 _ nnP)
  unfold tr
  rw [map_sum]
  have h := Real.sum_le_exp_of_nonneg (ev0 _ hW.nonneg) (J + 1)
  refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) h
  rw [map_mul, eval_C, map_pow, trR, inv_mul_eq_div]

lemma summable_cf (hP : Maj P P') (hW : Maj W W') (hW1 : Low 1 W') (t : K → ℝ) (ht : ∀ p, 0 ≤ t p) :
    Summable fun α => cf P' W' α * mon t α :=
  summable_of_sum_le (fun α => mul_nonneg ((norm_nonneg _).trans (norm_cf hP hW hW1 α))
    (prod_nonneg fun p _ => pow_nonneg (ht p) _)) (sum_cf_le hP hW hW1 t ht)

lemma norm_mon (z : K → ℂ) (α : K →₀ ℕ) : ‖mon z α‖ = mon (fun p => ‖z p‖) α := by
  simp [mon, norm_prod]

lemma summable_norm_cf (hP : Maj P P') (hW : Maj W W') (hW1 : Low 1 W') (z : K → ℂ) :
    Summable fun α => ‖cf P W α * mon z α‖ := by
  refine (summable_cf hP hW hW1 (fun p => ‖z p‖) fun p => norm_nonneg _).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun α => ?_
  rw [norm_mul, norm_mon]
  exact mul_le_mul_of_nonneg_right (norm_cf hP hW hW1 α) (prod_nonneg fun p _ => pow_nonneg (norm_nonneg _) _)

/-- The series of `P · exp W`. -/
theorem hasSum_cf (hP : Maj P P') (hW : Maj W W') (hW1 : Low 1 W') (hW0 : Low 1 W) (z : K → ℂ) :
    HasSum (fun α => cf P W α * mon z α) (eval z P * Complex.exp (eval z W)) := by
  have S := (summable_norm_cf hP hW hW1 z).of_norm
  have T1 : Tendsto (fun J => ∑' α, (P * tr W J).coeff α * mon z α) atTop (𝓝 (∑' α, cf P W α * mon z α)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_cf hP hW hW1 (fun p => ‖z p‖) fun p => norm_nonneg _)
      (fun α => ?_) (Eventually.of_forall fun J α => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (dg α)] with J hJ
      rw [coeff_stable P W hW0 α hJ]
    · rw [norm_mul, norm_mon]
      exact mul_le_mul_of_nonneg_right (norm_coeff_tr hP hW hW1 α J)
        (prod_nonneg fun p _ => pow_nonneg (norm_nonneg _) _)
  have e : ∀ J, ∑' α, (P * tr W J).coeff α * mon z α = eval z P * ∑ j ∈ range (J + 1), eval z W ^ j / j ! := by
    intro J
    rw [tsum_eq_sum (s := (P * tr W J).support) fun α hα => by rw [notMem_support_iff.1 hα, zero_mul],
      ← eval_eq, map_mul]
    unfold tr
    rw [map_sum]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [map_mul, eval_C, map_pow, trC, inv_mul_eq_div]
  have T2 : Tendsto (fun J => ∑' α, (P * tr W J).coeff α * mon z α) atTop
      (𝓝 (eval z P * Complex.exp (eval z W))) := by
    simp only [e]
    refine Tendsto.const_mul _ ?_
    have h := (NormedSpace.expSeries_div_hasSum_exp (eval z W)).tendsto_sum_nat
    rw [← Complex.exp_eq_exp_ℂ] at h
    exact h.comp (tendsto_add_atTop_nat 1)
  rw [← tendsto_nhds_unique T1 T2]
  exact S.hasSum

end

end DenseHost.Blocks.Series
