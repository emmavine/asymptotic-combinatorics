module

public import Duplex.Pairs.Contraction

@[expose] public section

/-!
# Degrees, linearity and scaling

With `q` pairs only the monomials of degree `2 q` count. Hence `pairings` is linear, and for the matrix `B τ` its
coefficient of degree `q` in `τ` is `level B q`.
-/

namespace Duplex.Pairs
open Finset
open scoped BigOperators Classical

noncomputable section
variable {σ A : Type} [Fintype σ] [CommRing A] [Algebra ℚ A]

lemma level_C (M : Matrix σ σ A) (q : ℕ) (a : A) : level M (q + 1) (MvPolynomial.C a) = 0 := by
  simp [level, pow_succ, lap_apply, laplace]

lemma monomial_split {s : σ →₀ ℕ} {i : σ} (h : s i ≠ 0) (a : A) :
    MvPolynomial.monomial s a = MvPolynomial.X i * MvPolynomial.monomial (s - Finsupp.single i 1) a := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))]

lemma degree_sub {s : σ →₀ ℕ} {i : σ} (h : s i ≠ 0) : (s - Finsupp.single i 1).degree + 1 = s.degree := by
  have := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h)))
  rwa [map_add, Finsupp.degree_single] at this

/-- Only the degree `2 q` is read. -/
theorem level_monomial (M : Matrix σ σ A) (hM : M.IsSymm) (q : ℕ) :
    ∀ (s : σ →₀ ℕ) (a : A), s.degree ≠ 2 * q → level M q (MvPolynomial.monomial s a) = 0 := by
  induction q with
  | zero =>
    intro s a h
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra! c
      exact h (by rw [show s = 0 from Finsupp.ext c]; simp)
    rw [monomial_split hi, level_zero_X]
  | succ q ih =>
    intro s a h
    by_cases z : ∃ i, s i ≠ 0
    · obtain ⟨i, hi⟩ := z
      rw [monomial_split hi, level_X M hM]
      refine sum_eq_zero fun j _ => ?_
      rw [MvPolynomial.pderiv_monomial]
      by_cases c : (s - Finsupp.single i 1 : σ →₀ ℕ) j = 0
      · rw [c]; simp
      · rw [ih _ _ (by have := degree_sub hi; have := degree_sub c; omega), mul_zero]
    · push Not at z
      rw [show s = 0 from Finsupp.ext z]
      exact level_C M q a

lemma level_eq_zero (M : Matrix σ σ A) (hM : M.IsSymm) (q : ℕ) (f : MvPolynomial σ A)
    (h : ∀ s ∈ f.support, s.degree ≠ 2 * q) : level M q f = 0 := by
  rw [f.as_sum, map_sum]
  exact sum_eq_zero fun s hs => level_monomial M hM q s _ (h s hs)

/-- The value only depends on the coefficients of degree `2 q`. -/
theorem level_congr (M : Matrix σ σ A) (hM : M.IsSymm) (q : ℕ) (f g : MvPolynomial σ A)
    (h : ∀ s : σ →₀ ℕ, s.degree = 2 * q → f.coeff s = g.coeff s) : level M q f = level M q g := by
  rw [← sub_eq_zero, ← map_sub]
  refine level_eq_zero M hM q _ fun s hs c => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, h s c, sub_self] at hs
  exact hs rfl

lemma level_homogeneous (M : Matrix σ σ A) (hM : M.IsSymm) (q d : ℕ) (f : MvPolynomial σ A) (h : f.IsHomogeneous d)
    (n : d ≠ 2 * q) : level M q f = 0 :=
  level_eq_zero M hM q f fun s hs => by
    have := h (MvPolynomial.mem_support_iff.1 hs)
    have e := DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := σ) (R := ℕ)) s
    change _ = Finsupp.weight 1 s at e
    omega

/-- A homogeneous factor of large degree kills the value. -/
lemma level_factor (M : Matrix σ σ A) (hM : M.IsSymm) (q d : ℕ) (p f : MvPolynomial σ A) (h : p.IsHomogeneous d)
    (n : 2 * q < d) : level M q (p * f) = 0 := by
  rw [f.as_sum, mul_sum, map_sum]
  exact sum_eq_zero fun s _ => level_homogeneous M hM q (d + s.degree) _
    (h.mul (MvPolynomial.isHomogeneous_monomial _ rfl)) (by omega)

lemma level_large (M : Matrix σ σ A) (hM : M.IsSymm) (q : ℕ) (f : MvPolynomial σ A) (h : f.totalDegree < 2 * q) :
    level M q f = 0 :=
  level_eq_zero M hM q f fun s hs => by
    have := MvPolynomial.le_totalDegree hs
    rw [Finsupp.degree_apply]
    simp only [Finsupp.sum] at this
    omega

lemma pairings_eq (M : Matrix σ σ A) (hM : M.IsSymm) (f : MvPolynomial σ A) {n : ℕ} (h : f.totalDegree < n) :
    pairings M f = ∑ q ∈ range n, level M q f := by
  have e : pairings M f = ∑ q ∈ range (f.totalDegree + 1), level M q f :=
    sum_congr rfl fun q _ => by simp [level, lap_pow]
  rw [e]
  refine sum_subset (range_subset_range.2 h) fun q _ hq => level_large M hM q f ?_
  rw [mem_range] at hq
  omega

/-- `pairings` as a linear map. -/
def total (M : Matrix σ σ A) (hM : M.IsSymm) : MvPolynomial σ A →ₗ[A] A where
  toFun := pairings M
  map_add' f g := by
    have a := pairings_eq M hM f (n := f.totalDegree + g.totalDegree + (f + g).totalDegree + 1) (by omega)
    have b := pairings_eq M hM g (n := f.totalDegree + g.totalDegree + (f + g).totalDegree + 1) (by omega)
    have c := pairings_eq M hM (f + g) (n := f.totalDegree + g.totalDegree + (f + g).totalDegree + 1) (by omega)
    rw [a, b, c, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => map_add _ _ _
  map_smul' c f := by
    have a := pairings_eq M hM f (n := f.totalDegree + (c • f).totalDegree + 1) (by omega)
    have b := pairings_eq M hM (c • f) (n := f.totalDegree + (c • f).totalDegree + 1) (by omega)
    rw [a, b, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun q _ => map_smul _ _ _

lemma total_one (M : Matrix σ σ A) (hM : M.IsSymm) : total M hM 1 = 1 := by
  change pairings M 1 = 1
  rw [pairings_eq M hM 1 (n := 1) (by simp)]
  simp [level_zero]

theorem total_X (M : Matrix σ σ A) (hM : M.IsSymm) (i : σ) (f : MvPolynomial σ A) :
    total M hM (MvPolynomial.X i * f) = ∑ j, M i j * total M hM (MvPolynomial.pderiv j f) := by
  let n := (MvPolynomial.X i * f).totalDegree + ∑ j, (MvPolynomial.pderiv j f).totalDegree + 1
  have a : total M hM (MvPolynomial.X i * f) = ∑ q ∈ range (n + 1), level M q (MvPolynomial.X i * f) :=
    pairings_eq M hM _ (by omega)
  have b (j : σ) : total M hM (MvPolynomial.pderiv j f) = ∑ q ∈ range n, level M q (MvPolynomial.pderiv j f) :=
    pairings_eq M hM _ (by
      have := single_le_sum (f := fun j => (MvPolynomial.pderiv j f).totalDegree) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega)
  rw [a, sum_range_succ', level_zero_X, add_zero]
  simp only [b, mul_sum, level_X M hM]
  exact sum_comm

/-! ### Scaling -/

/-- The matrix `B τ`. -/
def scaled (B : Matrix σ σ A) : Matrix σ σ (PowerSeries A) := Matrix.of fun v w => PowerSeries.C (B v w) * PowerSeries.X

end

end Duplex.Pairs
