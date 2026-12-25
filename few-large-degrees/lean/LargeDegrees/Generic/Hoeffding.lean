module

public import LargeDegrees.Constants.Gauss

@[expose] public section

/-!
# Hoeffding decomposition of a cubic form in independent standard normal variables

For a symmetric real tensor `F` on a finite index set, `cubic F g = ∑ F a b c * g a * g b * g c`. The part that
depends on one variable at a time is `∑ a, F a a a * g a ^ 3 + 3 * (∑ b ≠ a, F a b b) * g a`; `rest F` is the
remainder. We compute the second moment of `rest F` and show that the two parts are orthogonal. The tool is Gaussian
integration by parts for polynomials.
-/

namespace LargeDegrees.Generic

open MeasureTheory ProbabilityTheory Finset MvPolynomial LargeDegrees.Constants

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### One variable -/

lemma integral_odd {f : ℝ → ℝ} (h : ∀ x, f (-x) = -f x) : ∫ x, f x ∂gaussianReal 0 1 = 0 := by
  have e : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have k : ∫ x, f x ∂gaussianReal 0 1 = ∫ x, f (-x) ∂gaussianReal 0 1 := by
    conv_lhs => rw [← e]
    exact integral_map_equiv (MeasurableEquiv.neg ℝ) f
  simp_rw [h, integral_neg] at k
  linarith

lemma integrable_pow_gauss (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (n : NNReal)).integrable_norm_pow'
  refine h.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  simp

lemma moment_rec (n : ℕ) :
    ∫ x, x ^ (n + 1) ∂gaussianReal 0 1 = n * ∫ x, x ^ (n - 1) ∂gaussianReal 0 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [integral_odd fun x => (Odd.neg_pow ⟨k, rfl⟩ x)]
    rcases k with - | k
    · simp
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, integral_odd fun x => (Odd.neg_pow ⟨k, rfl⟩ x), mul_zero]
  · have h1 := Constants.moment_one (k + 1)
    have h2 := Constants.moment_one k
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at h1
    rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel, h2]
    rcases k with - | k
    · simp
    · rw [show 2 * (k + 1) + 1 = (2 * (k + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two]
      push_cast
      rfl

/-! ### Integration by parts -/

lemma eval_mono (m : ι →₀ ℕ) (c : ℝ) (g : ι → ℝ) : eval g (monomial m c) = c * ∏ i, g i ^ m i := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]

lemma integrable_eval (p : MvPolynomial ι ℝ) : Integrable (fun g => eval g p) (std ι) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    simp_rw [eval_mono]
    exact (Integrable.fintype_prod (f := fun i x => x ^ m i) fun i => integrable_pow_gauss (m i)).const_mul c
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq

/-- The expectation of a polynomial of independent standard normal variables. -/
def Ex : MvPolynomial ι ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ g, eval g p ∂std ι
  map_add' p q := by simp_rw [map_add]; exact integral_add (integrable_eval p) (integrable_eval q)
  map_smul' c p := by simp_rw [smul_eval, integral_const_mul]; rfl

lemma Ex_apply (p : MvPolynomial ι ℝ) : Ex p = ∫ g, eval g p ∂std ι := rfl

lemma Ex_C_mul (c : ℝ) (p : MvPolynomial ι ℝ) : Ex (C c * p) = c * Ex p := by
  rw [C_mul', map_smul, smul_eq_mul]

lemma Ex_C (c : ℝ) : Ex (C c : MvPolynomial ι ℝ) = c := by simp [Ex_apply]

lemma Ex_mono (m : ι →₀ ℕ) (c : ℝ) :
    Ex (monomial m c) = c * ∏ i, ∫ x, x ^ m i ∂gaussianReal 0 1 := by
  rw [Ex_apply]
  simp_rw [eval_mono, integral_const_mul]
  rw [std, integral_fintype_prod_eq_prod (f := fun i x => x ^ m i)]

/-- Gaussian integration by parts. -/
lemma stein (a : ι) (p : MvPolynomial ι ℝ) : Ex (X a * p) = Ex (pderiv a p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [pderiv_monomial, X, monomial_mul_monomial, one_mul, Ex_mono, Ex_mono, mul_assoc,
      ← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ _ (mem_univ a)]
    have h : ∀ i ∈ univ.erase a, i ≠ a := fun i hi => ne_of_mem_erase hi
    rw [prod_congr rfl fun i hi => by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (h i hi), zero_add],
      prod_congr (g := fun i => ∫ x, x ^ ((m - Finsupp.single a 1 : ι →₀ ℕ) i) ∂gaussianReal 0 1) rfl
        fun i hi => by rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (h i hi), Nat.sub_zero]]
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [add_comm 1, moment_rec]
    ring
  | add p q hp hq => rw [mul_add, map_add, map_add, map_add, hp, hq]

/-- Kronecker symbol. -/
def dl (a b : ι) : ℝ := if a = b then 1 else 0

lemma pderiv_X_mul (a b : ι) (p : MvPolynomial ι ℝ) :
    pderiv a (X b * p) = C (dl a b) * p + X b * pderiv a p := by
  rw [pderiv_mul]
  congr 2
  by_cases h : a = b
  · subst h; simp [dl]
  · rw [pderiv_X_of_ne (Ne.symm h)]; simp [dl, h]

lemma stein_three (a b c : ι) (p : MvPolynomial ι ℝ) :
    Ex (X a * (X b * (X c * p))) = Ex (pderiv c (pderiv b (pderiv a p)))
      + dl a b * Ex (pderiv c p) + dl a c * Ex (pderiv b p) + dl b c * Ex (pderiv a p) := by
  rw [stein, pderiv_X_mul, map_add, Ex_C_mul, stein, stein, pderiv_X_mul, map_add, map_add, pderiv_C_mul, Ex_C_mul,
    pderiv_X_mul, map_add, Ex_C_mul, stein]
  ring

/-! ### The third chaos -/

/-- Symmetric tensors. -/
structure Symm3 (F : ι → ι → ι → ℝ) : Prop where
  swap12 : ∀ a b c, F a b c = F b a c
  swap23 : ∀ a b c, F a b c = F a c b

/-- `∑ T a b c X_a X_b X_c`. -/
def cubicP (T : ι → ι → ι → ℝ) : MvPolynomial ι ℝ := ∑ a, ∑ b, ∑ c, C (T a b c) * (X a * (X b * X c))

/-- `∑ β c X_c`. -/
def linP (β : ι → ℝ) : MvPolynomial ι ℝ := ∑ c, C (β c) * X c

/-- The projection of `cubicP T` on the third chaos. -/
def hermP (T : ι → ι → ι → ℝ) : MvPolynomial ι ℝ := cubicP T - linP fun c => 3 * ∑ b, T c b b

lemma Ex_linP_mul (β : ι → ℝ) (p : MvPolynomial ι ℝ) : Ex (linP β * p) = ∑ c, β c * Ex (pderiv c p) := by
  simp_rw [linP, sum_mul, map_sum, mul_assoc, Ex_C_mul, stein]

lemma Ex_cubicP_mul (T : ι → ι → ι → ℝ) (p : MvPolynomial ι ℝ) :
    Ex (cubicP T * p) = ∑ a, ∑ b, ∑ c, T a b c * Ex (X a * (X b * (X c * p))) := by
  simp_rw [cubicP, sum_mul, map_sum, mul_assoc, Ex_C_mul]

lemma sum_dl (a : ι) (f : ι → ℝ) : ∑ b, dl a b * f b = f a := by simp [dl]

lemma sum_C_dl (a : ι) (f : ι → MvPolynomial ι ℝ) : ∑ b, C (dl a b) * f b = f a := by
  rw [sum_eq_single a (fun b _ h => by simp [dl, Ne.symm h]) (fun h => absurd (mem_univ a) h)]
  simp [dl]

lemma Ex_hermP_mul {T : ι → ι → ι → ℝ} (hT : Symm3 T) (p : MvPolynomial ι ℝ) :
    Ex (hermP T * p) = ∑ a, ∑ b, ∑ c, T a b c * Ex (pderiv c (pderiv b (pderiv a p))) := by
  have e1 : ∑ a, ∑ b, ∑ c, T a b c * (dl a b * Ex (pderiv c p)) = ∑ c, (∑ b, T c b b) * Ex (pderiv c p) := by
    have h : ∀ a, ∑ b, ∑ c, T a b c * (dl a b * Ex (pderiv c p)) = ∑ c, T c a a * Ex (pderiv c p) := fun a => by
      rw [← sum_dl a fun b => ∑ c, T c b a * Ex (pderiv c p)]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [hT.swap23 a b c, hT.swap12 a c b, hT.swap23 c a b]
      ring
    simp_rw [h, sum_mul]
    exact sum_comm
  have e2 : ∑ a, ∑ b, ∑ c, T a b c * (dl a c * Ex (pderiv b p)) = ∑ c, (∑ b, T c b b) * Ex (pderiv c p) := by
    have h : ∀ a b, ∑ c, T a b c * (dl a c * Ex (pderiv b p)) = T b a a * Ex (pderiv b p) := fun a b => by
      rw [← sum_dl a fun c => T b a c * Ex (pderiv b p)]
      refine sum_congr rfl fun c _ => ?_
      rw [hT.swap12 a b c]
      ring
    simp_rw [h, sum_mul]
    exact sum_comm
  have e3 : ∑ a, ∑ b, ∑ c, T a b c * (dl b c * Ex (pderiv a p)) = ∑ c, (∑ b, T c b b) * Ex (pderiv c p) := by
    have h : ∀ a b, ∑ c, T a b c * (dl b c * Ex (pderiv a p)) = T a b b * Ex (pderiv a p) := fun a b => by
      rw [← sum_dl b fun c => T a b c * Ex (pderiv a p)]
      exact sum_congr rfl fun c _ => by ring
    simp_rw [h, sum_mul]
  rw [hermP, sub_mul, map_sub, Ex_cubicP_mul, Ex_linP_mul]
  simp_rw [stein_three, mul_add, sum_add_distrib]
  rw [e1, e2, e3]
  simp_rw [mul_assoc, ← mul_sum]
  ring

/-- `∑ H b c X_b X_c`. -/
def quadP (H : ι → ι → ℝ) : MvPolynomial ι ℝ := ∑ b, ∑ c, C (H b c) * (X b * X c)

lemma pderiv_linP (a : ι) (β : ι → ℝ) : pderiv a (linP β) = C (β a) := by
  rw [← sum_C_dl a fun c => C (β c), linP, map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [pderiv_C_mul, ← mul_one (X c), pderiv_X_mul, pderiv_one]
  ring

lemma pderiv_quadP (a : ι) {H : ι → ι → ℝ} (hH : ∀ b c, H b c = H c b) :
    pderiv a (quadP H) = C 2 * linP (H a) := by
  have h1 : ∑ b, ∑ c, C (dl a b) * (C (H b c) * X c) = linP (H a) := by
    simp_rw [← mul_sum]
    exact sum_C_dl a fun b => ∑ c, C (H b c) * X c
  have h2 : ∑ b, ∑ c, C (dl a c) * (C (H b c) * X b) = linP (H a) := by
    simp_rw [sum_C_dl a fun c => C (H _ c) * X _]
    exact sum_congr rfl fun b _ => by rw [hH]
  rw [quadP, map_ofNat C 2, two_mul]
  nth_rw 1 [← h1]
  rw [← h2, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [pderiv_C_mul, pderiv_X_mul, ← mul_one (X c), pderiv_X_mul, pderiv_one]
  ring

lemma pderiv_cubicP (a : ι) {T : ι → ι → ι → ℝ} (hT : Symm3 T) :
    pderiv a (cubicP T) = C 3 * quadP (T a) := by
  have h1 : ∑ d, ∑ b, ∑ c, C (dl a d) * (C (T d b c) * (X b * X c)) = quadP (T a) := by
    simp_rw [← mul_sum]
    exact sum_C_dl a fun d => ∑ b, ∑ c, C (T d b c) * (X b * X c)
  have h2 : ∑ d, ∑ b, ∑ c, C (dl a b) * (C (T d b c) * (X d * X c)) = quadP (T a) := by
    simp_rw [← mul_sum]
    simp_rw [sum_C_dl a fun b => ∑ c, C (T _ b c) * (X _ * X c)]
    exact sum_congr rfl fun d _ => sum_congr rfl fun c _ => by rw [hT.swap12]
  have h3 : ∑ d, ∑ b, ∑ c, C (dl a c) * (C (T d b c) * (X d * X b)) = quadP (T a) := by
    simp_rw [sum_C_dl a fun c => C (T _ _ c) * (X _ * X _)]
    exact sum_congr rfl fun d _ => sum_congr rfl fun b _ => by rw [hT.swap23, hT.swap12]
  rw [cubicP, show (C 3 : MvPolynomial ι ℝ) * quadP (T a) = quadP (T a) + quadP (T a) + quadP (T a) by
    rw [map_ofNat C 3]; ring]
  nth_rw 1 [← h1]
  nth_rw 1 [← h2]
  rw [← h3, map_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [map_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [map_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [pderiv_C_mul, pderiv_X_mul, pderiv_X_mul, ← mul_one (X c), pderiv_X_mul, pderiv_one]
  ring

lemma pderiv_three_hermP (a b c : ι) {T : ι → ι → ι → ℝ} (hT : Symm3 T) :
    pderiv c (pderiv b (pderiv a (hermP T))) = C (6 * T a b c) := by
  rw [hermP, map_sub, pderiv_linP, pderiv_cubicP a hT, map_sub, pderiv_C, sub_zero, pderiv_C_mul,
    pderiv_quadP b (hT.swap23 a), pderiv_C_mul, pderiv_C_mul, pderiv_linP, ← C_mul, ← C_mul]
  congr 1
  ring

/-- Second moment on the third chaos. -/
lemma Ex_hermP_sq {T : ι → ι → ι → ℝ} (hT : Symm3 T) :
    Ex (hermP T * hermP T) = 6 * ∑ a, ∑ b, ∑ c, T a b c ^ 2 := by
  rw [Ex_hermP_mul hT]
  simp_rw [pderiv_three_hermP _ _ _ hT, Ex_C, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

/-! ### The decomposition -/

/-- The cubic form of a tensor. -/
def cubic (F : ι → ι → ι → ℝ) (g : ι → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, F a b c * g a * g b * g c

/-- `t ↦ α t³ + β t`. -/
def phi (α β t : ℝ) : ℝ := α * t ^ 3 + β * t

/-- Cubic coefficient of the part that depends on `g a` only. -/
def al (F : ι → ι → ι → ℝ) (a : ι) : ℝ := F a a a

/-- Linear coefficient of the part that depends on `g a` only. -/
def be (F : ι → ι → ι → ℝ) (a : ι) : ℝ := 3 * ∑ b ∈ univ.erase a, F a b b

/-- What is left once the parts that depend on one variable are removed. -/
def rest (F : ι → ι → ι → ℝ) (g : ι → ℝ) : ℝ := cubic F g - ∑ a, phi (al F a) (be F a) (g a)

/-- The sum of the squares of the entries whose indices are not all equal. -/
def offSq (F : ι → ι → ι → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, if a = b ∧ b = c then 0 else F a b c ^ 2

/-- The tensor with the entries `F a a a` set to zero. -/
def off (F : ι → ι → ι → ℝ) (a b c : ι) : ℝ := if a = b ∧ b = c then 0 else F a b c

lemma off_symm {F : ι → ι → ι → ℝ} (hF : Symm3 F) : Symm3 (off F) := by
  constructor
  · intro a b c
    rw [off, off, hF.swap12]
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro a b c
    rw [off, off, hF.swap23]
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- `α X_a³ + β X_a`. -/
def phiP (α β : ℝ) (a : ι) : MvPolynomial ι ℝ := X a * (X a * (X a * C α)) + X a * C β

lemma eval_phiP (α β : ℝ) (a : ι) (g : ι → ℝ) : eval g (phiP α β a) = phi α β (g a) := by
  simp only [phiP, phi, map_add, map_mul, eval_X, eval_C]
  ring

lemma eval_hermP_off (F : ι → ι → ι → ℝ) (g : ι → ℝ) : eval g (hermP (off F)) = rest F g := by
  have h1 : cubic F g = eval g (cubicP (off F)) + ∑ a, al F a * g a ^ 3 := by
    have : ∀ a, al F a * g a ^ 3 = ∑ b, ∑ c, dl a b * (dl a c * (F a b c * g a * g b * g c)) := fun a => by
      simp_rw [← mul_sum, sum_dl, al]
      ring
    simp_rw [this, cubicP, cubic, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    simp only [map_mul, eval_X, eval_C, off, dl]
    by_cases h : a = b
    · subst h
      by_cases h' : a = c <;> simp [h']
      ring
    · simp [h]
      ring
  have h2 : eval g (linP fun c => 3 * ∑ b, off F c b b) = ∑ a, be F a * g a := by
    simp_rw [linP, map_sum, map_mul, eval_X, eval_C]
    refine sum_congr rfl fun a _ => ?_
    rw [be, ← add_sum_erase univ _ (mem_univ a)]
    congr 2
    rw [show off F a a a = 0 by simp [off], zero_add]
    exact sum_congr rfl fun b hb => by simp [off, Ne.symm (ne_of_mem_erase hb)]
  rw [hermP, map_sub, h2, rest, h1]
  simp_rw [phi, sum_add_distrib]
  ring

lemma sum_off_sq (F : ι → ι → ι → ℝ) : ∑ a, ∑ b, ∑ c, off F a b c ^ 2 = offSq F := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [off]
  split_ifs <;> simp

lemma pderiv_phiP_ne {a d : ι} (h : a ≠ d) (α β : ℝ) : pderiv a (phiP α β d) = 0 := by
  simp [phiP, pderiv_X_mul, pderiv_C, dl, h]

/-- The remainder is orthogonal to the functions `α g_d³ + β g_d`. -/
lemma Ex_hermP_off_phiP {F : ι → ι → ι → ℝ} (hF : Symm3 F) (α β : ℝ) (d : ι) :
    Ex (hermP (off F) * phiP α β d) = 0 := by
  rw [Ex_hermP_mul (off_symm hF)]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
  by_cases ha : a = d
  · by_cases hb : b = d
    · by_cases hc : c = d
      · subst ha hb hc
        simp [off]
      · subst ha hb
        simp [phiP, pderiv_X_mul, pderiv_C, dl, hc]
    · subst ha
      simp [phiP, pderiv_X_mul, pderiv_C, dl, hb]
  · rw [pderiv_phiP_ne ha]
    simp

lemma Ex_phiP_mul {a d : ι} (h : a ≠ d) (α β α' β' : ℝ) : Ex (phiP α β a * phiP α' β' d) = 0 := by
  have hz : ∀ γ : ℝ, Ex (X a * (C γ * phiP α' β' d)) = 0 := fun γ => by
    rw [stein, pderiv_C_mul, pderiv_phiP_ne h, mul_zero, map_zero]
  have e : phiP α β a * phiP α' β' d
      = X a * (X a * (X a * (C α * phiP α' β' d))) + X a * (C β * phiP α' β' d) := by
    rw [phiP]; ring
  rw [e, map_add, hz, stein, pderiv_X_mul, pderiv_X_mul, pderiv_C_mul, pderiv_phiP_ne h]
  have k : X a * (C (dl a a) * (C α * phiP α' β' d)) = X a * (C (dl a a * α) * phiP α' β' d) := by
    rw [C_mul]; ring
  simp only [mul_zero, add_zero, mul_add, map_add]
  rw [k, hz, Ex_C_mul, hz, mul_zero, add_zero]

/-! ### The three statements -/

lemma eval_cubicP (F : ι → ι → ι → ℝ) (g : ι → ℝ) : eval g (cubicP F) = cubic F g := by
  simp only [cubicP, cubic, map_sum, map_mul, eval_X, eval_C, mul_assoc]

lemma integrable_phi (α β : ℝ) (a : ι) : Integrable (fun g => phi α β (g a)) (std ι) := by
  simpa only [eval_phiP] using integrable_eval (phiP α β a)

lemma integrable_cubic (F : ι → ι → ι → ℝ) : Integrable (cubic F) (std ι) := by
  simpa only [eval_cubicP] using integrable_eval (cubicP F)

lemma integrable_cubic_sq (F : ι → ι → ι → ℝ) : Integrable (fun g => cubic F g ^ 2) (std ι) := by
  refine (integrable_eval (cubicP F * cubicP F)).congr (ae_of_all _ fun g => ?_)
  dsimp only
  rw [map_mul, eval_cubicP, pow_two]

lemma integrable_rest (F : ι → ι → ι → ℝ) : Integrable (rest F) (std ι) := by
  simpa only [eval_hermP_off] using integrable_eval (hermP (off F))

lemma integrable_rest_sq (F : ι → ι → ι → ℝ) : Integrable (fun g => rest F g ^ 2) (std ι) := by
  refine (integrable_eval (hermP (off F) * hermP (off F))).congr (ae_of_all _ fun g => ?_)
  dsimp only
  rw [map_mul, eval_hermP_off, pow_two]

lemma integral_coord (a : ι) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ g, f (g a) ∂std ι = ∫ x, f x ∂gaussianReal 0 1 :=
  integral_comp_eval (μ := fun _ => gaussianReal 0 1) (i := a) hf.aestronglyMeasurable

lemma integral_phi (α β : ℝ) : ∫ x, phi α β x ∂gaussianReal 0 1 = 0 :=
  integral_odd fun x => by simp only [phi]; ring

/-- The cubic form is centred. -/
theorem integral_cubic {F : ι → ι → ι → ℝ} (hF : Symm3 F) : ∫ g, cubic F g ∂std ι = 0 := by
  have h1 : ∫ g, rest F g ∂std ι = 0 := by
    have h := Ex_hermP_mul (off_symm hF) 1
    simp only [mul_one, pderiv_one, map_zero, mul_zero, sum_const_zero] at h
    simpa only [Ex_apply, eval_hermP_off] using h
  have h2 : ∫ g, ∑ a, phi (al F a) (be F a) (g a) ∂std ι = 0 := by
    rw [integral_finsetSum _ fun a _ => integrable_phi _ _ a]
    exact sum_eq_zero fun a _ => by
      rw [integral_coord a (phi _ _) (by unfold phi; fun_prop), integral_phi]
  have e : ∀ g, cubic F g = rest F g + ∑ a, phi (al F a) (be F a) (g a) := fun g => by rw [rest]; ring
  simp_rw [e]
  rw [integral_add (integrable_rest F) (integrable_finsetSum _ fun a _ => integrable_phi _ _ a), h1, h2, add_zero]

/-- **Second moment of the remainder.** -/
theorem integral_rest_sq {F : ι → ι → ι → ℝ} (hF : Symm3 F) :
    ∫ g, rest F g ^ 2 ∂std ι = 6 * offSq F := by
  have h := Ex_hermP_sq (off_symm hF)
  rw [sum_off_sq, Ex_apply] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [map_mul, eval_hermP_off, pow_two])

/-- **Orthogonality.** -/
theorem integral_cubic_sq {F : ι → ι → ι → ℝ} (hF : Symm3 F) :
    ∫ g, cubic F g ^ 2 ∂std ι
      = (∑ a, ∫ x, phi (al F a) (be F a) x ^ 2 ∂gaussianReal 0 1) + ∫ g, rest F g ^ 2 ∂std ι := by
  set P : MvPolynomial ι ℝ := ∑ a, phiP (al F a) (be F a) a
  set R := hermP (off F)
  have hP : ∀ g, eval g P = ∑ a, phi (al F a) (be F a) (g a) := fun g => by
    simp only [P, map_sum, eval_phiP]
  have e : ∀ g, cubic F g ^ 2 = eval g (P * P + C 2 * (R * P) + R * R) := fun g => by
    simp only [map_add, map_mul, eval_C, hP, R, eval_hermP_off, rest]
    ring
  have h1 : Ex (R * P) = 0 := by
    simp only [P, mul_sum, map_sum]
    exact sum_eq_zero fun d _ => Ex_hermP_off_phiP hF _ _ d
  have h2 : Ex (P * P) = ∑ a, ∫ x, phi (al F a) (be F a) x ^ 2 ∂gaussianReal 0 1 := by
    simp only [P, sum_mul, mul_sum, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a (fun b _ hb => Ex_phiP_mul hb _ _ _ _) (fun h => absurd (mem_univ a) h), Ex_apply,
      ← integral_coord a (fun x => phi _ _ x ^ 2) (by unfold phi; fun_prop)]
    simp only [map_mul, eval_phiP, pow_two]
  have h3 : Ex (R * R) = ∫ g, rest F g ^ 2 ∂std ι := by
    simp only [Ex_apply, map_mul, R, eval_hermP_off, pow_two]
  simp_rw [e]
  rw [← Ex_apply, map_add, map_add, Ex_C_mul, h1, h2, h3, mul_zero, add_zero]

/-- The second moment is the variance. -/
theorem variance_cubic {F : ι → ι → ι → ℝ} (hF : Symm3 F) :
    Var[cubic F; std ι] = ∫ g, cubic F g ^ 2 ∂std ι :=
  variance_of_integral_eq_zero (integrable_cubic F).aemeasurable (integral_cubic hF)

lemma integral_phi_sq (α β : ℝ) :
    ∫ x, phi α β x ^ 2 ∂gaussianReal 0 1 = 15 * α ^ 2 + 6 * α * β + β ^ 2 := by
  have m2 := Constants.moment_one 1
  have m4 := Constants.moment_one 2
  have m6 := Constants.moment_one 3
  norm_num [Nat.doubleFactorial] at m2 m4 m6
  have e : ∀ x : ℝ, phi α β x ^ 2 = α ^ 2 * x ^ 6 + 2 * α * β * x ^ 4 + β ^ 2 * x ^ 2 := fun x => by
    rw [phi]; ring
  have i1 : Integrable (fun x : ℝ => α ^ 2 * x ^ 6 + 2 * α * β * x ^ 4) (gaussianReal 0 1) :=
    ((integrable_pow_gauss 6).const_mul _).add ((integrable_pow_gauss 4).const_mul _)
  simp_rw [e]
  rw [integral_add i1 ((integrable_pow_gauss 2).const_mul _),
    integral_add ((integrable_pow_gauss 6).const_mul _) ((integrable_pow_gauss 4).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, m2, m4, m6]
  ring

end

end LargeDegrees.Generic
