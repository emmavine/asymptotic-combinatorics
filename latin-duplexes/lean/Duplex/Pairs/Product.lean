module

public import Duplex.Pairs.Resummation

@[expose] public section

/-!
# Products of series in separate variables

Polynomials are compared up to terms of degree larger than `N`. The Gaussian factor and the exponential of a linear form
are products of series in one variable. A linear form in the kernel of the matrix can be added in the exponent.
-/

namespace Duplex.Pairs
open Finset
open scoped BigOperators Classical

noncomputable section
variable {σ A : Type} [Fintype σ] [CommRing A] [Algebra ℚ A] {N : ℕ}

/-- No term of degree at most `N`. -/
def High (N : ℕ) (f : MvPolynomial σ A) : Prop := ∀ s : σ →₀ ℕ, s.degree ≤ N → f.coeff s = 0

lemma High.add {f g : MvPolynomial σ A} (hf : High N f) (hg : High N g) : High N (f + g) := fun s h => by
  rw [MvPolynomial.coeff_add, hf s h, hg s h, add_zero]

lemma High.neg {f : MvPolynomial σ A} (hf : High N f) : High N (-f) := fun s h => by
  rw [MvPolynomial.coeff_neg, hf s h, neg_zero]

lemma High.mul (g : MvPolynomial σ A) {f : MvPolynomial σ A} (hf : High N f) : High N (g * f) := fun s h => by
  rw [MvPolynomial.coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  have := congrArg Finsupp.degree (mem_antidiagonal.1 hx)
  rw [map_add] at this
  rw [hf _ (by omega), mul_zero]

lemma High.mono {M : ℕ} (h : M ≤ N) {f : MvPolynomial σ A} (hf : High N f) : High M f := fun s hs => hf s (hs.trans h)

lemma high_homogeneous {d : ℕ} {f : MvPolynomial σ A} (h : f.IsHomogeneous d) (hd : N < d) : High N f := fun s hs =>
  h.coeff_eq_zero (by omega)

/-- Equality up to terms of degree larger than `N`. -/
def Agree (N : ℕ) (f g : MvPolynomial σ A) : Prop := ∀ s : σ →₀ ℕ, s.degree ≤ N → f.coeff s = g.coeff s

lemma agree_iff {f g : MvPolynomial σ A} : Agree N f g ↔ High N (f - g) :=
  forall₂_congr fun s _ => by rw [MvPolynomial.coeff_sub, sub_eq_zero]

lemma Agree.trans {f g k : MvPolynomial σ A} (h : Agree N f g) (h' : Agree N g k) : Agree N f k := fun s hs =>
  (h s hs).trans (h' s hs)

lemma Agree.mul {f g f' g' : MvPolynomial σ A} (h : Agree N f g) (h' : Agree N f' g') : Agree N (f * f') (g * g') := by
  rw [agree_iff] at *
  rw [show f * f' - g * g' = f * (f' - g') + g' * (f - g) by ring]
  exact (h'.mul f).add (h.mul g')

lemma Agree.prod {ι : Type} (s : Finset ι) {f g : ι → MvPolynomial σ A} (h : ∀ i ∈ s, Agree N (f i) (g i)) :
    Agree N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => intro _ _; rfl
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Agree.level {f g : MvPolynomial σ A} (h : Agree N f g) (M : Matrix σ σ A) (hM : M.IsSymm) {q : ℕ} (hq : 2 * q ≤ N) :
    level M q f = level M q g :=
  level_congr M hM q f g fun s hs => h s (by omega)

/-! ### One factor for each variable -/

/-- The truncated series `c` in the variable `v`. -/
def single (N : ℕ) (v : σ) (c : PowerSeries A) : MvPolynomial σ A :=
  ∑ l ∈ range (N + 1), MvPolynomial.C (PowerSeries.coeff l c) * MvPolynomial.X v ^ l

def prodPoly (N : ℕ) (c : σ → PowerSeries A) : MvPolynomial σ A := ∏ v, single N v (c v)

lemma prodPoly_eq (c : σ → PowerSeries A) : prodPoly N c =
    ∑ p ∈ Fintype.piFinset fun _ : σ => range (N + 1),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p) (∏ v, PowerSeries.coeff (p v) (c v)) := by
  rw [prodPoly]
  simp only [single]
  rw [prod_univ_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

/-- The coefficients of a product. -/
theorem coeff_prodPoly (c : σ → PowerSeries A) (s : σ →₀ ℕ) (h : s.degree ≤ N) :
    (prodPoly N c).coeff s = ∏ v, PowerSeries.coeff (s v) (c v) := by
  rw [prodPoly_eq, MvPolynomial.coeff_sum, sum_eq_single (s : σ → ℕ)]
  · rw [MvPolynomial.coeff_monomial, if_pos (by ext; rfl)]
  · intro p _ hp
    rw [MvPolynomial.coeff_monomial, if_neg]
    rintro rfl
    exact hp rfl
  · intro k
    refine absurd (Fintype.mem_piFinset.2 fun v => mem_range.2 ?_) k
    have := Finsupp.le_degree v s
    omega

lemma single_mul (v : σ) (c d : PowerSeries A) : Agree N (single N v c * single N v d) (single N v (c * d)) := by
  have e (c : PowerSeries A) : single N v c = Polynomial.aeval (MvPolynomial.X v) (PowerSeries.trunc (N + 1) c) := by
    rw [Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt c N), single]
    refine sum_congr rfl fun l hl => ?_
    rw [PowerSeries.coeff_trunc, if_pos (mem_range.1 hl), MvPolynomial.smul_eq_C_mul]
  obtain ⟨w, hw⟩ : (Polynomial.X : Polynomial A) ^ (N + 1) ∣
      PowerSeries.trunc (N + 1) c * PowerSeries.trunc (N + 1) d - PowerSeries.trunc (N + 1) (c * d) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro l hl
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, PowerSeries.coeff_trunc, if_pos hl, PowerSeries.coeff_mul, sub_eq_zero]
    refine sum_congr rfl fun x hx => ?_
    have := mem_antidiagonal.1 hx
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos (by omega), if_pos (by omega)]
  rw [agree_iff, e, e, e, ← map_mul, ← map_sub, hw, map_mul, map_pow, Polynomial.aeval_X, mul_comm]
  exact (high_homogeneous ((MvPolynomial.isHomogeneous_X A v).pow (N + 1)) (by omega)).mul _

theorem prodPoly_mul (c d : σ → PowerSeries A) :
    Agree N (prodPoly N c * prodPoly N d) (prodPoly N fun v => c v * d v) := by
  rw [prodPoly, prodPoly, ← prod_mul_distrib]
  exact Agree.prod _ fun v _ => single_mul v _ _

/-! ### Uniqueness for a system of linear equations -/

lemma high_succ {f : MvPolynomial σ A} (h0 : f.coeff 0 = 0) (h : ∀ j, High N (MvPolynomial.pderiv j f)) : High (N + 1) f := by
  intro s hs
  by_cases z : ∃ j, s j ≠ 0
  · obtain ⟨j, hj⟩ := z
    have e := h j (s - Finsupp.single j 1) (by have := degree_sub hj; omega)
    rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))] at e
    have u : IsUnit (((s - Finsupp.single j 1 : σ →₀ ℕ) j + 1 : ℕ) : A) := by
      have := (isUnit_iff_ne_zero.2 (show (((s - Finsupp.single j 1 : σ →₀ ℕ) j + 1 : ℕ) : ℚ) ≠ 0 by positivity)).map
        (algebraMap ℚ A)
      rwa [map_natCast] at this
    push_cast at u
    exact (u.mul_left_eq_zero).1 e
  · push Not at z
    rw [show s = 0 from Finsupp.ext z, h0]

/-- Two solutions of `∂ f / ∂ x_j = q_j f` with the same constant term agree. -/
theorem unique {f g : MvPolynomial σ A} (q : σ → MvPolynomial σ A) (h0 : f.coeff 0 = g.coeff 0)
    (hf : ∀ j, Agree N (MvPolynomial.pderiv j f) (q j * f)) (hg : ∀ j, Agree N (MvPolynomial.pderiv j g) (q j * g)) :
    Agree (N + 1) f g := by
  have z : (f - g).coeff 0 = 0 := by rw [MvPolynomial.coeff_sub, h0, sub_self]
  have d (j) : High N (MvPolynomial.pderiv j (f - g) - q j * (f - g)) := by
    have := ((agree_iff.1 (hf j)).add (agree_iff.1 (hg j)).neg)
    rwa [show MvPolynomial.pderiv j f - q j * f + -(MvPolynomial.pderiv j g - q j * g) =
      MvPolynomial.pderiv j (f - g) - q j * (f - g) by rw [map_sub]; ring] at this
  rw [agree_iff]
  have k (M : ℕ) (hM : M ≤ N + 1) : High M (f - g) := by
    induction M with
    | zero => intro s hs; rw [(Finsupp.degree_eq_zero_iff s).1 (by omega), z]
    | succ M ih =>
      refine high_succ z fun j => ?_
      have := ((d j).mono (show M ≤ N by omega)).add ((ih (by omega)).mul (q j))
      rwa [sub_add_cancel] at this
  exact k _ le_rfl

/-! ### The Gaussian factor and the exponential of a linear form -/

lemma coeff_X_mul' (j : σ) (s : σ →₀ ℕ) (f : MvPolynomial σ A) :
    (MvPolynomial.X j * f).coeff s = if s j = 0 then 0 else f.coeff (s - Finsupp.single j 1) := by
  rw [MvPolynomial.coeff_X_mul']
  by_cases h : s j = 0 <;> simp [h]

/-- The derivative of a product is read on one factor. -/
lemma coeff_pderiv_prod (c : σ → PowerSeries A) (j : σ) (s : σ →₀ ℕ) (h : s.degree + 1 ≤ N) :
    (MvPolynomial.pderiv j (prodPoly N c)).coeff s =
      (PowerSeries.coeff (s j + 1) (c j) * (s j + 1)) * ∏ v ∈ univ.erase j, PowerSeries.coeff (s v) (c v) := by
  rw [MvPolynomial.coeff_pderiv, coeff_prodPoly _ _ (by rw [map_add, Finsupp.degree_single]; exact h),
    ← mul_prod_erase _ _ (mem_univ j)]
  have e : ∏ v ∈ univ.erase j, PowerSeries.coeff ((s + Finsupp.single j 1 : σ →₀ ℕ) v) (c v) =
      ∏ v ∈ univ.erase j, PowerSeries.coeff (s v) (c v) := prod_congr rfl fun v hv => by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hv), add_zero]
  rw [e, Finsupp.add_apply, Finsupp.single_eq_same]
  ring

/-- The inverse factorials. -/
def invFac (A : Type) [CommRing A] [Algebra ℚ A] (k : ℕ) : A := algebraMap ℚ A (1 / (k.factorial : ℕ))

lemma invFac_zero : invFac A 0 = 1 := by simp [invFac]

lemma invFac_succ (k : ℕ) : invFac A (k + 1) * ((k : A) + 1) = invFac A k := by
  have e : (1 / ((k + 1).factorial : ℕ) : ℚ) * (k + 1) = 1 / (k.factorial : ℕ) := by
    rw [Nat.factorial_succ]; have := k.factorial_pos; push_cast; field_simp
  rw [invFac, invFac, ← e]; simp only [map_mul, map_add, map_natCast, map_one]

/-- The series of `exp (u x)`. -/
def expo (u : A) : PowerSeries A := PowerSeries.mk fun k => invFac A k * u ^ k

/-- The series of `exp (-x² / 2)`. -/
def gauss (A : Type) [CommRing A] [Algebra ℚ A] : PowerSeries A :=
  PowerSeries.mk fun k => if Even k then halves A (k / 2) * (-1) ^ (k / 2) else 0

lemma coeff_expo_zero (u : A) : PowerSeries.coeff 0 (expo u) = 1 := by simp [expo, invFac_zero]
lemma coeff_gauss_zero : PowerSeries.coeff 0 (gauss A) = 1 := by simp [gauss, halves_zero]

lemma coeff_expo_succ (u : A) (k : ℕ) :
    PowerSeries.coeff (k + 1) (expo u) * ((k : A) + 1) = u * PowerSeries.coeff k (expo u) := by
  simp only [expo, PowerSeries.coeff_mk, ← invFac_succ k]; ring

lemma coeff_gauss_one : PowerSeries.coeff 1 (gauss A) = 0 := by simp [gauss]

lemma coeff_gauss_succ (k : ℕ) :
    PowerSeries.coeff (k + 2) (gauss A) * ((k : A) + 2) = -PowerSeries.coeff k (gauss A) := by
  simp only [gauss, PowerSeries.coeff_mk, Nat.even_add, even_two, iff_true]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := h
    rw [show (i + i + 2) / 2 = i + 1 by omega, show (i + i) / 2 = i by omega, ← half_succ i]
    push_cast; ring
  · simp

lemma prodPoly_zero (c : σ → PowerSeries A) (h : ∀ v, PowerSeries.coeff 0 (c v) = 1) : (prodPoly N c).coeff 0 = 1 := by
  rw [coeff_prodPoly _ _ (by simp)]
  exact prod_eq_one fun v _ => h v

/-- The truncated Gaussian is the product of its factors. -/
theorem damp_agree (N : ℕ) : Agree (2 * N + 1) (damp N) (prodPoly (2 * N + 1) fun _ : σ => gauss A) := by
  rcases N with _ | N
  · intro s hs
    rw [damp_zero]
    by_cases z : ∃ j, s j ≠ 0
    · obtain ⟨j, hj⟩ := z
      have n : s ≠ 0 := by rintro rfl; exact hj rfl
      have l := Finsupp.le_degree j s
      rw [coeff_prodPoly _ _ hs, prod_eq_zero (mem_univ j), MvPolynomial.coeff_one, if_neg (Ne.symm n)]
      rw [show s j = 1 by omega, coeff_gauss_one]
    · push Not at z
      rw [show s = 0 from Finsupp.ext z, prodPoly_zero _ fun _ => coeff_gauss_zero]; simp
  have hd : High (2 * N + 1) ((damp (N + 1) : MvPolynomial σ A) - damp N) := by
    rw [damp_succ, add_sub_cancel_left]
    exact (high_homogeneous (squares_homogeneous.neg.pow (N + 1)) (by omega)).mul _
  refine unique (N := 2 * (N + 1)) (fun j => -MvPolynomial.X j) ?_ (fun j => ?_) fun j => ?_
  · rw [prodPoly_zero _ fun _ => coeff_gauss_zero]
    have a := agree_iff.2 hd
    clear hd
    have b (M : ℕ) : (damp M : MvPolynomial σ A).coeff 0 = 1 := by
      induction M with
      | zero => simp [damp_zero]
      | succ M ih =>
        rw [damp_succ, MvPolynomial.coeff_add, ih, (high_homogeneous (N := 0)
          (squares_homogeneous.neg.pow (M + 1)) (by omega)).mul _ 0 (by simp), add_zero]
    exact b _
  · rw [pderiv_damp, ← neg_mul, agree_iff, ← mul_sub]
    intro s hs
    rw [neg_mul, MvPolynomial.coeff_neg, coeff_X_mul']
    split_ifs with h
    · simp
    · rw [← neg_sub, MvPolynomial.coeff_neg, hd _ (by have := degree_sub h; omega)]; simp
  · intro s hs
    rw [coeff_pderiv_prod _ _ _ (by omega), neg_mul, MvPolynomial.coeff_neg, coeff_X_mul']
    split_ifs with h
    · rw [h, coeff_gauss_one]; simp
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [coeff_prodPoly _ _ (by have := degree_sub h; omega), ← mul_prod_erase _ _ (mem_univ j)]
      have e : ∏ v ∈ univ.erase j, PowerSeries.coeff ((s - Finsupp.single j 1 : σ →₀ ℕ) v) (gauss A) =
          ∏ v ∈ univ.erase j, PowerSeries.coeff (s v) (gauss A) := prod_congr rfl fun v hv => by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hv), tsub_zero]
      rw [e, Finsupp.tsub_apply, Finsupp.single_eq_same, hk, Nat.succ_sub_one, ← neg_mul]
      congr 1
      have := coeff_gauss_succ (A := A) k
      rw [← this]; push_cast; ring

/-- The truncated exponential of a linear form. -/
def linearExp (N : ℕ) (u : σ → A) : MvPolynomial σ A :=
  ∑ k ∈ range (N + 1), MvPolynomial.C (invFac A k) * (∑ v, MvPolynomial.C (u v) * MvPolynomial.X v) ^ k

theorem linearExp_agree (N : ℕ) (u : σ → A) : Agree N (linearExp N u) (prodPoly N fun v => expo (u v)) := by
  rcases N with _ | N
  · intro s hs
    rw [(Finsupp.degree_eq_zero_iff s).1 (by omega), prodPoly_zero _ fun _ => coeff_expo_zero _]
    simp [linearExp, invFac_zero]
  set S : MvPolynomial σ A := ∑ v, MvPolynomial.C (u v) * MvPolynomial.X v with hS
  have hom : S.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ => by
    simpa using (MvPolynomial.isHomogeneous_C σ (u v)).mul (MvPolynomial.isHomogeneous_X A v)
  have dS (j : σ) : MvPolynomial.pderiv j S = MvPolynomial.C (u j) := by
    simp only [hS, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    simp
  refine unique (fun j => MvPolynomial.C (u j)) ?_ (fun j => ?_) fun j => ?_
  · rw [prodPoly_zero _ fun _ => coeff_expo_zero _, linearExp, sum_range_succ', MvPolynomial.coeff_add,
      MvPolynomial.coeff_sum, sum_eq_zero, invFac_zero]
    · simp
    · intro k _
      exact (high_homogeneous (N := 0) (hom.pow (k + 1)) (by omega)).mul _ 0 (by simp)
  · have e : MvPolynomial.pderiv j (linearExp (N + 1) u) = MvPolynomial.C (u j) * linearExp N u := by
      rw [linearExp, sum_range_succ', map_add, map_sum, linearExp, mul_sum]
      have z : MvPolynomial.pderiv j (MvPolynomial.C (invFac A 0) * S ^ 0) = 0 := by rw [pow_zero, mul_one, MvPolynomial.pderiv_C]
      rw [z, add_zero]
      refine sum_congr rfl fun k _ => ?_
      rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, dS, ← invFac_succ k, Nat.add_sub_cancel]
      simp only [map_mul, map_add, map_natCast, map_one]
      push_cast; ring
    rw [e, agree_iff, ← mul_sub]
    refine High.mul _ ?_
    rw [linearExp, linearExp, sum_range_succ _ (N + 1), sub_add_cancel_left]
    exact ((high_homogeneous (hom.pow (N + 1)) (by omega)).mul _).neg
  · intro s hs
    rw [coeff_pderiv_prod _ _ _ (by omega), coeff_expo_succ, MvPolynomial.coeff_C_mul, coeff_prodPoly _ _ (by omega),
      ← mul_prod_erase _ _ (mem_univ j), mul_assoc]

end

end Duplex.Pairs
