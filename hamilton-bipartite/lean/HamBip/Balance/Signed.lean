module

public import HamBip.Steps
public import LatinSeq.Gauss.Representation
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The signed sum of the weights

`0 ≤ ∑ w sg ≤ (k (k+1) ⋯ (k+n-1)) ^ k`. For real `x ≥ 0` the signed polynomial `∑ sg x^(m + m')`, over the pairs with the same sizes, is
the mean of `|det (x_ij ω^(a_ij))|^(2n)` over the `(n+1)`-th roots of unity; Hadamard's inequality bounds it by `∏_i (∑_j x_ij²)^n`; then
integrate the radial parts (`LatinSeq.Gauss.posM`).
-/

@[expose] public section

namespace HamBip.Balance

open Finset Equiv MeasureTheory
open LatinSeq (cell gaussW)
open LatinSeq.Gauss (cc Same mono posM rad gaussW_eq gaussW_zero integral_rad_mono integrable_rad_mono radial_one integrable_radial_one)
open OneFactorizations.GaussEstimate (Mat)
open scoped Classical InnerProductSpace

noncomputable section

variable {n k : ℕ}

/-! ## Hadamard's inequality -/

theorem hadamard (M : Matrix (Fin k) (Fin k) ℂ) : ‖M.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖M j i‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin k) ℂ
  let v : Fin k → EuclideanSpace ℂ (Fin k) := fun i => WithLp.toLp 2 fun j => M j i
  have hf : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) = Fintype.card (Fin k) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hf v
  have h1 : e.toBasis.det v = M.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have h2 : e.toBasis.det v = e.toBasis.det b * b.toBasis.det v := by
    have := congrArg (fun f => f v) (AlternatingMap.eq_smul_basis_det b.toBasis e.toBasis.det)
    simpa using this
  have h3 : ‖e.toBasis.det b‖ = 1 := e.det_to_matrix_orthonormalBasis b
  have h4 : ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
    rw [InnerProductSpace.gramSchmidtOrthonormalBasis_det hf v, norm_prod]
    gcongr with i _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(InnerProductSpace.gramSchmidtOrthonormalBasis hf v).orthonormal.1 i, one_mul]
  rw [← h1, h2, norm_mul, h3, one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (le_of_eq ?_)
  rw [← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

/-! ## The mean over the roots of unity -/

/-- The sign of a family. -/
def sfn (π : Fin n → Perm (Fin k)) : ℤ := ∏ v, (Perm.sign (π v) : ℤ)

theorem sfn_abs (π : Fin n → Perm (Fin k)) : |sfn π| = 1 := by
  unfold sfn
  rw [abs_prod]
  refine prod_eq_one fun v _ => ?_
  rcases Int.units_eq_one_or (Perm.sign (π v)) with h | h <;> rw [h] <;> simp

theorem prod_cells {R : Type*} [CommMonoid R] (z : Fin k × Fin k → R) (π : Fin n → Perm (Fin k)) :
    ∏ v, ∏ i, z (i, π v i) = ∏ p, z p ^ cc π p := by
  rw [prod_comm, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_fiberwise univ (fun v => π v i)]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], prod_const]
  rfl

/-- The powers of a determinant. -/
theorem det_pow (z : Fin k × Fin k → ℂ) (n : ℕ) :
    (Matrix.of fun j i : Fin k => z (i, j)).det ^ n = ∑ π : Fin n → Perm (Fin k), (sfn π : ℂ) * ∏ p, z p ^ cc π p := by
  rw [Matrix.det_apply', Fintype.sum_pow]
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib, ← prod_cells]
  unfold sfn
  push_cast
  rfl

/-- The points: `x_p` times a root of unity. -/
def pt (x : Mat k) (a : Fin k × Fin k → ZMod (n + 1)) (p : Fin k × Fin k) : ℂ := (x p : ℂ) * ZMod.stdAddChar (a p)

theorem cc_le (π : Fin n → Perm (Fin k)) (p : Fin k × Fin k) : cc π p ≤ n := by
  have := card_le_univ (cell π p.1 p.2)
  rwa [Fintype.card_fin] at this

theorem conj_char (c : ZMod (n + 1)) : (starRingEnd ℂ) (ZMod.stdAddChar c) = ZMod.stdAddChar (-c) := by
  rw [AddChar.map_neg_eq_conj]

/-- Orthogonality. -/
theorem ortho (c d : ℕ) (hc : c ≤ n) (hd : d ≤ n) :
    ∑ a : ZMod (n + 1), (ZMod.stdAddChar a : ℂ) ^ c * (starRingEnd ℂ) ((ZMod.stdAddChar a : ℂ) ^ d) = if c = d then ((n + 1 : ℕ) : ℂ) else 0 := by
  have e : ∀ a : ZMod (n + 1), (ZMod.stdAddChar a : ℂ) ^ c * (starRingEnd ℂ) ((ZMod.stdAddChar a : ℂ) ^ d) =
      ZMod.stdAddChar (a * ((c : ZMod (n + 1)) - (d : ZMod (n + 1)))) := by
    intro a
    rw [map_pow, conj_char, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [nsmul_eq_mul]; ring
  rw [sum_congr rfl fun a _ => e a, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (n + 1)), ZMod.card]
  have q : ((c : ZMod (n + 1)) - (d : ZMod (n + 1)) = 0) ↔ c = d := by
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [q, Nat.cast_ite, Nat.cast_zero]

/-- **The signed polynomial** as a mean. -/
theorem mean_det (x : Mat k) : ((∑ a : Fin k × Fin k → ZMod (n + 1), ‖(Matrix.of fun j i : Fin k => pt x a (i, j)).det‖ ^ (2 * n) : ℝ)) =
    ((n + 1 : ℕ) : ℝ) ^ Fintype.card (Fin k × Fin k) *
      ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), if Same π ρ then (sfn π * sfn ρ : ℤ) * mono x π ρ else 0 := by
  have key : ((∑ a : Fin k × Fin k → ZMod (n + 1), ‖(Matrix.of fun j i : Fin k => pt x a (i, j)).det‖ ^ (2 * n) : ℝ) : ℂ) =
      ((((n + 1 : ℕ) : ℝ) ^ Fintype.card (Fin k × Fin k) *
      ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), if Same π ρ then (sfn π * sfn ρ : ℤ) * mono x π ρ else 0 : ℝ) : ℂ) := by
    have one : ∀ a : Fin k × Fin k → ZMod (n + 1), ((‖(Matrix.of fun j i : Fin k => pt x a (i, j)).det‖ ^ (2 * n) : ℝ) : ℂ) =
        ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), ((sfn π * sfn ρ : ℤ) : ℂ) *
          ∏ p, ((x p : ℂ) ^ (cc π p + cc ρ p) * ((ZMod.stdAddChar (a p) : ℂ) ^ cc π p * (starRingEnd ℂ) ((ZMod.stdAddChar (a p) : ℂ) ^ cc ρ p))) := by
      intro a
      have h1 : ((‖(Matrix.of fun j i : Fin k => pt x a (i, j)).det‖ ^ (2 * n) : ℝ) : ℂ) =
          (Matrix.of fun j i : Fin k => pt x a (i, j)).det ^ n * (starRingEnd ℂ) ((Matrix.of fun j i : Fin k => pt x a (i, j)).det ^ n) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm n 2]
      rw [h1, det_pow, map_sum, sum_mul_sum]
      refine sum_congr rfl fun π _ => sum_congr rfl fun ρ _ => ?_
      rw [map_mul, map_prod, mul_mul_mul_comm, ← prod_mul_distrib, map_intCast]
      push_cast
      congr 1
      refine prod_congr rfl fun p _ => ?_
      unfold pt
      rw [mul_pow, mul_pow, map_mul, map_pow (starRingEnd ℂ) (x p : ℂ), Complex.conj_ofReal, pow_add]
      ring
    push_cast at one ⊢
    rw [sum_congr rfl fun a _ => one a, sum_comm, mul_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun ρ _ => ?_
    let Φ : Fin k × Fin k → ZMod (n + 1) → ℂ := fun p c => (x p : ℂ) ^ (cc π p + cc ρ p) * ((ZMod.stdAddChar c : ℂ) ^ cc π p *
      (starRingEnd ℂ) ((ZMod.stdAddChar c : ℂ) ^ cc ρ p))
    have swap : ∑ a : Fin k × Fin k → ZMod (n + 1), ∏ p, Φ p (a p) = ∏ p, ∑ c, Φ p c := (Fintype.prod_sum Φ).symm
    have each : ∀ p : Fin k × Fin k, ∑ c, Φ p c = (x p : ℂ) ^ (cc π p + cc ρ p) * if cc π p = cc ρ p then ((n + 1 : ℕ) : ℂ) else 0 := by
      intro p
      rw [← ortho (n := n) _ _ (cc_le π p) (cc_le ρ p), mul_sum]
    rw [← mul_sum]
    refine (congrArg _ (swap.trans (prod_congr rfl fun p _ => each p))).trans ?_
    by_cases s : Same π ρ
    · rw [if_pos s, prod_congr rfl fun p _ => by rw [if_pos (s p)], prod_mul_distrib, prod_const, card_univ]
      unfold mono
      push_cast; ring
    · obtain ⟨p, hp⟩ := not_forall.1 s
      rw [if_neg s, prod_eq_zero (mem_univ p) (by rw [if_neg hp, mul_zero])]; simp
  exact_mod_cast key

/-- **Bounds of the signed polynomial.** -/
theorem signed_poly (x : Mat k) :
    0 ≤ (∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), if Same π ρ then (sfn π * sfn ρ : ℤ) * mono x π ρ else (0 : ℝ)) ∧
    (∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), if Same π ρ then (sfn π * sfn ρ : ℤ) * mono x π ρ else (0 : ℝ)) ≤
      ∏ i, (∑ j, x (i, j) ^ 2) ^ n := by
  have h := mean_det (n := n) x
  have N0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ Fintype.card (Fin k × Fin k) := by positivity
  constructor
  · have : 0 ≤ ∑ a : Fin k × Fin k → ZMod (n + 1), ‖(Matrix.of fun j i : Fin k => pt x a (i, j)).det‖ ^ (2 * n) := sum_nonneg fun _ _ => by positivity
    rw [h] at this
    exact nonneg_of_mul_nonneg_right this N0
  · refine le_of_mul_le_mul_left ?_ N0
    rw [← h]
    have each : ∀ a : Fin k × Fin k → ZMod (n + 1), ‖(Matrix.of fun j i : Fin k => pt x a (i, j)).det‖ ^ (2 * n) ≤ ∏ i, (∑ j, x (i, j) ^ 2) ^ n := by
      intro a
      rw [pow_mul, prod_pow]
      refine pow_le_pow_left₀ (sq_nonneg _) ((hadamard _).trans (le_of_eq ?_)) n
      refine prod_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [Matrix.of_apply, pt, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine (sum_le_sum fun a _ => each a).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    push_cast; rfl

/-! ## The integrals -/

/-- The number of `v` with `f v = j`. -/
def ct (f : Fin n → Fin k) (j : Fin k) : ℕ := (univ.filter fun v => f v = j).card

/-- `∑_f ∏_j #f⁻¹(j)! = k (k+1) ⋯ (k+n-1)`. -/
theorem sum_ct : ∀ n : ℕ, ∑ f : Fin n → Fin k, ∏ j, (ct f j).factorial = k.ascFactorial n := by
  intro n
  induction n with
  | zero => simp [ct]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => Fin k).sum_comp, Fintype.sum_prod_type, sum_comm, Nat.ascFactorial_succ, ← ih, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    have c : ∀ (a j : Fin k), ct (Fin.cons a f : Fin (n + 1) → Fin k) j = ct f j + if j = a then 1 else 0 := by
      intro a j
      unfold ct
      rw [Fin.card_filter_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_def, eq_comm (a := a)]
      split_ifs <;> rfl
    have e : ∀ a : Fin k, ∏ j, (ct (Fin.cons a f : Fin (n + 1) → Fin k) j).factorial = (∏ j, (ct f j).factorial) * (ct f a + 1) := by
      intro a
      have : ∀ j, (ct (Fin.cons a f : Fin (n + 1) → Fin k) j).factorial = (ct f j).factorial * if j = a then ct f j + 1 else 1 := by
        intro j
        rw [c]
        split_ifs
        · rw [Nat.factorial_succ, mul_comm]
        · rw [add_zero, mul_one]
      rw [prod_congr rfl fun j _ => this j, prod_mul_distrib, prod_ite_eq', if_pos (mem_univ _)]
    have total : ∑ a, ct f a = n := by
      have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin k))) (f := f) (fun _ _ => mem_univ _)
      rw [card_univ, Fintype.card_fin] at h
      exact h.symm
    have : ∀ a : Fin k, ∏ j, (ct ((Fin.consEquiv fun _ => Fin k) (a, f)) j).factorial = (∏ j, (ct f j).factorial) * (ct f a + 1) := fun a => e a
    rw [sum_congr rfl fun a _ => this a, ← mul_sum, sum_add_distrib, total, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    ring

/-- **The signed sum of the weights.** -/
theorem signed_sum (n k : ℕ) : |∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), (sg π ρ : ℝ) * gaussW π ρ| ≤
    ((k.ascFactorial n : ℕ) : ℝ) ^ k := by
  -- the left side as an integral
  let W : Mat k → ℝ := fun x => ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), if Same π ρ then (sfn π * sfn ρ : ℤ) * mono x π ρ else (0 : ℝ)
  have term : ∀ π ρ : Fin n → Perm (Fin k), Integrable (fun x : Mat k => rad x * if Same π ρ then (sfn π * sfn ρ : ℤ) * mono x π ρ else (0 : ℝ)) (posM k) := by
    intro π ρ
    split_ifs
    · refine ((integrable_rad_mono π ρ).const_mul ((sfn π * sfn ρ : ℤ) : ℝ)).congr (.of_forall fun x => ?_)
      simp only; ring
    · simp
  have left : ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), (sg π ρ : ℝ) * gaussW π ρ = ∫ x, rad x * W x ∂posM k := by
    simp only [W, mul_sum]
    rw [integral_finsetSum _ fun π _ => integrable_finsetSum _ fun ρ _ => term π ρ]
    refine sum_congr rfl fun π _ => ?_
    rw [integral_finsetSum _ fun ρ _ => term π ρ]
    refine sum_congr rfl fun ρ _ => ?_
    have s : sg π ρ = sfn π * sfn ρ := rfl
    by_cases h : Same π ρ
    · simp only [if_pos h]
      rw [s, ← integral_rad_mono π ρ h, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by simp only; ring)
    · simp [h, gaussW_zero π ρ h]
  have iW : Integrable (fun x => rad x * W x) (posM k) := by
    simp only [W, mul_sum]
    exact integrable_finsetSum _ fun π _ => integrable_finsetSum _ fun ρ _ => term π ρ
  -- the right side
  let R : (Fin k → Fin n → Fin k) → Mat k → ℝ := fun f x => ∏ p : Fin k × Fin k, (2 * x p * Real.exp (-x p ^ 2) * x p ^ (ct (f p.1) p.2 + ct (f p.1) p.2))
  have iR : ∀ f, Integrable (R f) (posM k) := fun f =>
    Integrable.fintype_prod (ι := Fin k × Fin k) (f := fun p x => 2 * x * Real.exp (-x ^ 2) * x ^ (ct (f p.1) p.2 + ct (f p.1) p.2))
      (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioi 0)) fun p => integrable_radial_one _
  have vR : ∀ f, ∫ x, R f x ∂posM k = ∏ i, ∏ j, ((ct (f i) j).factorial : ℝ) := by
    intro f
    have e := integral_fintype_prod_eq_prod (ι := Fin k × Fin k) (𝕜 := ℝ)
      (fun p x => 2 * x * Real.exp (-x ^ 2) * x ^ (ct (f p.1) p.2 + ct (f p.1) p.2)) (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioi 0))
    refine e.trans ?_
    rw [Fintype.prod_prod_type]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => radial_one _
  have expand : ∀ x : Mat k, rad x * ∏ i, (∑ j, x (i, j) ^ 2) ^ n = ∑ f : Fin k → Fin n → Fin k, R f x := by
    intro x
    have e1 : ∀ i : Fin k, (∑ j, x (i, j) ^ 2) ^ n = ∑ f : Fin n → Fin k, ∏ j, x (i, j) ^ (ct f j + ct f j) := by
      intro i
      rw [Fintype.sum_pow]
      refine sum_congr rfl fun f _ => ?_
      rw [← prod_fiberwise univ f]
      refine prod_congr rfl fun j _ => ?_
      rw [prod_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], prod_const, ← pow_mul]
      congr 1
      unfold ct; ring
    rw [prod_congr rfl fun i _ => e1 i, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    simp only [R]
    rw [prod_mul_distrib, Fintype.prod_prod_type (f := fun p : Fin k × Fin k => x p ^ (ct (f p.1) p.2 + ct (f p.1) p.2))]
    rfl
  have total : ∫ x, rad x * ∏ i, (∑ j, x (i, j) ^ 2) ^ n ∂posM k = ((k.ascFactorial n : ℕ) : ℝ) ^ k := by
    simp only [expand]
    rw [integral_finsetSum _ fun f _ => iR f, sum_congr rfl fun f _ => vR f, ← Fintype.prod_sum (fun (_ : Fin k) (f : Fin n → Fin k) => ∏ j, ((ct f j).factorial : ℝ)),
      prod_const, card_univ, Fintype.card_fin, ← sum_ct n]
    push_cast; rfl
  have rad0 : ∀ᵐ x ∂posM k, 0 ≤ rad x := by
    rw [LatinSeq.Gauss.posM_eq]
    refine (ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)).2 (.of_forall fun x hx => prod_nonneg fun p _ => ?_)
    have : 0 < x p := hx p (Set.mem_univ _)
    positivity
  rw [left, abs_of_nonneg]
  · rw [← total]
    refine integral_mono_ae iW ?_ ?_
    · simp only [expand]; exact integrable_finsetSum _ fun f _ => iR f
    · filter_upwards [rad0] with x hx
      exact mul_le_mul_of_nonneg_left (signed_poly x).2 hx
  · refine integral_nonneg_of_ae ?_
    filter_upwards [rad0] with x hx
    exact mul_nonneg hx (signed_poly x).1

end

end HamBip.Balance
