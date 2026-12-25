module

public import BoundedDegree.Local.Polymers.Theorem

@[expose] public section

/-!
# A Gaussian integral with a complex symmetric quadratic form
-/

namespace BoundedDegree.Local.Core.PLog

open Finset Complex MeasureTheory ProbabilityTheory Matrix
open BoundedDegree.Local.Polymers (γ int_exp int_quad int_exp_sq pi_rotate ortho Op differentiableOn_integral)
open scoped Real Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Operator bounds -/

def vecOf (A : V → V → ℂ) (x : V → ℂ) : EuclideanSpace ℂ V := WithLp.toLp 2 fun u => ∑ v, A u v * x v

lemma op_iff {δ : ℝ} (hδ : 0 ≤ δ) (A : V → V → ℂ) :
    Op δ A ↔ ∀ x : V → ℂ, ‖vecOf A x‖ ≤ δ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ V)‖ := by
  refine forall_congr' fun x => ?_
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _)) two_ne_zero, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rfl

lemma op_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : V → V → ℂ} (hA : Op a A) (hB : Op b B) :
    Op (a + b) fun u v => A u v + B u v := by
  rw [op_iff (add_nonneg ha hb)]
  intro x
  have e : vecOf (fun u v => A u v + B u v) x = vecOf A x + vecOf B x := by
    ext u; simp [vecOf, add_mul, sum_add_distrib]
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((op_iff ha A).1 hA x) ((op_iff hb B).1 hB x))

lemma op_smul {a : ℝ} (z : ℂ) {A : V → V → ℂ} (hA : Op a A) : Op (‖z‖ * a) fun u v => z * A u v := by
  intro x
  have e : ∀ u, ∑ v, z * A u v * x v = z * ∑ v, A u v * x v := fun u => by
    rw [mul_sum]; exact sum_congr rfl fun v _ => mul_assoc _ _ _
  simp only [e, norm_mul, mul_pow]
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA x) (sq_nonneg _)

lemma op_conj {a : ℝ} {A : V → V → ℂ} (hA : Op a A) : Op a fun u v => (starRingEnd ℂ) (A u v) := by
  intro x
  have h := hA fun v => (starRingEnd ℂ) (x v)
  have e : ∀ u, ∑ v, (starRingEnd ℂ) (A u v) * x v = (starRingEnd ℂ) (∑ v, A u v * (starRingEnd ℂ) (x v)) := by
    intro u
    rw [map_sum]
    exact sum_congr rfl fun v _ => by rw [map_mul, Complex.conj_conj]
  simp only [e, RCLike.norm_conj] at h ⊢
  exact h

lemma op_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {A : V → V → ℂ} (hA : Op a A) : Op b A := fun x =>
  (hA x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (by positivity))

lemma det_one_add_ne {a : ℝ} (ha : 0 ≤ a) (a1 : a < 1) {A : Matrix V V ℂ} (hA : Op a fun u v => A u v) :
    (1 + A).det ≠ 0 := by
  intro h
  obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 := (op_iff ha _).1 hA x
  have e : vecOf (fun u v => A u v) x = - (WithLp.toLp 2 x : EuclideanSpace ℂ V) := by
    ext u
    have := congrFun hx u
    rw [add_mulVec, one_mulVec, Pi.add_apply, Pi.zero_apply] at this
    simp only [vecOf, PiLp.neg_apply]
    exact eq_neg_of_add_eq_zero_right this
  rw [e, norm_neg] at h1
  have n0 : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℂ V)‖ := by
    refine norm_pos_iff.2 fun h => x0 ?_
    exact (WithLp.toLp_eq_zero 2).1 h
  nlinarith

/-! ## The integral -/

def gInt (M : V → V → ℂ) (b : V → ℂ) : ℂ :=
  ∫ g : V → ℝ, cexp (I * ∑ v, b v * g v - (1 / 2) * ∑ u, ∑ v, M u v * g u * g v)
    ∂(Measure.pi fun _ => γ)

lemma int_line (μ β : ℝ) (hμ : |μ| ≤ 1 / 2) :
    (∫ y : ℝ, cexp (I * β * y - μ / 2 * (y : ℂ) ^ 2) ∂γ) ^ 2 * (1 + μ)
      = cexp (-((β : ℂ) ^ 2 / (1 + μ))) := by
  have m := abs_le.1 hμ
  have p : (0:ℝ) < 1 + μ := by linarith [m.1]
  have p' : (1 + (μ:ℂ)) ≠ 0 := by
    have : ((1 + μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 p.ne'
    simpa using this
  by_cases h0 : μ = 0
  · subst h0
    have e : (fun y : ℝ => cexp (I * β * y - ((0:ℝ):ℂ) / 2 * (y : ℂ) ^ 2)) = fun y : ℝ => cexp (I * β * y) := by
      funext y; simp
    rw [e, int_exp, ← Complex.exp_nat_mul]
    simp only [ofReal_zero, add_zero, mul_one, div_one]
    congr 1
    rw [mul_pow, I_sq]
    push_cast; ring
  have m0 : (μ:ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  have q := int_quad (μ:ℂ) ((β:ℂ) / μ) 1 (by simp; linarith [m.1])
  have e : (fun y : ℝ => cexp ((μ:ℂ) / 2 * ((β:ℂ) / μ + I * 1 * y) ^ 2))
      = fun y : ℝ => cexp ((β:ℂ) ^ 2 / (2 * μ)) * cexp (I * β * y - μ / 2 * (y : ℂ) ^ 2) := by
    funext y
    rw [← Complex.exp_add]
    congr 1
    have : (I * y) ^ 2 = -((y:ℂ) ^ 2) := by rw [mul_pow, I_sq]; ring
    field_simp
    linear_combination (μ:ℂ) ^ 2 * this
  rw [e, integral_const_mul] at q
  simp only [one_pow, mul_one] at q
  have q' : ∫ y : ℝ, cexp (I * β * y - μ / 2 * (y : ℂ) ^ 2) ∂γ
      = cexp (-((β:ℂ) ^ 2 / (2 * μ))) * (cexp (-(Complex.log (1 + μ)) / 2)
          * cexp ((μ:ℂ) * ((β:ℂ) / μ) ^ 2 / (2 * (1 + μ)))) := by
    rw [← q, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [q']
  have h1 : cexp (-(Complex.log (1 + μ)) / 2) ^ 2 = (1 + (μ:ℂ))⁻¹ := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Complex.exp_neg,
      Complex.exp_log p']
  have h2 : cexp (-((β:ℂ) ^ 2 / (2 * μ))) ^ 2 * cexp ((μ:ℂ) * ((β:ℂ) / μ) ^ 2 / (2 * (1 + μ))) ^ 2
      = cexp (-((β : ℂ) ^ 2 / (1 + μ))) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [mul_pow, mul_pow, h1, ← h2]
  field_simp

/-- The identity for a real symmetric matrix. -/
lemma gInt_real (X : Matrix V V ℝ) (hX : X.IsHermitian) (hop : Op (1 / 2) fun u v => (X u v : ℂ))
    (b : V → ℂ) (br : V → ℝ) (hb : ∀ v, b v = br v) :
    gInt (fun u v => (X u v : ℂ)) b ^ 2 * (1 + X.map (algebraMap ℝ ℂ)).det
      = cexp (-(b ⬝ᵥ ((1 + X.map (algebraMap ℝ ℂ))⁻¹ *ᵥ b))) := by
  set B := hX.eigenvectorBasis with hB
  set μ := hX.eigenvalues with hμ
  have eig : ∀ k u, ∑ v, X u v * B k v = μ k * B k u := fun k u => by
    have := congrFun (hX.mulVec_eigenvectorBasis k) u
    simpa [mulVec, dotProduct] using this
  have nB : ∀ k, ∑ u, B k u * B k u = 1 := fun k => by rw [ortho B k k, if_pos rfl]
  have par : ∀ x y : V → ℂ, ∑ k, (∑ u, x u * B k u) * (∑ v, y v * B k v) = ∑ u, x u * y u := by
    intro x y
    set U : Matrix V V ℂ := Matrix.of fun k u => (B k u : ℂ) with hUd
    have UU : U * U.transpose = 1 := by
      refine Matrix.ext fun k l => ?_
      have := congrArg (fun r : ℝ => (r : ℂ)) (ortho B k l)
      push_cast at this
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hUd, Matrix.of_apply, Matrix.one_apply]
      rw [this]
      split_ifs <;> simp
    have U' : U.transpose * U = 1 := mul_eq_one_comm.1 UU
    have d : ∀ u v, ∑ k, (B k u : ℂ) * B k v = if u = v then 1 else 0 := fun u v => by
      have := congrFun (congrFun U' u) v
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, hUd, Matrix.of_apply, Matrix.one_apply] using this
    calc ∑ k, (∑ u, x u * B k u) * (∑ v, y v * B k v)
        = ∑ k, ∑ u, ∑ v, x u * y v * ((B k u : ℂ) * B k v) := by
          refine sum_congr rfl fun k _ => ?_
          rw [sum_mul_sum]
          exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      _ = ∑ u, ∑ k, ∑ v, x u * y v * ((B k u : ℂ) * B k v) := sum_comm
      _ = ∑ u, ∑ v, x u * y v * ∑ k, (B k u : ℂ) * B k v := by
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun v _ => (mul_sum _ _ _).symm
      _ = ∑ u, x u * y u := by
          refine sum_congr rfl fun u _ => ?_
          simp [d]
  have mμ : ∀ k, |μ k| ≤ 1 / 2 := fun k => by
    have h := hop fun v => (B k v : ℂ)
    have e : ∀ u, ∑ v, (X u v : ℂ) * (B k v : ℂ) = (μ k : ℂ) * B k u := fun u => by
      have := congrArg (fun r : ℝ => (r : ℂ)) (eig k u)
      push_cast at this
      exact this
    simp only [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    rw [← mul_sum] at h
    have e1 : ∑ u, B k u ^ 2 = 1 := by simpa only [sq] using nB k
    rw [e1, mul_one, mul_one] at h
    exact abs_le_of_sq_le_sq h (by norm_num)
  set β : V → ℝ := fun k => ∑ v, br v * B k v with hβ
  have I1 : gInt (fun u v => (X u v : ℂ)) b
      = ∏ k, ∫ y : ℝ, cexp (I * β k * y - μ k / 2 * (y : ℂ) ^ 2) ∂γ := by
    unfold gInt
    rw [pi_rotate B _ (by fun_prop), ← integral_fintype_prod_eq_prod
      (f := fun k (y : ℝ) => cexp (I * β k * y - μ k / 2 * (y : ℂ) ^ 2))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [← Complex.exp_sum]
    congr 1
    have l : ∑ v, b v * ((∑ k, y k * B k v : ℝ) : ℂ) = ∑ k, (β k : ℂ) * y k := by
      simp only [hb, hβ]
      push_cast
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun v _ => by ring
    have qr : ∑ u, ∑ v, X u v * (∑ k, y k * B k u) * (∑ k, y k * B k v) = ∑ k, μ k * y k ^ 2 := by
      have s1 : ∀ u, ∑ v, X u v * (∑ k, y k * B k v) = ∑ k, y k * (μ k * B k u) := fun u => by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← eig k u, mul_sum]
        exact sum_congr rfl fun v _ => by ring
      calc ∑ u, ∑ v, X u v * (∑ k, y k * B k u) * (∑ k, y k * B k v)
          = ∑ u, (∑ k, y k * B k u) * ∑ k, y k * (μ k * B k u) := by
            refine sum_congr rfl fun u _ => ?_
            rw [← s1 u, mul_sum]
            exact sum_congr rfl fun v _ => by ring
        _ = ∑ l, y l * μ l * ∑ k, y k * ∑ u, B k u * B l u := by
            simp only [mul_sum, sum_mul]
            rw [sum_comm]
            refine sum_congr rfl fun l _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun k _ => sum_congr rfl fun u _ => by ring
        _ = ∑ k, μ k * y k ^ 2 := by
            refine sum_congr rfl fun l _ => ?_
            simp only [ortho B, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
            ring
    have q : ∑ u, ∑ v, (X u v : ℂ) * ((∑ k, y k * B k u : ℝ) : ℂ) * ((∑ k, y k * B k v : ℝ) : ℂ)
        = ∑ k, (μ k : ℂ) * (y k : ℂ) ^ 2 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) qr
      push_cast at this ⊢
      exact this
    rw [l, q, sum_sub_distrib, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · exact sum_congr rfl fun k _ => by ring
  set A : Matrix V V ℂ := 1 + X.map (algebraMap ℝ ℂ) with hA
  have dA : A.det = ∏ k, (1 + (μ k : ℂ)) := by
    have e : A = (1 + X).map (algebraMap ℝ ℂ) := by
      rw [hA]
      ext u v
      by_cases h : u = v <;> simp [one_apply, h]
    have H1 : (1 + X).det = ∏ k, (1 + μ k) := by
      have s := hX.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at s
      set U := (hX.eigenvectorUnitary : Matrix V V ℝ) with hU
      have uu : U * star U = 1 := Unitary.coe_mul_star_self _
      have e2 : 1 + X = U * (1 + diagonal (RCLike.ofReal ∘ hX.eigenvalues)) * star U := by
        conv_lhs => rw [s]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, uu]
      rw [e2, det_mul_right_comm, uu, one_mul, ← diagonal_one, diagonal_add, det_diagonal]
      rfl
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, H1]
    simp
  have A0 : A.det ≠ 0 := by
    rw [dA]
    refine prod_ne_zero_iff.2 fun k _ => ?_
    have : ((1 + μ k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by have := (abs_le.1 (mμ k)).1; linarith)
    simpa using this
  set c : V → ℂ := A⁻¹ *ᵥ b with hc
  have Ac : A *ᵥ c = b := by
    rw [hc, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 A0), one_mulVec]
  set cc : V → ℂ := fun k => ∑ v, c v * B k v with hcc
  have βc : ∀ k, (β k : ℂ) = (1 + μ k) * cc k := fun k => by
    have e1 : (β k : ℂ) = ∑ u, b u * B k u := by simp [hβ, hb]
    have e2 : ∀ u, b u = c u + ∑ v, (X u v : ℂ) * c v := fun u => by
      rw [← Ac, hA, add_mulVec, one_mulVec]
      simp [mulVec, dotProduct]
    have sym : ∀ u v, X u v = X v u := fun u v => by
      have := congrFun (congrFun hX.eq v) u
      simpa using this
    have e3 : ∑ u, (∑ v, (X u v : ℂ) * c v) * B k u = (μ k : ℂ) * cc k := by
      simp only [hcc, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      have := congrArg (fun r : ℝ => (r : ℂ)) (eig k v)
      push_cast at this
      calc ∑ u, (X u v : ℂ) * c v * (B k u : ℂ) = c v * ∑ u, (X v u : ℂ) * (B k u : ℂ) := by
            rw [mul_sum]
            exact sum_congr rfl fun u _ => by rw [sym u v]; ring
        _ = (μ k : ℂ) * (c v * B k v) := by rw [this]; ring
    rw [e1, add_mul, one_mul, ← e3, hcc, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by rw [e2 u, add_mul]
  have bc : b ⬝ᵥ c = ∑ k, (β k : ℂ) ^ 2 / (1 + μ k) := by
    have := par b c
    unfold dotProduct
    rw [← this]
    refine sum_congr rfl fun k _ => ?_
    have p : (1 + (μ k : ℂ)) ≠ 0 := by
      have : ((1 + μ k : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by have := (abs_le.1 (mμ k)).1; linarith)
      simpa using this
    have e1 : ∑ u, b u * (B k u : ℂ) = (β k : ℂ) := by simp [hβ, hb]
    rw [e1]
    change (β k : ℂ) * cc k = _
    rw [βc k]
    field_simp
  rw [I1, dA, ← prod_pow, ← prod_mul_distrib, bc, ← sum_neg_distrib, Complex.exp_sum]
  exact prod_congr rfl fun k _ => int_line (μ k) (β k) (mμ k)

lemma diff_det {U : Set ℂ} (A : ℂ → Matrix V V ℂ) (hA : ∀ u v, DifferentiableOn ℂ (fun z => A z u v) U) :
    DifferentiableOn ℂ (fun z => (A z).det) U := by
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => hA _ _)

lemma gInt_complex (M : V → V → ℂ) (hs : ∀ u v, M u v = M v u) (hM : Op (1 / 8) M) (b : V → ℂ) :
    gInt M b ^ 2 * (1 + Matrix.of M).det = cexp (-(b ⬝ᵥ ((1 + Matrix.of M)⁻¹ *ᵥ b))) := by
  set R : V → V → ℂ := fun u v => ((M u v).re : ℂ) with hR
  set J : V → V → ℂ := fun u v => ((M u v).im : ℂ) with hJ
  have opR : Op (1 / 8) R := by
    have h := op_add (by positivity) (by positivity) (op_smul (1 / 2) hM) (op_smul (1 / 2) (op_conj hM))
    have e : (fun u v => (1 / 2 : ℂ) * M u v + 1 / 2 * (starRingEnd ℂ) (M u v)) = R := by
      funext u v
      rw [hR, ← mul_add, Complex.add_conj]
      push_cast; ring
    rw [e] at h
    have n : ‖(1 / 2 : ℂ)‖ * (1 / 8) + ‖(1 / 2 : ℂ)‖ * (1 / 8) = 1 / 8 := by
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]; norm_num
    rwa [n] at h
  have opJ : Op (1 / 8) J := by
    have h := op_add (by positivity) (by positivity) (op_smul (-I / 2) hM) (op_smul (I / 2) (op_conj hM))
    have e : (fun u v => (-I / 2) * M u v + I / 2 * (starRingEnd ℂ) (M u v)) = J := by
      funext u v
      rw [hJ]
      apply Complex.ext <;> simp <;> ring
    rw [e] at h
    have n : ‖(-I / 2 : ℂ)‖ * (1 / 8) + ‖(I / 2 : ℂ)‖ * (1 / 8) = 1 / 8 := by
      rw [show ‖(-I / 2 : ℂ)‖ = 1 / 2 by simp, show ‖(I / 2 : ℂ)‖ = 1 / 2 by simp]; norm_num
    rwa [n] at h
  set Mz : ℂ → V → V → ℂ := fun z u v => R u v + z * J u v with hMz
  set bz : ℂ → V → ℂ := fun z v => ((b v).re : ℂ) + z * ((b v).im : ℂ) with hbz
  have opz : ∀ z : ℂ, ‖z‖ ≤ 2 → Op (3 / 8) (Mz z) := fun z hz => by
    have h := op_add (by positivity) (by positivity) opR (op_smul z opJ)
    refine op_mono (by positivity) ?_ h
    nlinarith [norm_nonneg z]
  have d0 : ∀ z : ℂ, ‖z‖ < 2 → (1 + Matrix.of (Mz z)).det ≠ 0 := fun z hz =>
    det_one_add_ne (a := 3 / 8) (by norm_num) (by norm_num) (opz z hz.le)
  set F : ℂ → ℂ := fun z => gInt (Mz z) (bz z) ^ 2 * (1 + Matrix.of (Mz z)).det
    - cexp (-(bz z ⬝ᵥ ((1 + Matrix.of (Mz z))⁻¹ *ᵥ bz z))) with hF
  have mem : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) 2 ↔ ‖z‖ < 2 := fun z => by simp
  have dI : DifferentiableOn ℂ (fun z => gInt (Mz z) (bz z)) (Metric.ball 0 2) := by
    unfold gInt
    set Bd : V → ℝ := fun v => |(b v).re| + 2 * |(b v).im| with hBd
    set dom : (V → ℝ) → ℝ := fun g => Real.exp (∑ v, 4 * Bd v ^ 2) * ∏ v, Real.exp (g v ^ 2 / 4) with hdom
    have idom : Integrable dom (Measure.pi fun _ => γ) := by
      refine Integrable.const_mul ?_ _
      have h1 : Integrable (fun y : ℝ => Real.exp (y ^ 2 / 4)) γ := by
        have h := (int_exp_sq (c := 1 / 4) le_rfl).1
        refine h.congr (Filter.Eventually.of_forall fun y => ?_)
        simp only; congr 1; ring
      exact Integrable.fintype_prod (μ := fun _ : V => γ) (f := fun _ (y : ℝ) => Real.exp (y ^ 2 / 4))
        fun _ => h1
    refine differentiableOn_integral _ dom idom (fun z _ => ?_) (fun g => ?_) (fun z hz g => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Differentiable.differentiableOn ?_
      simp only [hbz, hMz]
      exact (((differentiable_const _).mul (Differentiable.fun_sum fun v _ => by fun_prop)).sub
        ((differentiable_const _).mul (Differentiable.fun_sum fun u _ =>
          Differentiable.fun_sum fun v _ => by fun_prop))).cexp
    · have z2 : ‖z‖ ≤ 2 := ((mem z).1 hz).le
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [hdom]
      simp only
      rw [← Real.exp_sum, ← Real.exp_add]
      refine Real.exp_le_exp.2 ((norm_sub_le _ _).trans ?_)
      have l : ‖I * ∑ v, bz z v * g v‖ ≤ ∑ v, (4 * Bd v ^ 2 + g v ^ 2 / 16) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : ‖bz z v‖ ≤ Bd v := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hBd]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right z2 (abs_nonneg _))
        have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (g v))
        have h3 : Bd v * |g v| ≤ 4 * Bd v ^ 2 + g v ^ 2 / 16 := by
          nlinarith [sq_nonneg (2 * Bd v - |g v| / 4), sq_abs (g v)]
        linarith
      have q : ‖(1 / 2 : ℂ) * ∑ u, ∑ v, Mz z u v * g u * g v‖ ≤ 3 / 16 * ∑ v, g v ^ 2 := by
        set x : EuclideanSpace ℂ V := WithLp.toLp 2 fun v => (g v : ℂ) with hx
        have e : ∑ u, ∑ v, Mz z u v * g u * g v = inner ℂ x (vecOf (Mz z) fun v => (g v : ℂ)) := by
          rw [PiLp.inner_apply]
          refine sum_congr rfl fun u _ => ?_
          simp only [vecOf, hx, RCLike.inner_apply, Complex.conj_ofReal]
          rw [sum_mul]
          exact sum_congr rfl fun v _ => by ring
        have nx : ‖x‖ ^ 2 = ∑ v, g v ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact sum_congr rfl fun v _ => by simp [hx]
        have h1 := (op_iff (by positivity) _).1 (opz z z2) fun v => (g v : ℂ)
        rw [norm_mul, e, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp, ← nx]
        have h2 := (norm_inner_le_norm (𝕜 := ℂ) x (vecOf (Mz z) fun v => (g v : ℂ))).trans
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        rw [← hx] at h2
        nlinarith
      refine (add_le_add l q).trans ?_
      rw [sum_add_distrib, ← sum_div]
      have s0 : 0 ≤ ∑ v, g v ^ 2 := sum_nonneg fun v _ => sq_nonneg _
      have e2 : ∑ v, g v ^ 2 / 4 = (∑ v, g v ^ 2) / 4 := (sum_div _ _ _).symm
      rw [e2]
      linarith
  have dM : ∀ u v, DifferentiableOn ℂ (fun z => (1 + Matrix.of (Mz z)) u v) (Metric.ball 0 2) := by
    intro u v
    simp only [Matrix.add_apply, Matrix.of_apply, hMz]
    exact Differentiable.differentiableOn (by fun_prop)
  have dd := diff_det (fun z => 1 + Matrix.of (Mz z)) dM
  have dadj : ∀ u v, DifferentiableOn ℂ (fun z => (1 + Matrix.of (Mz z)).adjugate u v) (Metric.ball 0 2) := by
    intro u v
    simp only [Matrix.adjugate_apply]
    refine diff_det _ fun k l => ?_
    by_cases h : k = v
    · simp only [h, Matrix.updateRow_self]; exact differentiableOn_const _
    · simp only [Matrix.updateRow_ne h]; exact dM k l
  have dinv : ∀ u v, DifferentiableOn ℂ (fun z => (1 + Matrix.of (Mz z))⁻¹ u v) (Metric.ball 0 2) := by
    intro u v
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    exact (dd.inv fun z hz => d0 z ((mem z).1 hz)).mul (dadj u v)
  have dF : DifferentiableOn ℂ F (Metric.ball 0 2) := by
    refine ((dI.pow 2).mul dd).sub (DifferentiableOn.cexp (DifferentiableOn.neg ?_))
    unfold dotProduct mulVec dotProduct
    have db : ∀ v, DifferentiableOn ℂ (fun z => bz z v) (Metric.ball 0 2) := fun v =>
      Differentiable.differentiableOn (by simp only [hbz]; fun_prop)
    exact DifferentiableOn.fun_sum fun u _ => (db u).mul
      (DifferentiableOn.fun_sum fun v _ => (dinv u v).mul (db v))
  have real : ∀ s : ℝ, |s| < 2 → F s = 0 := by
    intro s hs2
    set X : Matrix V V ℝ := Matrix.of fun u v => (M u v).re + s * (M u v).im with hX
    have XH : X.IsHermitian := by
      refine Matrix.IsHermitian.ext fun u v => ?_
      simp [hX, hs v u]
    have eM : Mz s = fun u v => (X u v : ℂ) := by
      funext u v; simp [hMz, hR, hJ, hX]
    have ns : ‖(s : ℂ)‖ ≤ 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hs2.le
    have h := gInt_real X XH (eM ▸ op_mono (by norm_num) (by norm_num) (opz s ns)) (bz s)
      (fun v => (b v).re + s * (b v).im) fun v => by simp [hbz]
    have eA : (1 : Matrix V V ℂ) + Matrix.of (Mz s) = 1 + X.map (algebraMap ℝ ℂ) := by
      rw [eM]; rfl
    simp only [hF]
    rw [sub_eq_zero, eA, eM]
    exact h
  have an : AnalyticOnNhd ℂ F (Metric.ball 0 2) := dF.analyticOnNhd Metric.isOpen_ball
  have freq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, F z = 0 := by
    have t : Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with s hs2
        simpa using hs2
    refine t.frequently (Filter.Eventually.frequently ?_)
    have : ∀ᶠ s : ℝ in nhdsWithin 0 {0}ᶜ, |s| < 2 := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) two_pos] with s hs2
      simpa using hs2
    filter_upwards [this] with s hs2
    exact real s hs2
  have z := an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self two_pos) freq (show I ∈ Metric.ball (0 : ℂ) 2 by simp)
  have eM : Mz I = M := by
    funext u v
    simp only [hMz, hR, hJ]
    rw [mul_comm]; exact Complex.re_add_im _
  have eb : bz I = b := by
    funext v
    simp only [hbz]
    rw [mul_comm]; exact Complex.re_add_im _
  simp only [hF, Pi.zero_apply, eM, eb] at z
  exact sub_eq_zero.1 z

end

end BoundedDegree.Local.Core.PLog
