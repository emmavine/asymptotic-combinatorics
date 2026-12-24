module

public import DenseHost.Blocks.FieldRep

@[expose] public section

/-!
# `FieldNear`, part 3: diagonalisation and the determinant; reduction to the remainder
-/

namespace DenseHost.Blocks

open Finset Filter MeasureTheory Matrix OneFactorizations OneFactorizations.Common OneFactorizations.Sequential
open OneFactorizations.ClusterExpansion OneFactorizations.GaussEstimate
open scoped Nat Topology Classical

noncomputable section

variable {N k M : ℕ}

/-- The gradient of `log per`. -/
def mm (y : Mat k) (p : Fin k × Fin k) : ℝ := cD y {p} / per y

/-- The Hessian of `log per`. -/
def VV (y : Mat k) (p q : Fin k × Fin k) : ℝ := (if p = q then 0 else cD y {p, q} / per y) - mm y p * mm y q

/-- The remainder weight: `per (y + z) / per y` without its first two orders. -/
def uu (y : Mat k) (z : Fin k × Fin k → ℂ) : ℂ :=
  perC (fun p => (y p : ℂ) + z p) / (per y : ℂ) *
    Complex.exp (-(∑ p, (mm y p : ℂ) * z p) - (∑ p, ∑ q, (VV y p q : ℂ) * z p * z q) / 2)

/-- A spectral decomposition of a real symmetric matrix. -/
lemma eig {ι : Type} [Fintype ι] (A : ι → ι → ℝ) (hA : ∀ u v, A u v = A v u) :
    ∃ (Q : ι → ι → ℝ) (l : ι → ℝ), (∀ u v, ∑ a, l a * Q u a * Q v a = A u v) ∧
      (∀ u v, ∑ a, Q u a * Q v a = if u = v then 1 else 0) ∧
      (∀ a b, ∑ u, Q u a * Q u b = if a = b then 1 else 0) := by
  classical
  have h : (Matrix.of A).IsHermitian := by
    ext u v
    simp [conjTranspose_apply, hA u v]
  set U : Matrix ι ι ℝ := (h.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have u1 : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).1 h.eigenvectorUnitary.2
  have u2 : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').1 h.eigenvectorUnitary.2
  have sp : Matrix.of A = U * diagonal h.eigenvalues * star U := by
    have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  refine ⟨fun u a => U u a, h.eigenvalues, fun u v => ?_, fun u v => ?_, fun a b => ?_⟩
  · beta_reduce
    have := congrFun (congrFun sp u) v
    rw [Matrix.of_apply] at this
    rw [this, Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    ring
  · beta_reduce
    have := congrFun (congrFun u1 u) v
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  · beta_reduce
    have := congrFun (congrFun u2 a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this

/-- The exact factorisation of the field. -/
lemma field_factor (e : Fin N × (Fin k × Fin k) ≃ Fin M) (W : Fin N → Fin N → ℝ) (hW : ∀ u v, W u v = W v u)
    (hrow : ∀ u, ∑ v, W u v = 0) (y : Mat k) (hper : 0 < per y)
    (s : Fin N → ℂ) (Q : Fin N → Fin N → ℝ) (l : Fin N → ℝ) (hs : ∀ a, s a ^ 2 = (l a : ℂ))
    (E : Fin k × Fin k → Fin k × Fin k → ℝ) (μ : Fin k × Fin k → ℝ)
    (hQ : ∀ u v, ∑ a, l a * Q u a * Q v a = W u v)
    (hQo : ∀ a b, ∑ u, Q u a * Q u b = if a = b then 1 else 0)
    (hEo : ∀ p q, ∑ r, E p r * E q r = if p = q then 1 else 0)
    (hEo' : ∀ r r', ∑ p, E p r * E p r' = if r = r' then 1 else 0)
    (hμ : ∀ p q, ∑ r, μ r * E p r * E q r = VV y p q)
    (c : Fin M → ℝ) (hc : ∀ a r, c (e (a, r)) = l a * μ r) (hc1 : ∀ i, c i < 1) :
    (Phi W y : ℂ) = (per y : ℂ) ^ N * ((∏ i, (Real.sqrt (1 - c i))⁻¹ : ℝ) : ℂ) *
      gint (I := Fin M) (fun g => ∏ v, uu y (zv e s Q E (fun i => g i / Real.sqrt (1 - c i)) v)) := by
  have hQ' : ∀ u v, ∑ a, s a ^ 2 * Q u a * Q v a = W u v := by
    intro u v
    simp only [hs]
    rw [← hQ u v]
    push_cast; rfl
  have hp : (per y : ℂ) ≠ 0 := by exact_mod_cast hper.ne'
  -- the rows of the covariance vanish
  have col : ∀ a, s a * ∑ v, (Q v a : ℂ) = 0 := by
    intro a
    have h1 : l a * ∑ v, Q v a = 0 := by
      have h2 : ∑ v, Q v a * ∑ u, W v u = 0 := sum_eq_zero fun v _ => by rw [hrow, mul_zero]
      have h3 : ∑ v, Q v a * ∑ u, W v u = l a * ∑ u, Q u a := by
        calc ∑ v, Q v a * ∑ u, W v u = ∑ u, ∑ v, Q v a * W v u := by
              simp only [mul_sum]; exact Finset.sum_comm
          _ = ∑ u, ∑ b, (l b * Q u b) * ∑ v, Q v a * Q v b := by
              refine sum_congr rfl fun u _ => ?_
              simp only [← hQ, mul_sum]
              rw [Finset.sum_comm]
              exact sum_congr rfl fun b _ => sum_congr rfl fun v _ => by ring
          _ = ∑ u, l a * Q u a := by
              refine sum_congr rfl fun u _ => ?_
              simp only [hQo, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
          _ = l a * ∑ u, Q u a := by rw [mul_sum]
      rw [← h3, h2]
    rcases mul_eq_zero.1 h1 with h0 | h0
    · have : s a = 0 := by
        have := hs a
        rw [h0, Complex.ofReal_zero] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [this, zero_mul]
    · rw [← Complex.ofReal_sum, h0, Complex.ofReal_zero, mul_zero]
  have lin : ∀ (g : Fin M → ℝ) (p : Fin k × Fin k), ∑ v, zv e s Q E g v p = 0 := by
    intro g p
    unfold zv
    rw [Finset.sum_comm]
    refine sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine sum_eq_zero fun r _ => ?_
    have h : ∑ v, s a * (Q v a : ℂ) * E p r * g (e (a, r)) =
        (s a * ∑ v, (Q v a : ℂ)) * (E p r * g (e (a, r))) := by
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun v _ => by ring
    rw [h, col, zero_mul]
  have quad : ∀ g : Fin M → ℝ, ∑ v, ∑ p, ∑ q, (VV y p q : ℂ) * zv e s Q E g v p * zv e s Q E g v q =
      ((∑ i, c i * g i ^ 2 : ℝ) : ℂ) := by
    intro g
    set w : Fin N → Fin k × Fin k → ℂ := fun a r => s a * g (e (a, r)) with hw
    set ξ : Fin N → Fin k × Fin k → ℂ := fun v r => ∑ a, (Q v a : ℂ) * w a r with hξ
    have z1 : ∀ v p, zv e s Q E g v p = ∑ r, (E p r : ℂ) * ξ v r := by
      intro v p
      unfold zv
      rw [Finset.sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [hξ, mul_sum]
      exact sum_congr rfl fun a _ => by simp only [hw]; ring
    have diag : ∀ r r', ∑ p, ∑ q, (VV y p q : ℂ) * E p r * E q r' = if r = r' then (μ r : ℂ) else 0 := by
      intro r r'
      have h : ∑ p, ∑ q, VV y p q * E p r * E q r' = if r = r' then μ r else 0 := by
        have h1 : ∑ p, ∑ q, VV y p q * E p r * E q r' =
            ∑ t, μ t * (∑ p, E p t * E p r) * (∑ q, E q t * E q r') := by
          simp only [← hμ, sum_mul, mul_sum]
          rw [sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
        rw [h1]
        simp only [hEo', mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
          sum_ite_irrel, sum_const_zero]
        by_cases hr : r = r'
        · subst hr; simp
        · simp [hr, Ne.symm hr]
      split_ifs at h ⊢ <;> exact_mod_cast h
    have one : ∀ v, ∑ p, ∑ q, (VV y p q : ℂ) * zv e s Q E g v p * zv e s Q E g v q =
        ∑ r, (μ r : ℂ) * ξ v r ^ 2 := by
      intro v
      have h1 : ∑ p, ∑ q, (VV y p q : ℂ) * zv e s Q E g v p * zv e s Q E g v q =
          ∑ r, ∑ r', (∑ p, ∑ q, (VV y p q : ℂ) * E p r * E q r') * (ξ v r * ξ v r') := by
        have h2 : ∀ p q, (VV y p q : ℂ) * zv e s Q E g v p * zv e s Q E g v q =
            ∑ r, ∑ r', (VV y p q : ℂ) * E p r * E q r' * (ξ v r * ξ v r') := by
          intro p q
          rw [z1, z1, mul_assoc, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun r' _ => by ring
        simp only [h2, sum_mul]
        rw [sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
      rw [h1]
      refine sum_congr rfl fun r _ => ?_
      simp only [diag, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      ring
    have sq : ∀ r, ∑ v, ξ v r ^ 2 = ∑ a, w a r ^ 2 := by
      intro r
      have h1 : ∀ v, ξ v r ^ 2 = ∑ a, ∑ b, (Q v a : ℂ) * Q v b * (w a r * w b r) := by
        intro v
        rw [_root_.sq, hξ, sum_mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      simp only [h1]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      have h2 : ∀ b, ∑ v, (Q v a : ℂ) * Q v b * (w a r * w b r) = if a = b then w a r * w b r else 0 := by
        intro b
        rw [← sum_mul]
        have : ∑ v, (Q v a : ℂ) * Q v b = if a = b then 1 else 0 := by
          have := congrArg (fun x : ℝ => (x : ℂ)) (hQo a b)
          push_cast at this
          rw [this]
          try (split_ifs <;> simp)
        rw [this]; split_ifs <;> ring
      simp only [h2, sum_ite_eq, mem_univ, if_true, _root_.sq]
    rw [sum_congr rfl fun v _ => one v, Finset.sum_comm]
    simp only [← mul_sum, sq]
    have rhs : ((∑ i, c i * g i ^ 2 : ℝ) : ℂ) = ∑ a, ∑ r, ((l a * μ r : ℝ) : ℂ) * (g (e (a, r)) : ℂ) ^ 2 := by
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp only [hc]
      push_cast; rfl
    rw [rhs, Finset.sum_comm]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun r _ => ?_
    simp only [hw]
    rw [mul_pow, hs]; push_cast; ring
  have pt : ∀ g : Fin M → ℝ, ∏ v, perC (fun p => (y p : ℂ) + zv e s Q E g v p) =
      (per y : ℂ) ^ N * ((Real.exp (∑ i, c i * g i ^ 2 / 2) : ℂ) * ∏ v, uu y (zv e s Q E g v)) := by
    intro g
    have h1 : ∀ v, perC (fun p => (y p : ℂ) + zv e s Q E g v p) = (per y : ℂ) * uu y (zv e s Q E g v) *
        Complex.exp ((∑ p, (mm y p : ℂ) * zv e s Q E g v p) +
          (∑ p, ∑ q, (VV y p q : ℂ) * zv e s Q E g v p * zv e s Q E g v q) / 2) := by
      intro v
      unfold uu
      rw [← mul_assoc, mul_div_cancel₀ _ hp, mul_assoc, ← Complex.exp_add]
      rw [show ∀ a b : ℂ, -a - b + (a + b) = 0 from fun a b => by ring, Complex.exp_zero, mul_one]
    have h2 : ∑ v, ((∑ p, (mm y p : ℂ) * zv e s Q E g v p) +
        (∑ p, ∑ q, (VV y p q : ℂ) * zv e s Q E g v p * zv e s Q E g v q) / 2) =
        ((∑ i, c i * g i ^ 2 / 2 : ℝ) : ℂ) := by
      rw [sum_add_distrib, Finset.sum_comm]
      simp only [← mul_sum, lin, mul_zero, sum_const_zero, zero_add]
      rw [← sum_div, quad, ← sum_div]
      push_cast; rfl
    simp only [h1]
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Complex.exp_sum, h2,
      ← Complex.ofReal_exp]
    ring
  rw [Phi_gint e W hW y s Q E hQ' hEo]
  have h : (fun g : Fin M → ℝ => ∏ v, perC fun p => (y p : ℂ) + zv e s Q E g v p) =
      fun g => (per y : ℂ) ^ N * ((Real.exp (∑ i, c i * g i ^ 2 / 2) : ℂ) * ∏ v, uu y (zv e s Q E g v)) :=
    funext pt
  have hm : ∀ (a : ℂ) (f : (Fin M → ℝ) → ℂ), gint (I := Fin M) (fun g => a * f g) = a * gint (I := Fin M) f := by
    intro a f
    unfold gint
    rw [mul_smul_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    beta_reduce
    rw [mul_smul_comm]
  rw [h, hm, gint_tilt c hc1 (fun g => ∏ v, uu y (zv e s Q E g v)), mul_assoc]

end

end DenseHost.Blocks
