module

public import Duplex.Definitions

@[expose] public section

/-!
# The sum over pairings, level by level

`level M q f` is the part with `q` pairs of the sum over all pairings of the occurrences in `f`.
The rule for one distinguished occurrence determines it.
-/

namespace Duplex.Pairs
open Finset
open scoped BigOperators Classical

noncomputable section
variable {σ A : Type} [Fintype σ] [CommRing A]

/-- `laplace` as a linear map. -/
def lap (M : Matrix σ σ A) : Module.End A (MvPolynomial σ A) where
  toFun := laplace M
  map_add' f g := by simp [laplace, mul_add, sum_add_distrib]
  map_smul' c f := by
    simp only [laplace, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring

lemma lap_apply (M : Matrix σ σ A) (f) : lap M f = laplace M f := rfl

lemma lap_pow (M : Matrix σ σ A) (q : ℕ) (f) : (lap M ^ q) f = (laplace M)^[q] f := by
  rw [Module.End.pow_apply]; rfl

lemma lap_pderiv (M : Matrix σ σ A) (j : σ) (f) :
    lap M (MvPolynomial.pderiv j f) = MvPolynomial.pderiv j (lap M f) := by
  simp only [lap_apply, laplace, map_sum, MvPolynomial.pderiv_C_mul]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [MvPolynomial.pderiv_comm w j, MvPolynomial.pderiv_comm v j]

lemma lap_X_mul (M : Matrix σ σ A) (h : M.IsSymm) (i : σ) (f) :
    lap M (MvPolynomial.X i * f) = MvPolynomial.X i * lap M f +
      2 * ∑ j, MvPolynomial.C (M i j) * MvPolynomial.pderiv j f := by
  have e (v w : σ) : MvPolynomial.C (M v w) * MvPolynomial.pderiv v (MvPolynomial.pderiv w (MvPolynomial.X i * f)) =
      MvPolynomial.X i * (MvPolynomial.C (M v w) * MvPolynomial.pderiv v (MvPolynomial.pderiv w f)) +
      ((if i = v then MvPolynomial.C (M v w) * MvPolynomial.pderiv w f else 0) +
        (if i = w then MvPolynomial.C (M v w) * MvPolynomial.pderiv v f else 0)) := by
    have x (v : σ) : MvPolynomial.pderiv v (MvPolynomial.X i : MvPolynomial σ A) = MvPolynomial.C (if i = v then 1 else 0) := by
      rw [MvPolynomial.pderiv_X, Pi.single_apply]; split_ifs <;> simp
    simp only [MvPolynomial.pderiv_mul, map_add, x, MvPolynomial.pderiv_C, zero_mul, zero_add]
    split_ifs <;> simp <;> ring
  simp only [lap_apply, laplace, e, sum_add_distrib, mul_sum]
  congr 1
  rw [← mul_sum, two_mul]
  congr 1
  · simp [sum_comm (s := univ) (t := univ)]
  · simp only [sum_ite_eq, mem_univ, if_true]
    exact sum_congr rfl fun v _ => by rw [h.apply]

lemma pow_X_mul (M : Matrix σ σ A) (h : M.IsSymm) (i : σ) (q : ℕ) (f) :
    (lap M ^ (q + 1)) (MvPolynomial.X i * f) = MvPolynomial.X i * (lap M ^ (q + 1)) f +
      2 * ((q : MvPolynomial σ A) + 1) * ∑ j, MvPolynomial.C (M i j) * (lap M ^ q) (MvPolynomial.pderiv j f) := by
  have c (j : σ) (q : ℕ) (g) : (lap M ^ q) (MvPolynomial.pderiv j g) = MvPolynomial.pderiv j ((lap M ^ q) g) := by
    induction q with
    | zero => simp
    | succ q ih => rw [pow_succ', Module.End.mul_apply, ih, lap_pderiv, Module.End.mul_apply]
  have s (a : A) (q : ℕ) (g) : (lap M ^ q) (MvPolynomial.C a * g) = MvPolynomial.C a * (lap M ^ q) g := by
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]
  induction q with
  | zero => simp [lap_X_mul M h]
  | succ q ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_add, lap_X_mul M h, ← Module.End.mul_apply, ← pow_succ']
    have t : lap M (2 * ((q : MvPolynomial σ A) + 1) * ∑ j, MvPolynomial.C (M i j) * (lap M ^ q) (MvPolynomial.pderiv j f)) =
        2 * ((q : MvPolynomial σ A) + 1) * ∑ j, MvPolynomial.C (M i j) * (lap M ^ (q + 1)) (MvPolynomial.pderiv j f) := by
      have k : (2 * ((q : MvPolynomial σ A) + 1)) = MvPolynomial.C (2 * ((q : A) + 1)) := by
        rw [map_mul, map_add, map_natCast, map_one, map_ofNat]
      rw [k, ← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, map_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul, pow_succ', Module.End.mul_apply]
    rw [t]
    simp only [← c]
    push_cast
    ring

variable [Algebra ℚ A]

/-- The part with `q` pairs. -/
def level (M : Matrix σ σ A) (q : ℕ) : MvPolynomial σ A →ₗ[A] A where
  toFun f := algebraMap ℚ A (1 / (2 ^ q * q.factorial : ℕ)) * MvPolynomial.eval 0 ((lap M ^ q) f)
  map_add' f g := by simp [mul_add]
  map_smul' c f := by simp only [map_smul, MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]; ring

lemma level_zero (M : Matrix σ σ A) (f) : level M 0 f = MvPolynomial.eval 0 f := by simp [level]

lemma level_zero_X (M : Matrix σ σ A) (i : σ) (f) : level M 0 (MvPolynomial.X i * f) = 0 := by simp [level]

lemma half (q : ℕ) : (1 / (2 ^ (q + 1) * (q + 1).factorial : ℕ) : ℚ) * (2 * (q + 1)) = 1 / (2 ^ q * q.factorial : ℕ) := by
  rw [Nat.factorial_succ]
  have := q.factorial_pos
  push_cast
  field_simp
  ring

/-- The rule for a distinguished occurrence. -/
theorem level_X (M : Matrix σ σ A) (h : M.IsSymm) (i : σ) (q : ℕ) (f) :
    level M (q + 1) (MvPolynomial.X i * f) = ∑ j, M i j * level M q (MvPolynomial.pderiv j f) := by
  have e := half q
  have e' : algebraMap ℚ A (1 / (2 ^ (q + 1) * (q + 1).factorial : ℕ)) * (2 * ((q : A) + 1)) =
      algebraMap ℚ A (1 / (2 ^ q * q.factorial : ℕ)) := by
    rw [← e]; simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]
  simp only [level, LinearMap.coe_mk, AddHom.coe_mk, pow_X_mul M h]
  rw [← e']
  simp only [map_add, map_mul, MvPolynomial.eval_X, map_sum, MvPolynomial.eval_C, map_ofNat, map_natCast, map_one,
    Pi.zero_apply, zero_mul, zero_add, mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma lap_succ (M : Matrix σ σ A) (q : ℕ) (f) : 2 * ((q : A) + 1) * level M (q + 1) f = level M q (lap M f) := by
  have e' : algebraMap ℚ A (1 / (2 ^ (q + 1) * (q + 1).factorial : ℕ)) * (2 * ((q : A) + 1)) =
      algebraMap ℚ A (1 / (2 ^ q * q.factorial : ℕ)) := by
    rw [← half q]; simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]
  simp only [level, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← e', ← Module.End.mul_apply, ← pow_succ]
  ring

end

end Duplex.Pairs
