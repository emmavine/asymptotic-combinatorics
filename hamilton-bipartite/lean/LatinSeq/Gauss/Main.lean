module

public import LatinSeq.Gauss.Theta
public import LatinSeq.Gauss.Scaling

@[expose] public section

/-!
# `GaussUpper` and `GaussTail`
-/

namespace LatinSeq.Gauss

open Finset Equiv MeasureTheory Filter
open OneFactorizations.GaussEstimate (Mat tp per Gc rho Regime hh det_Tm hh_pos Aex Aex_near)
open scoped Classical Nat Topology

set_option maxRecDepth 20000

noncomputable section

variable {n m k N : ℕ} {a a' : ℝ}

/-- The main term of the normalized angular integral. -/
def phi0 (n m : ℕ) : ℝ :=
  ((2 * Real.pi) ^ (m * m))⁻¹ * (((m : ℝ) + 1) ^ m * Real.sqrt (Real.pi * m / n) ^ (m * m))

/-! ## The constant -/

lemma const_eq (hm : 2 ≤ m) (hn : 0 < n) :
    Kc n (m + 1) * (Gc (m + 1) (((2 * n : ℕ) : ℝ) / 2) * phi0 n m) = gaussMain n (m + 1) := by
  have hk3 : 3 ≤ m + 1 := by omega
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have mR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := by linarith
  have π0 := Real.pi_pos
  set k := m + 1 with hk
  have kR : (k : ℝ) = m + 1 := by rw [hk]; push_cast; ring
  have k0 : (0 : ℝ) < k := by rw [kR]; positivity
  have h0 := hh_pos hk3
  have p1 : ((n : ℝ) / (Real.exp 1 * k)) ^ (n * k) = ((n : ℝ) / k) ^ (n * k) * Real.exp (-((n : ℝ) * k)) := by
    have e : (n : ℝ) / (Real.exp 1 * k) = (n / k) * Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp
    rw [e, mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  have p2 : (2 * Real.pi * n) ^ ((k : ℝ) - 1 / 2) =
      (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt n) ^ (2 * m + 1) := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1
    rw [kR]; push_cast; ring
  have p3 : (k : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt k)⁻¹ := by
    rw [Real.rpow_neg k0.le, ← Real.sqrt_eq_rpow]
  have p4 : (1 - 1 / ((k : ℝ) - 1) ^ 2) ^ (-(((k : ℝ) - 1) ^ 2 / 2)) =
      ((Real.sqrt (hh k) * k / Real.sqrt m) ^ (m * m))⁻¹ := by
    have e : 1 - 1 / ((k : ℝ) - 1) ^ 2 = hh k * k ^ 2 / m := by
      unfold hh
      rw [kR]
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [add_sub_cancel_right]
      field_simp
      ring
    have q0 : (0 : ℝ) ≤ hh k * k ^ 2 / m := by positivity
    have s : Real.sqrt (hh k * k ^ 2 / m) = Real.sqrt (hh k) * k / Real.sqrt m := by
      rw [Real.sqrt_div' _ m0.le, Real.sqrt_mul h0.le, Real.sqrt_sq k0.le]
    rw [e, ← s, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((hh k * (k : ℝ) ^ 2 / m) ^ (1 / 2 : ℝ)), ← Real.rpow_mul q0, ← Real.rpow_neg q0]
    congr 1
    rw [kR]; push_cast; ring
  have G : Gc k (((2 * n : ℕ) : ℝ) / 2) =
      ((Real.sqrt 2 / Real.sqrt k) ^ (2 * m + 1) * Real.sqrt (hh k) ^ (m * m))⁻¹ *
        (Real.sqrt Real.pi / Real.sqrt n) ^ (k * k) := by
    unfold Gc
    rw [det_Tm hk3]
    have e1 : 2 * k - 1 = 2 * m + 1 := by omega
    have e2 : k - 1 = m := by omega
    have e3 : ((2 * n : ℕ) : ℝ) / 2 = n := by push_cast; ring
    rw [e1, e2, e3, ← Real.sqrt_div' _ nR.le, ← Real.sqrt_div' _ k0.le]
  have T : phi0 n m = ((2 * Real.pi) ^ (m * m))⁻¹ *
      ((k : ℝ) ^ m * (Real.sqrt Real.pi * Real.sqrt m / Real.sqrt n) ^ (m * m)) := by
    unfold phi0
    rw [kR, Real.sqrt_div' _ nR.le, Real.sqrt_mul π0.le]
  unfold gaussMain Kc
  rw [p1, p2, p3, p4, G, T]
  have kk : k * k = m * m + (2 * m + 1) := by rw [hk]; ring
  have s1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 π0
  have s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have s3 : 0 < Real.sqrt k := Real.sqrt_pos.2 k0
  have s4 : 0 < Real.sqrt n := Real.sqrt_pos.2 nR
  have s5 : 0 < Real.sqrt (hh k) := Real.sqrt_pos.2 h0
  have s6 : 0 < Real.sqrt m := Real.sqrt_pos.2 m0
  have q1 : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt π0.le).symm
  have q2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  have q3 : (k : ℝ) = Real.sqrt k ^ 2 := (Real.sq_sqrt k0.le).symm
  have q4 : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt nR.le).symm
  rw [pow_add ((n : ℝ) / k) (n * k) (k * k)]
  generalize ((n : ℝ) / k) ^ (n * k) = P
  generalize Real.exp (-((n : ℝ) * k)) = X
  generalize (k ! : ℝ) ^ (2 * n) = F
  have e1 : ((n : ℝ) / k) ^ (k * k) = (Real.sqrt n ^ 2 / Real.sqrt k ^ 2) ^ (k * k) := by rw [← q3, ← q4]
  have e2 : ((2 : ℝ) * Real.pi) ^ (m * m) = (Real.sqrt 2 ^ 2 * Real.sqrt Real.pi ^ 2) ^ (m * m) := by rw [← q1, ← q2]
  have e3 : (2 : ℝ) ^ (k * k) = (Real.sqrt 2 ^ 2) ^ (k * k) := by rw [← q2]
  have e4 : (k : ℝ) ^ m = (Real.sqrt k ^ 2) ^ m := by rw [← q3]
  have e5 : (Real.sqrt (hh k) * k / Real.sqrt m) ^ (m * m) =
      (Real.sqrt (hh k) * Real.sqrt k ^ 2 / Real.sqrt m) ^ (m * m) := by rw [← q3]
  rw [e1, e2, e3, e4, e5, kk]
  generalize Real.sqrt Real.pi = x1 at *
  generalize Real.sqrt 2 = x2 at *
  generalize Real.sqrt k = x3 at *
  generalize Real.sqrt n = x4 at *
  generalize Real.sqrt (hh k) = x5 at *
  generalize Real.sqrt m = x6 at *
  clear e1 e2 e3 e4 e5 q1 q2 q3 q4 p1 p2 p3 p4 G T
  have t1 : ∀ x : ℝ, 0 < x → x ^ (m * m) ≠ 0 := fun x hx => (pow_pos hx _).ne'
  have t2 : ∀ x : ℝ, 0 < x → x ^ m ≠ 0 := fun x hx => (pow_pos hx _).ne'
  have hr : ∀ x : ℝ, (x ^ 2) ^ (m * m) = x ^ (m * m) * x ^ (m * m) := fun x => by ring
  have hr2 : ∀ x : ℝ, (x ^ 2) ^ m = x ^ m * x ^ m := fun x => by ring
  have hr3 : ∀ x : ℝ, x ^ (2 * m) = x ^ m * x ^ m := fun x => by ring
  have hr4 : ∀ x : ℝ, (x ^ 2) ^ (2 * m) = x ^ m * x ^ m * (x ^ m * x ^ m) := fun x => by ring
  simp only [div_pow, mul_pow, pow_add, pow_one, hr, hr2, hr3, hr4]
  have a1 := t1 x1 s1
  have a2 := t1 x2 s2
  have a3 := t1 x3 s3
  have a4 := t1 x4 s4
  have a5 := t1 x5 s5
  have a6 := t1 x6 s6
  have b1 := t2 x1 s1
  have b2 := t2 x2 s2
  have b3 := t2 x3 s3
  have b4 := t2 x4 s4
  generalize x1 ^ (m * m) = X1 at *
  generalize x2 ^ (m * m) = X2 at *
  generalize x3 ^ (m * m) = X3 at *
  generalize x4 ^ (m * m) = X4 at *
  generalize x5 ^ (m * m) = X5 at *
  generalize x6 ^ (m * m) = X6 at *
  generalize x1 ^ m = Y1 at *
  generalize x2 ^ m = Y2 at *
  generalize x3 ^ m = Y3 at *
  generalize x4 ^ m = Y4 at *
  field_simp

/-! ## Numerical estimates in the regime -/

lemma phi0_ge (R : Regime (2 * n) (m + 1) a) (hn : 0 < n) : Real.exp (-(804 * a ^ 3)) ≤ phi0 n m := by
  have a0 := R.a0
  have big := R.big
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have m2 : 2 ≤ m := by have := R.k3; omega
  have mR : (2 : ℝ) ≤ m := by exact_mod_cast m2
  have π3 := Real.pi_gt_three
  have π4 := Real.pi_le_four
  have ka : (m : ℝ) ≤ 2 * a := by have := R.ka; push_cast at this; linarith
  have na : (n : ℝ) ≤ a ^ 200 := by
    rw [← R.eqN]; push_cast; linarith
  have base : Real.exp (-(201 * a)) ≤ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi * m / n) := by
    have h1 : (n : ℝ)⁻¹ ≤ Real.sqrt (Real.pi * m / n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (n : ℝ) ^ 2 ≤ n ^ 2 * (Real.pi * m) := le_mul_of_one_le_right (by positivity) (by nlinarith)
      nlinarith
    have h2 : (a ^ 200)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ (by linarith) na
    have h3 : a⁻¹ ≤ (2 * Real.pi)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have h4 := mul_le_mul h3 (h2.trans h1) (by positivity) (by positivity)
    refine le_trans ?_ h4
    rw [Real.exp_neg, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have h5 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h6 := pow_le_pow_left₀ a0.le h5 201
    rw [← Real.exp_nat_mul] at h6
    rw [← pow_succ']
    exact_mod_cast h6
  have p := pow_le_pow_left₀ (Real.exp_nonneg _) base (m * m)
  rw [← Real.exp_nat_mul, mul_pow, inv_pow] at p
  have q : Real.exp (-(804 * a ^ 3)) ≤ Real.exp (((m * m : ℕ) : ℝ) * -(201 * a)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : (m : ℝ) * m ≤ 2 * a * (2 * a) := mul_le_mul ka ka (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 201 * a by positivity)
    push_cast
    nlinarith
  refine (q.trans p).trans ?_
  unfold phi0
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))

lemma pow20 (R : Regime N k a) : 804 * a ^ 3 + 20 ≤ 1 / 4 * a ^ 20 := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have h3 : (4000 : ℝ) ≤ a ^ 17 := le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
  have h4 : 4000 * a ^ 3 ≤ a ^ 20 := by
    have := mul_le_mul_of_nonneg_right h3 (pow_nonneg a0.le 3)
    rwa [← pow_add] at this
  have h5 : (1 : ℝ) ≤ a ^ 3 := one_le_pow₀ a1
  linarith

lemma exp_small (R : Regime (2 * n) (m + 1) a) (hn : 0 < n) :
    Real.exp (-(3 / 2 * a ^ 20)) ≤ phi0 n m * Real.exp (-(5 / 4 * a ^ 20) - 20) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (phi0_ge R hn) (Real.exp_nonneg _))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := pow20 R
  linarith

lemma exp321 (R : Regime N k a) : Real.exp (321 / a) ≤ 3 := by
  have h : 321 / a ≤ 1 := by
    rw [div_le_one R.a0]; exact le_trans (by norm_num) R.big
  exact (Real.exp_le_exp.2 h).trans (by linarith [Real.exp_one_lt_d9])

/-! ## The angular mean in the regime -/

lemma lam_num (R : Regime (2 * n) (m + 1) a) : 0 < lamA m (rho a) (rho a) ∧
    (lamA m (rho a) (rho a))⁻¹ ≤ Real.exp (2 * (20 * a * rho a)) := by
  have a0 := R.a0
  have ρ0 := R.rho0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have ka : (m : ℝ) + 1 ≤ 2 * a := by have := R.ka; push_cast at this; linarith
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have aρ : a * rho a ≤ 1 / 1000 := by
    have h1 : rho a * (1000 * a) ≤ 1 := by
      unfold rho
      rw [inv_mul_le_iff₀ (pow_pos a0 _), mul_one]
      have h3 : (1000 : ℝ) ≤ a ^ 79 := le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
      have h4 := mul_le_mul_of_nonneg_right h3 a0.le
      rwa [← pow_succ] at h4
    linarith
  have h1 : 2 * (m : ℝ) * rho a ≤ 4 * (a * rho a) := by nlinarith
  have h1' : 0 ≤ 2 * (m : ℝ) * rho a := by positivity
  have h2 : (2 * (m : ℝ) * rho a) ^ 2 ≤ 4 * (a * rho a) := by
    rw [pow_two]
    exact (mul_le_of_le_one_left h1' (by linarith)).trans h1
  have h3 : 8 * ((m : ℝ) + 1) * rho a ≤ 16 * (a * rho a) := by nlinarith
  have lo : 1 - 20 * a * rho a ≤ lamA m (rho a) (rho a) := by unfold lamA; linarith
  set μ := 20 * a * rho a with hμ
  have μ0 : 0 ≤ μ := by positivity
  have μ1 : μ ≤ 1 / 2 := by rw [hμ]; linarith
  have pos : 0 < 1 - μ := by linarith
  refine ⟨lt_of_lt_of_le pos lo, ?_⟩
  refine (inv_anti₀ pos lo).trans ?_
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ pos]
  nlinarith

lemma Wtab_near (R : Regime (2 * n) (m + 1) a) (hn : 0 < n) {y : Mat (m + 1)} (hy : ∀ p, |y p - 1| ≤ rho a) :
    Wtab (n := n) (fun _ _ => True) y ≤
      (phi0 n m * Real.exp (1 / a) + Real.exp (-(3 / 2 * a ^ 20))) * per y ^ (2 * n) := by
  have a0 := R.a0
  have ρ0 := R.rho0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have nR : (0 : ℝ) < n := by exact_mod_cast hn
  have m2 : 2 ≤ m := by have := R.k3; omega
  have mR : (2 : ℝ) ≤ m := by exact_mod_cast m2
  have ka : (m : ℝ) + 1 ≤ 2 * a := by have := R.ka; push_cast at this; linarith
  have π0 := Real.pi_pos
  obtain ⟨l0, l1⟩ := lam_num R
  have sm := R.small
  push_cast at sm
  have h1 : ((m : ℝ) + 1) * rho a ≤ 1 / 4 := by
    have h : (m : ℝ) + 1 ≤ (m + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_right h ρ0.le
    linarith
  have th := theta_le (n := n) (m := m) (by omega) hn (x := y) (ρ := rho a) (r := rho a) ρ0.le
    (by push_cast; exact h1) hy ρ0.le (by nlinarith) l0
  have an := angular (n := n) (m := m) y
  have P0 : (0 : ℝ) < (2 * Real.pi) ^ (m * m) := by positivity
  have W : Wtab (n := n) (fun _ _ => True) y = ((2 * Real.pi) ^ (m * m))⁻¹ * ∫ θ, ‖Ec y θ‖ ^ (2 * n) ∂cubeM m := by
    rw [an, ← mul_assoc, inv_mul_cancel₀ P0.ne', one_mul]
  rw [W]
  refine (mul_le_mul_of_nonneg_left th (inv_nonneg.2 P0.le)).trans ?_
  have py : 0 ≤ per y ^ (2 * n) := by rw [pow_mul]; positivity
  rw [mul_left_comm, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ py
  rw [mul_add]
  refine add_le_add ?_ ?_
  · -- the Gaussian part
    have e : Real.pi / (n * lamA m (rho a) (rho a) / m) =
        Real.pi * m / n * (lamA m (rho a) (rho a))⁻¹ := by field_simp
    have s : Real.sqrt (lamA m (rho a) (rho a))⁻¹ ≤ Real.exp (2 * (20 * a * rho a)) := by
      have ge1 : (1 : ℝ) ≤ Real.exp (2 * (20 * a * rho a)) := Real.one_le_exp (by positivity)
      rw [Real.sqrt_le_left (by positivity)]
      refine l1.trans ?_
      rw [pow_two]
      exact le_mul_of_one_le_left (Real.exp_nonneg _) ge1
    have s' := pow_le_pow_left₀ (Real.sqrt_nonneg _) s (m * m)
    rw [← Real.exp_nat_mul] at s'
    have ex : ((m * m : ℕ) : ℝ) * (2 * (20 * a * rho a)) ≤ 1 / a := by
      have h2 : (m : ℝ) * m ≤ 2 * a * (2 * a) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have h3 : rho a * (160 * a ^ 4) ≤ 1 := by
        unfold rho
        rw [inv_mul_le_iff₀ (pow_pos a0 _), mul_one]
        have h3 : (160 : ℝ) ≤ a ^ 76 := le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
        have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg a0.le 4)
        rwa [← pow_add] at h4
      rw [le_div_iff₀ a0]
      push_cast
      have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * (20 * a * rho a) * a by positivity)
      calc (m : ℝ) * m * (2 * (20 * a * rho a)) * a = (m : ℝ) * m * (2 * (20 * a * rho a) * a) := by ring
        _ ≤ 2 * a * (2 * a) * (2 * (20 * a * rho a) * a) := h4
        _ = rho a * (160 * a ^ 4) := by ring
        _ ≤ 1 := h3
    have s'' := s'.trans (Real.exp_le_exp.2 ex)
    rw [e, Real.sqrt_mul (by positivity), mul_pow (Real.sqrt _) (Real.sqrt _)]
    unfold phi0
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s'' (by positivity))
      (by positivity)) (by positivity)
  · rw [← mul_assoc, inv_mul_cancel₀ P0.ne', one_mul]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hN : (n : ℝ) = a ^ 200 / 2 := by
      have := R.eqN; push_cast at this; linarith
    have e : (n : ℝ) * rho a ^ 2 = a ^ 40 / 2 := by
      rw [hN]; unfold rho; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h2 : ((m : ℝ) + 1) ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (by positivity) ka 2
    have h3 : (360 : ℝ) ≤ a ^ 18 := le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
    have h4 : 360 * a ^ 22 ≤ a ^ 40 := by
      have := mul_le_mul_of_nonneg_right h3 (pow_nonneg a0.le 22)
      rwa [← pow_add] at this
    calc 3 / 2 * a ^ 20 * (30 * ((m : ℝ) + 1) ^ 2) ≤ 3 / 2 * a ^ 20 * (30 * (2 * a) ^ 2) := by gcongr
      _ = 360 * a ^ 22 / 2 := by ring
      _ ≤ a ^ 40 / 2 := by linarith

/-! ## The regime along `n` -/

/-- `(2n)^(1/200)`. -/
def aN (n : ℕ) : ℝ := ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200)
/-- `n^(1/200)`. -/
def aH (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 200)

lemma tendsto_aH : Tendsto aH atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 200)).comp tendsto_natCast_atTop_atTop

lemma aH_le_aN (n : ℕ) : aH n ≤ aN n :=
  Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (by norm_num)

lemma tendsto_aN : Tendsto aN atTop atTop := tendsto_atTop_mono aH_le_aN tendsto_aH

lemma rpow_pow (M r : ℕ) : ((M : ℝ) ^ ((1 : ℝ) / 200)) ^ r = (M : ℝ) ^ ((r : ℝ) / 200) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

lemma regimeH : ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n → Regime n k (aH n) := by
  filter_upwards [tendsto_aH.eventually_ge_atTop 100000] with n hn k k3 kb
  refine ⟨hn, ?_, k3, ?_⟩
  · unfold aH; rw [rpow_pow]; norm_num
  · have h1 : (bsize n : ℝ) ≤ aH n := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 : (k : ℝ) ≤ ((2 * bsize n : ℕ) : ℝ) := by exact_mod_cast kb
    push_cast at h2
    linarith

lemma regimeN : ∀ᶠ n in atTop, ∀ k, 3 ≤ k → k ≤ 2 * bsize n → Regime (2 * n) k (aN n) := by
  filter_upwards [regimeH] with n R k k3 kb
  have R' := R k k3 kb
  have l := aH_le_aN n
  refine ⟨R'.big.trans l, ?_, k3, R'.ka.trans (by linarith)⟩
  unfold aN; rw [rpow_pow]; norm_num

/-! ## The two theorems -/

theorem gaussUpper : GaussUpper := by
  intro ε hε
  have t2 : Tendsto (fun x : ℝ => Real.exp (322 / x) + Real.exp (-(x ^ 20))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => 322 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 := (Real.continuous_exp.tendsto _).comp h1
    have h3 : Tendsto (fun x : ℝ => x ^ 20) atTop atTop := tendsto_pow_atTop (by norm_num)
    have h4 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h3
    simpa using h2.add h4
  filter_upwards [regimeN, (t2.comp tendsto_aN).eventually_le_const (show 1 < 1 + ε by linarith),
    eventually_gt_atTop 0] with n R hi hn k k3 kb
  have R' := R k k3 kb
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Function.comp] at hi
  have G0 := OneFactorizations.GaussEstimate.Gc_pos R'
  set a := aN n
  have φ0 : 0 < phi0 n m := lt_of_lt_of_le (Real.exp_pos _) (phi0_ge R' hn)
  have B0 : 0 ≤ phi0 n m * Real.exp (1 / a) + Real.exp (-(3 / 2 * a ^ 20)) := by positivity
  have M := master R' (fun _ _ => True) B0 fun y _ hy => Wtab_near R' hn hy
  have S := sum_gaussW_eq (n := n) (k := m + 1) hn (by omega) fun _ _ => True
  simp only [if_true] at S
  have K0 : 0 ≤ Kc n (m + 1) := by unfold Kc; positivity
  have small := exp_small R' hn
  have x3 := exp321 R'
  have key : (phi0 n m * Real.exp (1 / a) + Real.exp (-(3 / 2 * a ^ 20))) * Real.exp (321 / a) +
      Real.exp (-(3 / 2 * a ^ 20)) ≤ phi0 n m * (1 + ε) := by
    have e1 : Real.exp (1 / a) * Real.exp (321 / a) = Real.exp (322 / a) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(3 / 2 * a ^ 20)) * Real.exp (321 / a) + Real.exp (-(3 / 2 * a ^ 20)) ≤
        phi0 n m * Real.exp (-(a ^ 20)) := by
      have h1 : Real.exp (-(3 / 2 * a ^ 20)) * Real.exp (321 / a) ≤ Real.exp (-(3 / 2 * a ^ 20)) * 3 :=
        mul_le_mul_of_nonneg_left x3 (Real.exp_nonneg _)
      have h2 : 4 * Real.exp (-(5 / 4 * a ^ 20) - 20) ≤ Real.exp (-(a ^ 20)) := by
        have h3 : (4 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
        refine (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : 0 ≤ a ^ 20 := by positivity
        linarith
      have h4 := mul_le_mul_of_nonneg_left h2 φ0.le
      linarith
    calc _ = phi0 n m * (Real.exp (1 / a) * Real.exp (321 / a)) +
          (Real.exp (-(3 / 2 * a ^ 20)) * Real.exp (321 / a) + Real.exp (-(3 / 2 * a ^ 20))) := by ring
      _ ≤ phi0 n m * Real.exp (322 / a) + phi0 n m * Real.exp (-(a ^ 20)) := by rw [e1]; linarith
      _ = phi0 n m * (Real.exp (322 / a) + Real.exp (-(a ^ 20))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi φ0.le
  have fin := mul_le_mul_of_nonneg_left (M.trans (mul_le_mul_of_nonneg_left key G0.le)) K0
  unfold Ik
  rw [S, ← const_eq (by have := R'.k3; omega) hn]
  refine fin.trans_eq ?_
  ring

/-- The polynomial of the atypical pairs. -/
lemma Wtab_atyp (R : Regime n k a') (hC : (n : ℝ) ^ (-(1 / 10 : ℝ)) = (a' ^ 20)⁻¹) {y : Mat k}
    (y0 : ∀ p, 0 ≤ y p) (hy : ∀ p, |y p - 1| ≤ rho a') :
    Wtab (n := n) (fun π ρ => Atypical 1 π ∨ Atypical 1 ρ) y ≤
      8 * (k : ℝ) ^ 4 * Real.exp (-(a' ^ 150)) * per y ^ (2 * n) := by
  have A := Aex_near R hy hC
  have p0 : 0 ≤ per y := sum_nonneg fun σ _ => prod_nonneg fun i _ => y0 _
  have t0 : ∀ π : Fin n → Perm (Fin k), 0 ≤ ∏ v, tp y (π v) := fun π =>
    prod_nonneg fun v _ => prod_nonneg fun i _ => y0 _
  have ex : Aex 1 n k y = ∑ π : Fin n → Perm (Fin k), if Atypical 1 π then ∏ v, tp y (π v) else 0 := by
    unfold Aex
    rw [sum_filter]
    rfl
  have pp : ∑ π : Fin n → Perm (Fin k), ∏ v, tp y (π v) = per y ^ n :=
    (OneFactorizations.GaussEstimate.per_pow y n).symm
  have le : Wtab (n := n) (fun π ρ => Atypical 1 π ∨ Atypical 1 ρ) y ≤ 2 * (Aex 1 n k y * per y ^ n) := by
    have : ∀ π ρ : Fin n → Perm (Fin k), (if (Atypical 1 π ∨ Atypical 1 ρ) ∧ Same π ρ then mono y π ρ else 0) ≤
        (if Atypical 1 π then ∏ v, tp y (π v) else 0) * ∏ v, tp y (ρ v) +
          (∏ v, tp y (π v)) * (if Atypical 1 ρ then ∏ v, tp y (ρ v) else 0) := by
      intro π ρ
      rw [mono_eq]
      have h := mul_nonneg (t0 π) (t0 ρ)
      by_cases h1 : Atypical 1 π <;> by_cases h2 : Atypical 1 ρ <;> by_cases h3 : Same π ρ <;>
        simp [h1, h2, h3, h]
    have e : Wtab (n := n) (fun π ρ => Atypical 1 π ∨ Atypical 1 ρ) y = ∑ π : Fin n → Perm (Fin k),
        ∑ ρ : Fin n → Perm (Fin k), if (Atypical 1 π ∨ Atypical 1 ρ) ∧ Same π ρ then mono y π ρ else 0 := by
      unfold Wtab
      exact sum_congr rfl fun π _ => sum_congr rfl fun ρ _ => by congr
    rw [e]
    refine (sum_le_sum fun π _ => sum_le_sum fun ρ _ => this π ρ).trans_eq ?_
    simp only [sum_add_distrib]
    rw [← sum_mul_sum, ← sum_mul_sum, ← ex, pp]
    ring
  refine le.trans ?_
  have := mul_le_mul_of_nonneg_right A (pow_nonneg p0 n)
  refine (mul_le_mul_of_nonneg_left this two_pos.le).trans_eq ?_
  rw [two_mul n, pow_add]
  ring

theorem gaussTail : GaussTail := by
  refine ⟨1, ?_⟩
  filter_upwards [regimeN, regimeH, eventually_gt_atTop 0] with n R R2 hn k k3 kb
  have R' := R k k3 kb
  have Q := R2 k k3 kb
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have G0 := OneFactorizations.GaussEstimate.Gc_pos R'
  have h20 : aH n ^ 20 = (n : ℝ) ^ (1 / 10 : ℝ) := by unfold aH; rw [rpow_pow]; norm_num
  have hC : (n : ℝ) ^ (-(1 / 10 : ℝ)) = (aH n ^ 20)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), h20]
  have le1 : aH n ≤ aN n := aH_le_aN n
  have a0 := R'.a0
  have b0 := Q.a0
  have le2 : aN n ≤ 2 * aH n := by
    have h1 : aN n ^ 200 ≤ (2 * aH n) ^ 200 := by
      rw [← R'.eqN, mul_pow, ← Q.eqN]
      push_cast
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by norm_num)) (Nat.cast_nonneg _)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  rw [← h20]
  set a := aN n
  set b := aH n
  have ρle : rho a ≤ rho b := by
    unfold rho
    exact inv_anti₀ (pow_pos b0 _) (pow_le_pow_left₀ b0.le le1 _)
  set B := 8 * ((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(b ^ 150)) with hB
  have B0 : 0 ≤ B := by positivity
  have M := master R' (fun π ρ : Fin n → Perm (Fin (m + 1)) => Atypical 1 π ∨ Atypical 1 ρ) B0
    fun y y0 hy => Wtab_atyp Q hC y0 fun p => (hy p).trans ρle
  have S := sum_gaussW_eq (n := n) (k := m + 1) hn (by omega)
    fun π ρ : Fin n → Perm (Fin (m + 1)) => Atypical 1 π ∨ Atypical 1 ρ
  have φ0 : 0 < phi0 n m := lt_of_lt_of_le (Real.exp_pos _) (phi0_ge R' hn)
  have K0 : 0 ≤ Kc n (m + 1) := by unfold Kc; positivity
  have b1 : (1 : ℝ) ≤ b := le_trans (by norm_num) Q.big
  have key : B * Real.exp (321 / a) + Real.exp (-(3 / 2 * a ^ 20)) ≤ phi0 n m * Real.exp (-(b ^ 20)) := by
    have half : ∀ x : ℝ, x ≤ phi0 n m * Real.exp (-(b ^ 20) - 20) → 2 * x ≤ phi0 n m * Real.exp (-(b ^ 20)) := by
      intro x hx
      have h3 : (2 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
      have h4 : 2 * Real.exp (-(b ^ 20) - 20) ≤ Real.exp (-(b ^ 20)) := by
        refine (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)).trans_eq ?_
        rw [← Real.exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h4 φ0.le
      linarith
    have c1 : Real.exp (-(3 / 2 * a ^ 20)) ≤ phi0 n m * Real.exp (-(b ^ 20) - 20) := by
      refine (exp_small R' hn).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) φ0.le)
      have h1 : b ^ 20 ≤ a ^ 20 := pow_le_pow_left₀ b0.le le1 _
      have h2 : 0 ≤ a ^ 20 := by positivity
      linarith
    have c2 : B * Real.exp (321 / a) ≤ phi0 n m * Real.exp (-(b ^ 20) - 20) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (phi0_ge R' hn) (Real.exp_nonneg _))
      have h1 : 8 * ((m + 1 : ℕ) : ℝ) ^ 4 ≤ Real.exp (5 * b) := by
        have h2 := pow_le_pow_left₀ (Nat.cast_nonneg (m + 1)) Q.ka 4
        have h3 : (128 : ℝ) ≤ b := le_trans (by norm_num) Q.big
        have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg b0.le 4)
        have h5 : b ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
        have h6 := pow_le_pow_left₀ b0.le h5 5
        rw [← Real.exp_nat_mul] at h6
        push_cast at h6
        calc 8 * ((m + 1 : ℕ) : ℝ) ^ 4 ≤ 8 * (2 * b) ^ 4 := by linarith
          _ = 128 * b ^ 4 := by ring
          _ ≤ b * b ^ 4 := h4
          _ = b ^ 5 := by ring
          _ ≤ _ := h6
      have h2 : Real.exp (321 / a) ≤ Real.exp 1 := by
        refine Real.exp_le_exp.2 ?_
        rw [div_le_one a0]; exact le_trans (by norm_num) R'.big
      have h3 : B * Real.exp (321 / a) ≤ Real.exp (5 * b) * Real.exp (-(b ^ 150)) * Real.exp 1 := by
        rw [hB]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)) h2 (Real.exp_nonneg _) (by positivity)
      refine h3.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 : a ^ 3 ≤ 8 * b ^ 3 := by
        have := pow_le_pow_left₀ a0.le le2 3
        rw [mul_pow] at this
        linarith
      have h5 : (10000 : ℝ) ≤ b ^ 130 := le_trans (le_trans (by norm_num) Q.big) (le_self_pow₀ b1 (by norm_num))
      have h6 : 10000 * b ^ 20 ≤ b ^ 150 := by
        have := mul_le_mul_of_nonneg_right h5 (pow_nonneg b0.le 20)
        rwa [← pow_add] at this
      have h7 : b ^ 3 ≤ b ^ 20 := pow_le_pow_right₀ b1 (by norm_num)
      have h8 : b ≤ b ^ 20 := le_self_pow₀ b1 (by norm_num)
      have h9 : 1 ≤ b ^ 20 := one_le_pow₀ b1
      linarith
    have := half _ c1
    have := half _ c2
    linarith
  have fin := mul_le_mul_of_nonneg_left (M.trans (mul_le_mul_of_nonneg_left key G0.le)) K0
  rw [← const_eq (by have := R'.k3; omega) hn]
  refine le_trans (le_of_eq ?_) (fin.trans_eq ?_)
  · rw [← S]
    exact sum_congr rfl fun π _ => sum_congr rfl fun ρ _ => by congr
  · ring

end

end LatinSeq.Gauss
