module

public import Variance.Steps

@[expose] public section

/-!
# The estimates for one `n`

`ε₂ < c` is the exponent of `λ = n^(-ε₂)`, `T₀ = n^(1/2 + ε₂/2)`, `η ≤ ε₂/8`, `κ = ε₂ - 2η`.
-/

namespace Variance.BlockUI

open Finset Equiv Intercalates Filter
open Intercalates.Assembly (EU rounds)
open Schedules (Kern)
open scoped Topology

variable {n : ℕ}

theorem EU_mono {f g : (Fin n → Perm (Fin n)) → ℝ} (h : ∀ F, f F ≤ g F) : EU n f ≤ EU n g := by
  unfold EU
  rw [smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun F _ => h F) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem EU_add (f g : (Fin n → Perm (Fin n)) → ℝ) : EU n (fun F => f F + g F) = EU n f + EU n g := by
  unfold EU; rw [sum_add_distrib, smul_add]

theorem EU_mul (c : ℝ) (f : (Fin n → Perm (Fin n)) → ℝ) : EU n (fun F => c * f F) = c * EU n f := by
  unfold EU; rw [← mul_sum, smul_eq_mul, smul_eq_mul]; ring

theorem exp_sub_one_le {t : ℝ} (t0 : 0 ≤ t) : Real.exp t - 1 ≤ 2 * t + if 1 < t then Real.exp t else 0 := by
  split_ifs with h
  · linarith
  · have k := (abs_le.1 (Real.abs_exp_sub_one_le (x := t) (by rw [abs_of_nonneg t0]; exact not_lt.1 h))).2
    rw [abs_of_nonneg t0] at k
    linarith

/-- The integer levels. -/
theorem level_le {z lam T0 : ℝ} (lam0 : 0 < lam) (hT : T0 ≤ n) :
    (if 1 < lam * z ^ 2 ∧ |z| ≤ T0 then Real.exp (lam * z ^ 2) else 0) ≤
      ∑ j ∈ range (n + 1), if 1 < lam * ((j : ℝ) + 1) ^ 2 ∧ (j : ℝ) ≤ T0 then
        Real.exp (lam * ((j : ℝ) + 1) ^ 2) * (if (j : ℝ) ≤ |z| then 1 else 0) else 0 := by
  have nn : ∀ j ∈ range (n + 1), (0 : ℝ) ≤ if 1 < lam * ((j : ℝ) + 1) ^ 2 ∧ (j : ℝ) ≤ T0 then
      Real.exp (lam * ((j : ℝ) + 1) ^ 2) * (if (j : ℝ) ≤ |z| then 1 else 0) else 0 := by
    intro j _
    split_ifs <;> positivity
  split_ifs with h
  swap
  · exact sum_nonneg nn
  obtain ⟨h1, h2⟩ := h
  set j := ⌊|z|⌋₊ with hj
  have j1 : (j : ℝ) ≤ |z| := Nat.floor_le (abs_nonneg _)
  have j2 : |z| < j + 1 := Nat.lt_floor_add_one _
  have sq : z ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) j2.le 2
  have le : lam * z ^ 2 ≤ lam * ((j : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left sq lam0.le
  have mem : j ∈ range (n + 1) := by
    rw [mem_range, Nat.lt_succ_iff]
    exact_mod_cast j1.trans (h2.trans hT)
  refine le_trans ?_ (single_le_sum nn mem)
  rw [if_pos ⟨h1.trans_le le, j1.trans h2⟩, if_pos j1, mul_one]
  exact Real.exp_le_exp.2 le

/-- The numbers which are used, for one `n`. -/
structure Num (n : ℕ) (e2 η c C : ℝ) : Prop where
  n1 : 3 ≤ n
  e2a : 0 < e2
  e2b : e2 ≤ 1 / 2
  ηa : 0 < η
  ηb : η ≤ e2 / 8
  c0 : 0 < c
  C1 : 1 ≤ C
  h1 : 8 * (n : ℝ) ^ (-e2) ≤ c * (n : ℝ) ^ (-(2 * η))
  h2 : 8 * (n : ℝ) ^ (-(e2 / 3)) ≤ c
  h3 : 2 * C + 2 ≤ (n : ℝ) ^ (e2 / 2)

section One

variable {e2 η c C : ℝ}

/-- One level. -/
theorem one_level (N : Num n e2 η c C) {j : ℕ} (hj : 1 < (n : ℝ) ^ (-e2) * ((j : ℝ) + 1) ^ 2)
    (hT : (j : ℝ) ≤ (n : ℝ) ^ (1 / 2 + e2 / 2)) : C ≤ j ∧
    Real.exp ((n : ℝ) ^ (-e2) * ((j : ℝ) + 1) ^ 2) *
      (C * Real.exp (-(c * ((j : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * η))))) + C * Real.exp (-(c * ((j : ℝ) * n) ^ (2 / 3 : ℝ)))) ≤
      2 * C * Real.exp (-(c / 8 * (n : ℝ) ^ (e2 - 2 * η))) := by
  obtain ⟨n1, e2a, e2b, ηa, ηb, c0, C1, h1, h2, h3⟩ := N
  have nR : (3 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) < n := by linarith
  have nn1 : (1 : ℝ) ≤ n := by linarith
  set lam : ℝ := (n : ℝ) ^ (-e2) with hlam
  have lam0 : 0 < lam := Real.rpow_pos_of_pos n0 _
  have inv : lam * (n : ℝ) ^ e2 = 1 := by rw [hlam, ← Real.rpow_add n0]; simp
  set r : ℝ := (n : ℝ) ^ (e2 / 2) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos n0 _
  have rr : r ^ 2 = (n : ℝ) ^ e2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; push_cast; ring
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have big : r < (j : ℝ) + 1 := by
    have : r ^ 2 < ((j : ℝ) + 1) ^ 2 := by
      rw [rr]
      have := mul_lt_mul_of_pos_right hj (show 0 < (n : ℝ) ^ e2 from Real.rpow_pos_of_pos n0 _)
      have e : lam * ((j : ℝ) + 1) ^ 2 * (n : ℝ) ^ e2 = ((j : ℝ) + 1) ^ 2 := by
        calc _ = (lam * (n : ℝ) ^ e2) * ((j : ℝ) + 1) ^ 2 := by ring
          _ = _ := by rw [inv, one_mul]
      rwa [one_mul, e] at this
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) this
  have jr : r / 2 ≤ j := by linarith
  have jC : C ≤ j := by linarith
  have j1 : (1 : ℝ) ≤ j := C1.trans jC
  refine ⟨jC, ?_⟩
  have four : lam * ((j : ℝ) + 1) ^ 2 ≤ 4 * (lam * (j : ℝ) ^ 2) := by
    have : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this lam0.le
    linarith
  set κ : ℝ := e2 - 2 * η with hκ
  have κ0 : 0 < κ := by rw [hκ]; linarith
  -- the Gaussian exponent
  have E1 : lam * ((j : ℝ) + 1) ^ 2 - c * ((j : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * η))) ≤ -(c / 8 * (n : ℝ) ^ κ) := by
    set g : ℝ := (n : ℝ) ^ (-(2 * η)) with hg
    have g0 : 0 < g := Real.rpow_pos_of_pos n0 _
    have a := mul_le_mul_of_nonneg_right h1 (sq_nonneg (j : ℝ))
    have b : (n : ℝ) ^ κ / 4 ≤ (j : ℝ) ^ 2 * g := by
      have e : (n : ℝ) ^ κ = r ^ 2 * g := by rw [rr, hg, ← Real.rpow_add n0]; congr 1
      rw [e]
      have s := pow_le_pow_left₀ (by positivity) jr 2
      have := mul_le_mul_of_nonneg_right s g0.le
      linarith [show (r / 2) ^ 2 * g = r ^ 2 * g / 4 by ring]
    have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ c / 2 by linarith)
    linarith
  -- the other exponent
  have E2 : lam * ((j : ℝ) + 1) ^ 2 - c * ((j : ℝ) * n) ^ (2 / 3 : ℝ) ≤ -(c / 8 * (n : ℝ) ^ κ) := by
    set J : ℝ := (j : ℝ) ^ (2 / 3 : ℝ) with hJ
    have J1 : 1 ≤ J := Real.one_le_rpow j1 (by norm_num)
    have J3 : (j : ℝ) ^ 2 = J ^ 2 * J := by
      rw [← pow_succ, hJ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul j0]; norm_num
    have J2 : J ^ 2 ≤ (n : ℝ) ^ (2 / 3 + 2 * e2 / 3) := by
      have h := Real.rpow_le_rpow j0 hT (show (0 : ℝ) ≤ 4 / 3 by norm_num)
      have e : J ^ 2 = (j : ℝ) ^ (4 / 3 : ℝ) := by
        rw [hJ, ← Real.rpow_natCast, ← Real.rpow_mul j0]; norm_num
      rw [e]
      refine h.trans (le_of_eq ?_)
      rw [← Real.rpow_mul n0.le]; congr 1; ring
    have m : ((j : ℝ) * n) ^ (2 / 3 : ℝ) = J * (n : ℝ) ^ (2 / 3 : ℝ) := Real.mul_rpow j0 n0.le
    set q : ℝ := (n : ℝ) ^ (2 / 3 : ℝ) with hq
    have q0 : 0 < q := Real.rpow_pos_of_pos n0 _
    have lj : 8 * (lam * J ^ 2) ≤ c * q := by
      have a : lam * J ^ 2 ≤ (n : ℝ) ^ (-(e2 / 3)) * q := by
        refine (mul_le_mul_of_nonneg_left J2 lam0.le).trans (le_of_eq ?_)
        rw [hlam, hq, ← Real.rpow_add n0, ← Real.rpow_add n0]; congr 1; ring
      have b := mul_le_mul_of_nonneg_right h2 q0.le
      linarith
    have lj' := mul_le_mul_of_nonneg_right lj (show 0 ≤ J by linarith)
    have kq : (n : ℝ) ^ κ ≤ q := Real.rpow_le_rpow_of_exponent_le nn1 (by rw [hκ]; linarith)
    have qJ : q ≤ J * q := le_mul_of_one_le_left q0.le J1
    have c1 := mul_le_mul_of_nonneg_left (kq.trans qJ) (show 0 ≤ c / 8 by linarith)
    have c2 : 0 ≤ c * (J * q) := by positivity
    rw [m]
    rw [J3] at four
    linarith
  rw [mul_add]
  have t1 : Real.exp (lam * ((j : ℝ) + 1) ^ 2) * (C * Real.exp (-(c * ((j : ℝ) ^ 2 * (n : ℝ) ^ (-(2 * η)))))) ≤
      C * Real.exp (-(c / 8 * (n : ℝ) ^ κ)) := by
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by linarith)
  have t2 : Real.exp (lam * ((j : ℝ) + 1) ^ 2) * (C * Real.exp (-(c * ((j : ℝ) * n) ^ (2 / 3 : ℝ)))) ≤
      C * Real.exp (-(c / 8 * (n : ℝ) ^ κ)) := by
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by linarith)
  linarith

/-- The far tail. -/
theorem far_tail (N : Num n e2 η c C) : C ≤ (n : ℝ) ^ (1 / 2 + e2 / 2) ∧
    C * Real.exp (-(c * (((n : ℝ) ^ (1 / 2 + e2 / 2)) ^ 2 * (n : ℝ) ^ (-(2 * η))))) +
      C * Real.exp (-(c * ((n : ℝ) ^ (1 / 2 + e2 / 2) * n) ^ (2 / 3 : ℝ))) ≤
      2 * C * Real.exp (-(c * (n : ℝ) ^ (1 + e2 / 3))) := by
  obtain ⟨n1, e2a, e2b, ηa, ηb, c0, C1, h1, h2, h3⟩ := N
  have nR : (3 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) < n := by linarith
  have nn1 : (1 : ℝ) ≤ n := by linarith
  constructor
  · have : (n : ℝ) ^ (e2 / 2) ≤ (n : ℝ) ^ (1 / 2 + e2 / 2) := Real.rpow_le_rpow_of_exponent_le nn1 (by linarith)
    linarith
  have a : (n : ℝ) ^ (1 + e2 / 3) ≤ ((n : ℝ) ^ (1 / 2 + e2 / 2)) ^ 2 * (n : ℝ) ^ (-(2 * η)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, ← Real.rpow_add n0]
    exact Real.rpow_le_rpow_of_exponent_le nn1 (by push_cast; linarith)
  have b : (n : ℝ) ^ (1 + e2 / 3) = ((n : ℝ) ^ (1 / 2 + e2 / 2) * n) ^ (2 / 3 : ℝ) := by
    conv_rhs => rw [show (n : ℝ) ^ (1 / 2 + e2 / 2) * n = (n : ℝ) ^ (3 / 2 + e2 / 2) by
      rw [show (3 / 2 + e2 / 2 : ℝ) = (1 / 2 + e2 / 2) + 1 by ring, Real.rpow_add_one n0.ne']]
    rw [← Real.rpow_mul n0.le]; congr 1; ring
  rw [← b]
  have t1 : C * Real.exp (-(c * (((n : ℝ) ^ (1 / 2 + e2 / 2)) ^ 2 * (n : ℝ) ^ (-(2 * η))))) ≤
      C * Real.exp (-(c * (n : ℝ) ^ (1 + e2 / 3))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left a c0.le))) (by linarith)
  linarith

end One

end Variance.BlockUI
