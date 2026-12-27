module

public import HamBip.Const.Mom

/-!
# The degree `j - 1`, and the rigidity

* `Ap.shift`: if `g` is a polynomial in `n / j` up to `O(n⁻²)`, so is `j ↦ g (j - 1)`;
* `Ap_log`: the same for `n log (j / (j - 1))`;
* `rigid`: if moreover `g j = g (n + 2 - j)` for the middle degrees, then `g j - g n = O(n⁻²)` for `n ≤ 2 j`. The limit of the
  symmetry is `Q x = Q (x / (x - 1))`, and a polynomial with this property is constant.
-/

@[expose] public section

namespace HamBip.Const

open Finset Polynomial Filter
open scoped Classical Topology

noncomputable section

variable {r d n : ℕ} {C : ℝ} {g : ℕ → ℝ}

theorem Ap.restrict {r' : ℕ} (h : Ap r d C n g) (hr : r' ≤ r) : Ap r' d C n g := by
  obtain ⟨q, h1, h2, h3⟩ := h
  exact ⟨q, h1, h2, fun j a b => h3 j (a.trans (Nat.mul_le_mul_right j hr)) b⟩

/-! ## The degree `j - 1` -/

/-- The second order remainder of a power. -/
theorem pow_taylor {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 4) (hy0 : 0 ≤ y) (hy : y ≤ 4) (k : ℕ) :
    |y ^ k - x ^ k - k * x ^ (k - 1) * (y - x)| ≤ (k : ℝ) ^ 2 * 4 ^ k * (y - x) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : y ^ (k + 1) - x ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1) * (y - x) =
        k * x ^ (k - 1) * (y - x) ^ 2 + y * (y ^ k - x ^ k - k * x ^ (k - 1) * (y - x)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : x ^ k = x ^ (k - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [Nat.add_sub_cancel, pow_succ, pow_succ, this]; push_cast; ring
    rw [e]
    have h1 : x ^ (k - 1) ≤ 4 ^ k := (pow_le_pow_left₀ hx0 hx _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    have h2 : |(k : ℝ) * x ^ (k - 1) * (y - x) ^ 2| ≤ k * 4 ^ k * (y - x) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    have h3 : |y * (y ^ k - x ^ k - k * x ^ (k - 1) * (y - x))| ≤ 4 * ((k : ℝ) ^ 2 * 4 ^ k * (y - x) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hy0]; exact mul_le_mul hy ih (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    push_cast
    have p : 0 ≤ (4 : ℝ) ^ k * (y - x) ^ 2 := by positivity
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc (k : ℝ) * 4 ^ k * (y - x) ^ 2 + 4 * ((k : ℝ) ^ 2 * 4 ^ k * (y - x) ^ 2) = (k + 4 * (k : ℝ) ^ 2) * (4 ^ k * (y - x) ^ 2) := by ring
      _ ≤ (4 * ((k : ℝ) + 1) ^ 2) * (4 ^ k * (y - x) ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) p
      _ = _ := by ring

/-- `x = n / j`, `x' = n / (j - 1)` for `n ≤ 3 j`. -/
theorem shift_x (hn : 12 ≤ n) {j : ℕ} (h1 : n ≤ 3 * j) (h2 : j ≤ n) : n ≤ 4 * (j - 1) ∧ j - 1 ≤ n ∧
    0 ≤ (n : ℝ) / (j - 1 : ℕ) - (n : ℝ) / j ∧ (n : ℝ) / (j - 1 : ℕ) - (n : ℝ) / j ≤ 12 / n ∧
      |(n : ℝ) / (j - 1 : ℕ) - (n : ℝ) / j - ((n : ℝ) / j) ^ 2 / n| ≤ 36 / (n : ℝ) ^ 2 := by
  have j4 : 4 ≤ j := by omega
  refine ⟨by omega, by omega, ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have ej : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have j4r : (4 : ℝ) ≤ j := by exact_mod_cast j4
  have i0 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have a1 : (n : ℝ) ≤ 3 * j := by exact_mod_cast h1
  have a2 : (n : ℝ) ≤ 4 * ((j : ℝ) - 1) := by rw [← ej]; exact_mod_cast (by omega : n ≤ 4 * (j - 1))
  rw [ej]
  have e1 : (n : ℝ) / (j - 1) - n / j = n / (j * (j - 1)) := by field_simp; ring
  have e2 : (n : ℝ) / (j - 1) - n / j - (n / j) ^ 2 / n = n / (j ^ 2 * (j - 1)) := by field_simp; ring
  refine ⟨by rw [e1]; positivity, ?_, ?_⟩
  · rw [e1, div_le_div_iff₀ (by positivity) n0]
    calc (n : ℝ) * n ≤ (3 * j) * (4 * (j - 1)) := mul_le_mul a1 a2 n0.le (by positivity)
      _ = _ := by ring
  · rw [e2, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    calc (n : ℝ) * (n : ℝ) ^ 2 = n * n * n := by ring
      _ ≤ (3 * j) * (3 * j) * (4 * (j - 1)) := mul_le_mul (mul_le_mul a1 a1 n0.le (by positivity)) a2 n0.le (by positivity)
      _ = _ := by ring

/-- A power of `n / (j - 1)`. -/
theorem Ap_pow (hn : 12 ≤ n) (k : ℕ) : Ap 3 (k + 1) (1 + k + 144 * ((k : ℝ) ^ 2 * 4 ^ k) + 36 * (k * 4 ^ k)) n fun j => ((n : ℝ) / (j - 1 : ℕ)) ^ k := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have p1 : (0 : ℝ) ≤ 144 * ((k : ℝ) ^ 2 * 4 ^ k) := by positivity
  have p2 : (0 : ℝ) ≤ 36 * (k * 4 ^ k : ℝ) := by positivity
  refine ⟨X ^ k + Polynomial.C ((k : ℝ) / n) * X ^ (k + 1), ?_, fun l => ?_, fun j h1 h2 => ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ _))
    rw [natDegree_X_pow]; omega
  · rw [coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
    have h1 : |(if l = k then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |(if l = k + 1 then (k : ℝ) / n else 0)| ≤ k := by
      split_ifs
      · rw [abs_of_nonneg (by positivity)]; exact div_le_self k0 n1
      · rw [abs_zero]; exact k0
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    linarith
  · obtain ⟨a1, a2, b1, b2, b3⟩ := shift_x hn h1 h2
    obtain ⟨_, x1, x2⟩ := range_x (by omega) h1 h2
    obtain ⟨_, y1, y2⟩ := range_x (by omega) a1 a2
    set x := (n : ℝ) / j with hx
    set y := (n : ℝ) / (j - 1 : ℕ) with hy
    have x3 : x ≤ 4 := x2.trans (by norm_num)
    have h := pow_taylor (by linarith : 0 ≤ x) x3 (by linarith : 0 ≤ y) (by exact_mod_cast y2) k
    rw [eval_add, eval_mul, eval_C, eval_pow, eval_pow, eval_X]
    have sq : (y - x) ^ 2 ≤ 144 / (n : ℝ) ^ 2 := by
      calc (y - x) ^ 2 ≤ (12 / n) ^ 2 := pow_le_pow_left₀ b1 b2 2
        _ = _ := by rw [div_pow]; norm_num
    have e : y ^ k - (x ^ k + k / n * x ^ (k + 1)) = (y ^ k - x ^ k - k * x ^ (k - 1) * (y - x)) + k * x ^ (k - 1) * (y - x - x ^ 2 / n) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have q : x ^ (k + 1) = x ^ (k - 1) * x ^ 2 := by rw [← pow_add]; congr 1; omega
        rw [q]; field_simp; ring
    have h3 : |(k : ℝ) * x ^ (k - 1) * (y - x - x ^ 2 / n)| ≤ k * 4 ^ k * (36 / (n : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * x ^ (k - 1))]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ k0) b3 (abs_nonneg _) (by positivity)
      exact (pow_le_pow_left₀ (by linarith) x3 _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (h.trans (mul_le_mul_of_nonneg_left sq (by positivity))) h3).trans ?_)
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith

/-- **The degree `j - 1`.** -/
theorem Ap.shift (hn : 12 ≤ n) (h : Ap 4 d C n g) :
    Ap 3 (d + 1) (C + (1 + d + 144 * ((d : ℝ) ^ 2 * 4 ^ d) + 36 * (d * 4 ^ d)) * ((d + 1 : ℕ) * C)) n fun j => g (j - 1) := by
  have c0 := h.nonneg
  obtain ⟨q, h1, h2, h3⟩ := h
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set Q : ℝ := 1 + d + 144 * ((d : ℝ) ^ 2 * 4 ^ d) + 36 * (d * 4 ^ d) with hQ
  have Q0 : 0 ≤ Q := by positivity
  -- the sum of the powers
  have main : Ap 3 (d + 1) (Q * ((d + 1 : ℕ) * C)) n fun j => ∑ k ∈ range (d + 1), q.coeff k * ((n : ℝ) / (j - 1 : ℕ)) ^ k := by
    refine (Ap.sum (range (d + 1)) (fun k => q.coeff k) (fun k j => ((n : ℝ) / (j - 1 : ℕ)) ^ k) Q0 fun k hk => (Ap_pow hn k).mono ?_ ?_).mono le_rfl ?_
    · have := mem_range.1 hk; omega
    · have kd : (k : ℝ) ≤ d := by exact_mod_cast (by have := mem_range.1 hk; omega : k ≤ d)
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have p : (4 : ℝ) ^ k ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) (by have := mem_range.1 hk; omega)
      rw [hQ]; gcongr
    · refine mul_le_mul_of_nonneg_left ?_ Q0
      refine (sum_le_sum fun k _ => h2 k).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
  -- the error
  have err : Ap 3 0 C n fun j => g (j - 1) - q.eval ((n : ℝ) / (j - 1 : ℕ)) := by
    refine ⟨0, by rw [natDegree_zero], fun k => by rw [coeff_zero, abs_zero]; exact c0, fun j a b => ?_⟩
    obtain ⟨a1, a2, _⟩ := shift_x hn a b
    rw [eval_zero, sub_zero]; exact h3 (j - 1) a1 a2
  refine Ap.congr ((err.add main).mono (max_le (Nat.zero_le _) le_rfl) le_rfl) fun j _ _ => ?_
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h1)]; ring

/-- `n log (j / (j - 1))`. -/
theorem Ap_log (hn : 12 ≤ n) : Ap 3 2 54 n fun j => n * (Real.log j - Real.log (j - 1 : ℕ)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n12 : (12 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨X + Polynomial.C (1 / (2 * n : ℝ)) * X ^ 2, ?_, fun l => ?_, fun j h1 h2 => ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ _))
    rw [natDegree_X]; norm_num
  · rw [coeff_add, coeff_X, coeff_C_mul_X_pow]
    have a1 : |(if 1 = l then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have a2 : |(if l = 2 then 1 / (2 * n : ℝ) else 0)| ≤ 1 := by
      split_ifs
      · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
      · norm_num
    exact (abs_add_le _ _).trans ((add_le_add a1 a2).trans (by norm_num))
  · have j4 : 4 ≤ j := by omega
    have j0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have j4' : (4 : ℝ) ≤ j := by exact_mod_cast j4
    have ej : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    set u : ℝ := 1 / j with hu
    have u0 : 0 < u := by positivity
    have u1 : u ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) j4'
    have lg : Real.log j - Real.log (j - 1 : ℕ) = -Real.log (1 - u) := by
      have : 1 - u = ((j : ℝ) - 1) / j := by rw [hu]; field_simp
      rw [this, Real.log_div (by linarith) j0.ne', ej]; ring
    have h := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_pos u0]; linarith) 2
    rw [sum_range_succ, sum_range_one, abs_of_pos u0] at h
    norm_num at h
    have un : n * u ≤ 3 := by rw [hu, mul_one_div, div_le_iff₀ j0]; exact_mod_cast h1
    have b1 : u ^ 3 / (1 - u) ≤ 2 * u ^ 3 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos u0 3]
    have b2 : n * u ^ 3 ≤ 27 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc n * u ^ 3 * (n : ℝ) ^ 2 = (n * u) ^ 3 := by ring
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (by positivity) un 3
        _ = 27 := by norm_num
    dsimp only
    rw [lg, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have ex : (n : ℝ) / j = n * u := by rw [hu]; ring
    have e : (n : ℝ) * -Real.log (1 - u) - (n / j + 1 / (2 * n) * (n / j) ^ 2) = -(n * (u + u ^ 2 / 2 + Real.log (1 - u))) := by
      rw [ex]; field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos n0]
    calc (n : ℝ) * |u + u ^ 2 / 2 + Real.log (1 - u)| ≤ n * (2 * u ^ 3) := mul_le_mul_of_nonneg_left (h.trans b1) n0.le
      _ = 2 * (n * u ^ 3) := by ring
      _ ≤ 2 * (27 / (n : ℝ) ^ 2) := by linarith
      _ = _ := by ring

/-! ## Rigidity -/

section rigid

/-- The points. -/
def xi (d : ℕ) (i : Fin (2 * d + 1)) : ℝ := 2 + (i : ℝ) / (2 * (2 * d + 1))

theorem xi_range (d : ℕ) (i : Fin (2 * d + 1)) : 2 ≤ xi d i ∧ xi d i ≤ 5 / 2 := by
  have h : ((i : ℕ) : ℝ) ≤ 2 * d + 1 := by exact_mod_cast i.isLt.le
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold xi
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have : ((i : ℕ) : ℝ) / (2 * (2 * d + 1)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

theorem xi_inj (d : ℕ) : Function.Injective (xi d) := by
  intro i k h
  unfold xi at h
  have d0 : (0 : ℝ) < 2 * (2 * d + 1) := by positivity
  have h1 : ((i : ℕ) : ℝ) / (2 * (2 * d + 1)) = ((k : ℕ) : ℝ) / (2 * (2 * d + 1)) := by linarith
  rw [div_left_inj' d0.ne'] at h1
  exact Fin.ext (by exact_mod_cast h1)

/-- The values of `Q x - Q (x / (x - 1))`, for `Q = ∑ a_k x^(k+1)`. -/
def Lam (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (2 * d + 1) → ℝ) where
  toFun a := fun i => ∑ k : Fin d, a k * (xi d i ^ (k.val + 1) - (xi d i / (xi d i - 1)) ^ (k.val + 1))
  map_add' a b := by funext i; simp only [Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  map_smul' c a := by funext i; simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]; exact sum_congr rfl fun k _ => by ring

/-- **A polynomial with this symmetry is constant.** -/
theorem Lam_inj (d : ℕ) : LinearMap.ker (Lam d) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro a ha
  set A : ℝ[X] := ∑ k : Fin d, Polynomial.C (a k) * X ^ (k.val + 1) with hA
  set B : ℝ[X] := ∑ k : Fin d, Polynomial.C (a k) * (X ^ (k.val + 1) * (X - Polynomial.C 1) ^ (d - (k.val + 1))) with hB
  have dA : A.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans (by have := k.isLt; omega)
  have dB : B.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun k _ => by
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X_pow, natDegree_pow, natDegree_X_sub_C]; have := k.isLt; omega
  have dP : (A * (X - Polynomial.C 1) ^ d - B).natDegree ≤ 2 * d := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by omega))
    rw [natDegree_pow, natDegree_X_sub_C]; omega
  -- too many roots
  have zero : A * (X - Polynomial.C 1) ^ d - B = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (xi_inj d) (fun i => ?_) (by rw [Fintype.card_fin]; omega)
    have h1 := congrFun ha i
    have x2 := (xi_range d i).1
    set x := xi d i with hx
    have x1 : x - 1 ≠ 0 := by linarith
    change ∑ k : Fin d, a k * (x ^ (k.val + 1) - (x / (x - 1)) ^ (k.val + 1)) = 0 at h1
    rw [eval_sub, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hA, hB, eval_finsetSum, eval_finsetSum, sum_mul, ← sum_sub_distrib]
    have h2 := congrArg (fun z => z * (x - 1) ^ d) h1
    simp only [sum_mul, zero_mul] at h2
    rw [← h2]
    refine sum_congr rfl fun k _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub]
    have e : (x - 1) ^ d = (x - 1) ^ (d - (k.val + 1)) * (x - 1) ^ (k.val + 1) := by rw [← pow_add]; congr 1; have := k.isLt; omega
    rw [div_pow, e]; field_simp
  have A0 : A = 0 := by
    by_contra ne
    have e1 : A * (X - Polynomial.C 1) ^ d = B := sub_eq_zero.1 zero
    have mo : ((X - Polynomial.C (1 : ℝ)) ^ d).Monic := (monic_X_sub_C 1).pow d
    have h1 : (A * (X - Polynomial.C 1) ^ d).natDegree = A.natDegree + d := by
      rw [mul_comm, mo.natDegree_mul' ne, natDegree_pow, natDegree_X_sub_C, mul_one, add_comm]
    have h2 : A.natDegree = 0 := by rw [e1] at h1; omega
    have h3 : A.coeff 0 = 0 := by
      rw [hA, finsetSum_coeff]
      exact sum_eq_zero fun k _ => by rw [coeff_C_mul_X_pow, if_neg (by omega)]
    refine ne ?_
    rw [eq_C_of_natDegree_eq_zero h2, h3, C_0]
  funext k
  have h := congrArg (fun p : ℝ[X] => p.coeff (k.val + 1)) A0
  simp only [hA, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h
  rw [sum_eq_single k (fun l _ hl => if_neg fun e => hl (Fin.ext (by omega))) (fun h => absurd (mem_univ k) h), if_pos rfl] at h
  exact h

/-- The coefficients of positive degree are bounded by the values of `Lam`. -/
theorem Lam_lower (d : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ a : Fin d → ℝ, ‖a‖ ≤ K * ‖Lam d a‖ := by
  obtain ⟨K, hK, h⟩ := (Lam d).exists_antilipschitzWith (Lam_inj d)
  refine ⟨K, by exact_mod_cast hK, fun a => ?_⟩
  have := h.le_mul_dist a 0
  rwa [map_zero, dist_zero_right, dist_zero_right] at this

/-- The degree close to `n / x`. -/
theorem grid_pt {n : ℕ} (hn : 40 ≤ n) {x : ℝ} (x2 : 2 ≤ x) (x5 : x ≤ 5 / 2) : ∃ l : ℕ, n ≤ 3 * l ∧ 2 ≤ l ∧ 2 * l ≤ n ∧
    0 ≤ (n : ℝ) / l ∧ (n : ℝ) / l ≤ 3 ∧ 0 ≤ (n : ℝ) / (n + 2 - l : ℕ) ∧ (n : ℝ) / (n + 2 - l : ℕ) ≤ 3 ∧
      |(n : ℝ) / l - x| ≤ 20 / n ∧ |(n : ℝ) / (n + 2 - l : ℕ) - x / (x - 1)| ≤ 20 / n := by
  have n40 : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have x0 : 0 < x := by linarith
  have x1 : 0 < x - 1 := by linarith
  set l : ℕ := ⌊(n : ℝ) / x⌋₊ with hl
  have l1 : (l : ℝ) ≤ n / x := Nat.floor_le (by positivity)
  have l2 : (n : ℝ) / x < l + 1 := Nat.lt_floor_add_one _
  have nx1 : (n : ℝ) / x ≤ n / 2 := div_le_div_of_nonneg_left n0.le (by norm_num) x2
  have nx2 : 2 * (n : ℝ) / 5 ≤ n / x := by rw [div_le_div_iff₀ (by norm_num) x0]; nlinarith
  have l3 : (n : ℝ) ≤ 3 * l := by linarith
  have l4 : (2 : ℝ) ≤ l := by linarith
  have l5 : 2 * (l : ℝ) ≤ n := by linarith
  have l5' : 2 * l ≤ n := by exact_mod_cast l5
  have l0 : (0 : ℝ) < l := by linarith
  have em : ((n + 2 - l : ℕ) : ℝ) = n + 2 - l := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have m0 : (0 : ℝ) < (n : ℝ) + 2 - l := by linarith
  have h1 : (n : ℝ) < (l + 1) * x := by rwa [div_lt_iff₀ x0] at l2
  have h2 : (l : ℝ) * x ≤ n := by rwa [le_div_iff₀ x0] at l1
  refine ⟨l, by exact_mod_cast l3, by exact_mod_cast l4, l5', by positivity, by rw [div_le_iff₀ l0]; exact l3, by positivity, ?_, ?_, ?_⟩
  · rw [em, div_le_iff₀ m0]; linarith
  · have h3 : 0 ≤ (n : ℝ) / l - x := by rw [sub_nonneg, le_div_iff₀ l0, mul_comm]; exact h2
    rw [abs_of_nonneg h3, sub_le_iff_le_add, div_le_iff₀ l0]
    have h4 : x ≤ 20 / n * l := by rw [div_mul_eq_mul_div, le_div_iff₀ n0]; nlinarith
    calc (n : ℝ) ≤ (l + 1) * x := h1.le
      _ = x + x * l := by ring
      _ ≤ 20 / n * l + x * l := by linarith
      _ = _ := by ring
  · rw [em]
    have e : (n : ℝ) / (n + 2 - l) - x / (x - 1) = (x * l - n - 2 * x) / ((n + 2 - l) * (x - 1)) := by field_simp; ring
    have b1 : |x * l - n - 2 * x| ≤ 10 := by rw [abs_le]; constructor <;> nlinarith
    have b2 : (n : ℝ) / 2 ≤ (n + 2 - l) * (x - 1) := by
      calc (n : ℝ) / 2 ≤ (n + 2 - l) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) m0.le
    rw [e, abs_div, abs_of_pos (mul_pos m0 x1), div_le_div_iff₀ (mul_pos m0 x1) n0]
    calc |x * l - n - 2 * x| * n ≤ 10 * n := mul_le_mul_of_nonneg_right b1 n0.le
      _ ≤ 20 * ((n + 2 - l) * (x - 1)) := by linarith

/-- Comparison of the powers. -/
theorem pow_close {d : ℕ} {u v δ : ℝ} (k : Fin d) (u0 : 0 ≤ u) (u3 : u ≤ 3) (v0 : 0 ≤ v) (v3 : v ≤ 3) (hδ : 0 ≤ δ) (huv : |u - v| ≤ δ) :
    |u ^ (k.val + 1) - v ^ (k.val + 1)| ≤ (d + 1) * 3 ^ d * δ := by
  have h := abs_pow_sub_pow_le u v (k.val + 1)
  have kd : ((k.val + 1 : ℕ) : ℝ) ≤ d + 1 := by exact_mod_cast (by have := k.isLt; omega : k.val + 1 ≤ d + 1)
  have mx : max |u| |v| ^ (k.val + 1 - 1) ≤ 3 ^ d := by
    rw [abs_of_nonneg u0, abs_of_nonneg v0]
    exact (pow_le_pow_left₀ (le_max_of_le_left u0) (max_le u3 v3) _).trans (pow_le_pow_right₀ (by norm_num) (by have := k.isLt; omega))
  refine h.trans ?_
  have m0 : 0 ≤ max |u| |v| ^ (k.val + 1 - 1) := pow_nonneg (le_max_of_le_left (abs_nonneg _)) _
  calc |u - v| * ((k.val + 1 : ℕ) : ℝ) * max |u| |v| ^ (k.val + 1 - 1) ≤ δ * (d + 1) * 3 ^ d :=
        mul_le_mul (mul_le_mul huv kd (Nat.cast_nonneg _) hδ) mx m0 (by positivity)
    _ = _ := by ring

/-- **Rigidity.** -/
theorem rigid (d : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n : ℕ in atTop, ∀ g : ℕ → ℝ, Ap 3 d C n g →
    (∀ j, 2 ≤ j → j ≤ n → g j = g (n + 2 - j)) → ∀ j, n ≤ 2 * j → j ≤ n → |g j - g n| ≤ C' / (n : ℝ) ^ 2 := by
  obtain ⟨K, hK, low⟩ := Lam_lower d
  set D : ℝ := d * ((d + 1) * 3 ^ d * 40) with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨2 * C + (2 * K * (2 * C)) * (d * (2 * 3 ^ d)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 40, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * K * D)] with n hn hnD g hg sym j hj1 hj2
  have n40 : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨q, q1, q2, q3⟩ := hg
  set a : Fin d → ℝ := fun k => q.coeff (k.val + 1) with ha
  have ev : ∀ x : ℝ, q.eval x = q.coeff 0 + ∑ k : Fin d, a k * x ^ (k.val + 1) := by
    intro x
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le q1), sum_range_succ', ← Fin.sum_univ_eq_sum_range (fun k => q.coeff (k + 1) * x ^ (k + 1)), pow_zero, mul_one, add_comm]
  -- the points of the grid
  have grid : ∀ i, |Lam d a i| ≤ 2 * C / (n : ℝ) ^ 2 + ‖a‖ * (D / n) := by
    intro i
    obtain ⟨x2, x5⟩ := xi_range d i
    set x := xi d i with hx
    have x0 : 0 < x := by linarith
    obtain ⟨l, l3', l4', l5', r0, r1, r0', r2, c1, c2⟩ := grid_pt hn x2 x5
    -- the two values of `g` are the same
    have v1 := q3 l l3' (by omega)
    have v2 := q3 (n + 2 - l) (by omega) (by omega)
    rw [← sym l (by omega) (by omega)] at v2
    have v3 : |q.eval ((n : ℝ) / l) - q.eval ((n : ℝ) / (n + 2 - l : ℕ))| ≤ 2 * C / (n : ℝ) ^ 2 := by
      have e : q.eval ((n : ℝ) / l) - q.eval ((n : ℝ) / (n + 2 - l : ℕ)) =
          (g l - q.eval ((n : ℝ) / (n + 2 - l : ℕ))) - (g l - q.eval ((n : ℝ) / l)) := by ring
      rw [e]
      exact (abs_sub _ _).trans ((add_le_add v2 v1).trans (le_of_eq (by ring)))
    have r3 : x / (x - 1) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have δ0 : (0 : ℝ) ≤ 20 / n := by positivity
    have dif : Lam d a i = (q.eval ((n : ℝ) / l) - q.eval ((n : ℝ) / (n + 2 - l : ℕ))) -
        ∑ k : Fin d, a k * ((((n : ℝ) / l) ^ (k.val + 1) - x ^ (k.val + 1)) - (((n : ℝ) / (n + 2 - l : ℕ)) ^ (k.val + 1) - (x / (x - 1)) ^ (k.val + 1))) := by
      rw [ev, ev]
      change ∑ k : Fin d, a k * (x ^ (k.val + 1) - (x / (x - 1)) ^ (k.val + 1)) = _
      have : ∀ A B c : ℝ, c + A - (c + B) = A - B := fun A B c => by ring
      rw [this, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [dif]
    refine (abs_sub _ _).trans (add_le_add v3 ?_)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have each : ∀ k ∈ (univ : Finset (Fin d)), |a k * ((((n : ℝ) / l) ^ (k.val + 1) - x ^ (k.val + 1)) - (((n : ℝ) / (n + 2 - l : ℕ)) ^ (k.val + 1) - (x / (x - 1)) ^ (k.val + 1)))| ≤
        ‖a‖ * ((d + 1) * 3 ^ d * (40 / n)) := by
      intro k _
      rw [abs_mul]
      refine mul_le_mul (norm_le_pi_norm a k) ?_ (abs_nonneg _) (norm_nonneg _)
      have p1 := pow_close k r0 r1 x0.le (by linarith) δ0 c1
      have p2 := pow_close k r0' r2 (div_nonneg x0.le (by linarith)) r3 δ0 c2
      refine (abs_sub _ _).trans ((add_le_add p1 p2).trans (le_of_eq ?_))
      ring
    refine (sum_le_sum each).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hD]; ring
  -- the coefficients are small
  have small : ‖a‖ ≤ 2 * K * (2 * C) / (n : ℝ) ^ 2 := by
    have h1 : ‖Lam d a‖ ≤ 2 * C / (n : ℝ) ^ 2 + ‖a‖ * (D / n) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by rw [Real.norm_eq_abs]; exact grid i
    have h2 := (low a).trans (mul_le_mul_of_nonneg_left h1 hK.le)
    have h3 : K * (D / n) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ n0 (by norm_num)]; linarith
    have h4 : K * (‖a‖ * (D / n)) ≤ 1 / 2 * ‖a‖ := by
      calc K * (‖a‖ * (D / n)) = K * (D / n) * ‖a‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have h5 : 2 * K * (2 * C) / (n : ℝ) ^ 2 = 2 * (K * (2 * C / (n : ℝ) ^ 2)) := by ring
    rw [h5]; linarith
  -- conclusion
  obtain ⟨j0, y1, y2⟩ := range_x (r := 2) (by omega) hj1 hj2
  have w1 := q3 j (by omega) hj2
  have w2 := q3 n (by omega) le_rfl
  rw [div_self n0.ne'] at w2
  set y := (n : ℝ) / j with hy
  have w3 : |q.eval y - q.eval 1| ≤ ‖a‖ * (d * (2 * 3 ^ d)) := by
    have e : q.eval y - q.eval 1 = ∑ k : Fin d, a k * (y ^ (k.val + 1) - 1) := by
      rw [ev, ev]
      simp only [one_pow, mul_sub, sum_sub_distrib]; ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have each : ∀ k ∈ (univ : Finset (Fin d)), |a k * (y ^ (k.val + 1) - 1)| ≤ ‖a‖ * (2 * 3 ^ d) := by
      intro k _
      rw [abs_mul]
      refine mul_le_mul (norm_le_pi_norm a k) ?_ (abs_nonneg _) (norm_nonneg _)
      have p1 : y ^ (k.val + 1) ≤ 3 ^ d := (pow_le_pow_left₀ (by linarith) (y2.trans (by norm_num)) _).trans (pow_le_pow_right₀ (by norm_num) (by have := k.isLt; omega))
      have p2 : 1 ≤ y ^ (k.val + 1) := one_le_pow₀ y1
      rw [abs_of_nonneg (by linarith)]; linarith [show (0 : ℝ) < 3 ^ d by positivity]
    refine (sum_le_sum each).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have e : g j - g n = (g j - q.eval y) + (q.eval y - q.eval 1) - (g n - q.eval 1) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add w1 (w3.trans (mul_le_mul_of_nonneg_right small (by positivity))))) w2).trans (le_of_eq ?_))
  ring

end rigid

end

end HamBip.Const
