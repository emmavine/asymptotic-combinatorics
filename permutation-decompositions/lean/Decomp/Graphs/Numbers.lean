module

public import Mathlib
public import Decomp.Graphs.Law

@[expose] public section

/-!
# Sizes: the scale `w`, the degree and the parameters `v, k, s`

`w` is an integer between `log (2 N)` and `log (4 N) + 1`, where `N = C(v,k)`; both scales used (one part, two parts) are of this
form. When the degree is at most `w ^ A`, then `k ≥ K √w (1 + c log₂ v)` for `w` large in terms of `A, K, c`, and one of the
numbers `s`, `v - k - s` is bounded in terms of `A`.
-/

namespace Decomp.Graphs

open Finset Filter

/-- The parameters: `1 ≤ s ≤ k ≤ v / 2`, not `v = 2k = 2s`. -/
structure Params (v k s : ℕ) : Prop where
  s_pos : 1 ≤ s
  s_le : s ≤ k
  two_k : 2 * k ≤ v
  lt : k + s < v

/-- `w` is a scale for `N` vertices or `2 N` vertices. -/
structure IsScale (w v k : ℕ) : Prop where
  lower : Real.log (2 * v.choose k) ≤ w
  upper : (w : ℝ) ≤ Real.log (4 * v.choose k) + 1

variable {v k s w : ℕ}

/-! ## Binomial coefficients -/

lemma pow_le_pow_mul_choose : ∀ (r m : ℕ), r ≤ m → m ^ r ≤ r ^ r * m.choose r := by
  intro r
  induction r with
  | zero => intro m _; simp
  | succ r ih =>
    intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hm)
    have hrm : r ≤ m := by omega
    have h1 : (m + 1) ^ r ≤ (r + 1) ^ r * m.choose r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := r) hr)
      calc r ^ r * (m + 1) ^ r = (r * (m + 1)) ^ r := (mul_pow _ _ _).symm
        _ ≤ ((r + 1) * m) ^ r := Nat.pow_le_pow_left (by nlinarith) _
        _ = (r + 1) ^ r * m ^ r := mul_pow _ _ _
        _ ≤ (r + 1) ^ r * (r ^ r * m.choose r) := Nat.mul_le_mul_left _ (ih m hrm)
        _ = r ^ r * ((r + 1) ^ r * m.choose r) := by ring
    have h2 : (m + 1) * m.choose r = (m + 1).choose (r + 1) * (r + 1) := Nat.add_one_mul_choose_eq m r
    calc (m + 1) ^ (r + 1) = (m + 1) ^ r * (m + 1) := pow_succ _ _
      _ ≤ (r + 1) ^ r * m.choose r * (m + 1) := Nat.mul_le_mul_right _ h1
      _ = (r + 1) ^ r * ((m + 1) * m.choose r) := by ring
      _ = (r + 1) ^ (r + 1) * (m + 1).choose (r + 1) := by rw [h2]; ring

lemma two_pow_le_choose (hk : 1 ≤ k) (hv : 2 * k ≤ v) : 2 ^ k ≤ v.choose k := by
  have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom k hk
  have h2 : 2 * k ≤ 2 ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have := Nat.lt_two_pow_self (n := j)
    rw [pow_succ]
    omega
  have h3 : 2 ^ k * 2 ^ k ≤ 2 ^ k * k.centralBinom := by
    rw [← mul_pow]
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  refine (Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos k)).trans ?_
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.choose_le_choose k hv

/-- The product of the two sizes is controlled by the degree. In the first case the distance in the cube is `2 s`, in the second
case `v - 2 s`. -/
lemma Params.degree_first (h : Params v k s) {C : ℕ} (hC : s ≤ C) :
    (k * v) ^ (2 * s) ≤ (3 * C ^ 2) ^ (2 * s) * johnsonDegree v k s ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := pow_le_pow_mul_choose s k h2
  have e2 := pow_le_pow_mul_choose s (v - k) (by omega)
  have e3 : (k * v) ^ s ≤ (3 * C ^ 2) ^ s * johnsonDegree v k s := by
    calc (k * v) ^ s ≤ (2 * (k * (v - k))) ^ s := Nat.pow_le_pow_left (by
          have : v ≤ 2 * (v - k) := by omega
          calc k * v ≤ k * (2 * (v - k)) := Nat.mul_le_mul_left _ this
            _ = _ := by ring) _
      _ = 2 ^ s * (k ^ s * (v - k) ^ s) := by rw [mul_pow, mul_pow]
      _ ≤ 2 ^ s * ((s ^ s * k.choose s) * (s ^ s * (v - k).choose s)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul e1 e2)
      _ = (2 * s ^ 2) ^ s * johnsonDegree v k s := by rw [johnsonDegree, mul_pow, ← pow_mul, mul_comm 2 s, pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hC 2)) _)
  calc (k * v) ^ (2 * s) = ((k * v) ^ s) ^ 2 := by rw [← pow_mul, mul_comm s 2]
    _ ≤ ((3 * C ^ 2) ^ s * johnsonDegree v k s) ^ 2 := Nat.pow_le_pow_left e3 2
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm s 2]

lemma Params.degree_second (h : Params v k s) {C : ℕ} (hC : v - k - s ≤ C) (hCk : C ≤ k) :
    (k * v) ^ (v - 2 * s) ≤ (3 * C ^ 2) ^ (v - 2 * s) * johnsonDegree v k s ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := pow_le_pow_mul_choose (k - s) k (by omega)
  have e2 := pow_le_pow_mul_choose (v - k - s) (v - k) (by omega)
  rw [Nat.choose_symm h2] at e1
  rw [Nat.choose_symm (by omega)] at e2
  have hl : v - 2 * s = (k - s) + (v - k - s) := by omega
  have e3 : k ^ (v - 2 * s) ≤ C ^ (v - 2 * s) * johnsonDegree v k s := by
    rw [hl, pow_add, pow_add]
    calc k ^ (k - s) * k ^ (v - k - s) ≤ k ^ (k - s) * (v - k) ^ (v - k - s) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ ((k - s) ^ (k - s) * k.choose s) * ((v - k - s) ^ (v - k - s) * (v - k).choose s) := Nat.mul_le_mul e1 e2
      _ ≤ (C ^ (k - s) * k.choose s) * (C ^ (v - k - s) * (v - k).choose s) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hC _))
      _ = _ := by rw [johnsonDegree]; ring
  calc (k * v) ^ (v - 2 * s) ≤ (3 * k ^ 2) ^ (v - 2 * s) := Nat.pow_le_pow_left (by nlinarith [show v ≤ 3 * k by omega]) _
    _ = 3 ^ (v - 2 * s) * (k ^ (v - 2 * s)) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (v - 2 * s)]
    _ ≤ 3 ^ (v - 2 * s) * (C ^ (v - 2 * s) * johnsonDegree v k s) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e3 2)
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]; ring

/-! ## The scale -/

lemma Params.v_le_choose (h : Params v k s) : v ≤ v.choose k :=
  le_choose (h.s_pos.trans h.s_le) (by have := h.s_pos; have := h.lt; omega)

lemma Params.choose_pos (h : Params v k s) : (0 : ℝ) < v.choose k := by
  exact_mod_cast Nat.choose_pos (by have := h.two_k; omega)

lemma IsScale.log_v_le (hw : IsScale w v k) (h : Params v k s) : Real.log (2 * v) ≤ w := by
  refine le_trans (Real.log_le_log ?_ ?_) hw.lower
  · have : 0 < v := by have := h.lt; omega
    positivity
  · have : (v : ℝ) ≤ v.choose k := by exact_mod_cast h.v_le_choose
    linarith

lemma IsScale.k_le (hw : IsScale w v k) (h : Params v k s) : k ≤ 2 * w := by
  have h1 : (2 : ℝ) ^ k ≤ v.choose k := by exact_mod_cast two_pow_le_choose (h.s_pos.trans h.s_le) h.two_k
  have h2 : Real.log ((2 : ℝ) ^ k) ≤ w := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hw.lower
    have := h.choose_pos
    linarith
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  have h4 : (k : ℝ) ≤ 2 * w := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact_mod_cast h4

lemma log_four_le : Real.log 4 ≤ 2 := by
  have h1 := Real.log_two_lt_d9
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

lemma IsScale.le_v (hw : IsScale w v k) (h : Params v k s) : w ≤ 2 * v := by
  have h1 : (v.choose k : ℝ) ≤ 2 ^ v := by exact_mod_cast Nat.choose_le_two_pow v k
  have h2 := hw.upper
  rw [Real.log_mul (by norm_num) h.choose_pos.ne'] at h2
  have h3 := Real.log_le_log h.choose_pos h1
  rw [Real.log_pow] at h3
  have h4 := log_four_le
  have h5 := Real.log_two_lt_d9
  have h6 : (3 : ℝ) ≤ v := by
    have := h.s_pos; have := h.s_le; have := h.two_k; have := h.lt
    exact_mod_cast (show 3 ≤ v by omega)
  have h7 : (w : ℝ) ≤ 2 * v := by nlinarith
  exact_mod_cast h7

lemma IsScale.le_k_log (hw : IsScale w v k) (h : Params v k s) : (w : ℝ) ≤ 3 + k * Real.log v := by
  have h1 : (v.choose k : ℝ) ≤ (v : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow v k
  have h2 := hw.upper
  rw [Real.log_mul (by norm_num) h.choose_pos.ne'] at h2
  have h3 := Real.log_le_log h.choose_pos h1
  rw [Real.log_pow] at h3
  have h4 := log_four_le
  linarith

/-- A polynomial degree makes `v` polynomial. -/
lemma Params.v_le_degree (h : Params v k s) : v ≤ 2 * johnsonDegree v k s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : v - k ≤ (v - k).choose s := le_choose h1 (by omega)
  have e2 : (v - k).choose s ≤ johnsonDegree v k s := Nat.le_mul_of_pos_left _ (Nat.choose_pos h2)
  omega

/-! ## Asymptotics -/

/-- The main numerical estimate. -/
lemma eventually_k {A K c : ℝ} (hA : 1 ≤ A) (hK : 0 ≤ K) (hc : 0 ≤ c) :
    ∀ᶠ w : ℕ in atTop, ∀ k v : ℝ, 0 ≤ k → 1 ≤ v → v ≤ 2 * (w : ℝ) ^ A → (w : ℝ) ≤ 3 + k * Real.log v →
      K * (1 + c * Real.logb 2 v) * (w : ℝ) ^ (1 / 2 : ℝ) ≤ k := by
  set K' : ℝ := K * (1 + 2 * c) with hK'
  have hK0 : 0 ≤ K' := by positivity
  set e : ℝ := (1 + 2 * K')⁻¹ with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have heK : e ^ 2 * K' ≤ 1 / 2 := by
    have h1 : e * (1 + 2 * K') = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).def (show 0 < e / (2 * A) by positivity)
  have h2 := tendsto_natCast_atTop_atTop.eventually h1
  have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop (2 / e)
  have h4 := tendsto_natCast_atTop_atTop.eventually h3
  filter_upwards [h2, h4, eventually_ge_atTop 6] with w hw1 hw2 hw3 k v hk hv hv2 hkv
  have hw6 : (6 : ℝ) ≤ w := by exact_mod_cast hw3
  have hw0 : (0 : ℝ) < w := by linarith
  have hlogw : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
  set q : ℝ := (w : ℝ) ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hw0.le _
  have hq2 : (w : ℝ) ^ (1 / 2 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
  have hq4 : (w : ℝ) = q ^ 4 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
  rw [Real.norm_of_nonneg hlogw, Real.norm_of_nonneg hq0] at hw1
  set L : ℝ := 1 + A * Real.log w with hL
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith
  have hLq : L ≤ e * q := by
    have h5 : A * Real.log w ≤ e / 2 * q := by
      calc A * Real.log w ≤ A * (e / (2 * A) * q) := mul_le_mul_of_nonneg_left hw1 (by linarith)
        _ = _ := by field_simp
    have h6 : 1 ≤ e / 2 * q := by
      have := (div_le_iff₀ he0).1 hw2
      linarith
    rw [hL]; linarith
  have hlogv : Real.log v ≤ Real.log 2 + A * Real.log w := by
    refine (Real.log_le_log (by linarith) hv2).trans_eq ?_
    rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hw0 _).ne', Real.log_rpow hw0]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlogv1 : Real.log v ≤ L := by rw [hL]; linarith
  have hlogv0 : 0 ≤ Real.log v := Real.log_nonneg hv
  have hlogb : Real.logb 2 v ≤ 2 * L := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have h7 : (w : ℝ) / 2 ≤ k * L := by
    have := mul_le_mul_of_nonneg_left hlogv1 hk
    linarith
  have h8 : K * (1 + c * Real.logb 2 v) ≤ K' * L := by
    rw [hK', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have := mul_le_mul_of_nonneg_left hlogb hc
    linarith
  have hLpos : 0 < L := by linarith
  refine le_of_mul_le_mul_right ?_ hLpos
  rw [hq2]
  calc K * (1 + c * Real.logb 2 v) * q ^ 2 * L ≤ K' * L * q ^ 2 * L := by gcongr
    _ = K' * q ^ 2 * L ^ 2 := by ring
    _ ≤ K' * q ^ 2 * (e * q) ^ 2 := by gcongr
    _ = (e ^ 2 * K') * q ^ 4 := by ring
    _ ≤ 1 / 2 * q ^ 4 := by gcongr
    _ = (w : ℝ) / 2 := by rw [← hq4]; ring
    _ ≤ k * L := h7

end Decomp.Graphs
