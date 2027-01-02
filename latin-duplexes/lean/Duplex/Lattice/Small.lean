module

public import Mathlib

@[expose] public section

/-!
# Small representatives for a seminorm on the space of coefficients

Let `q` be a seminorm on `ℝ ^ p`, at most `N ^ 2` on the coordinate vectors, which is zero at each integer vector where it is at most
`N ^ (-2)`. Then each vector has the same class, modulo the kernel of `q`, as a vector `x` with `‖x‖ ≤ N ^ (8 p + 5) * q x`.
The proof uses the simultaneous approximation of the multiples of `x` by integer vectors.
-/

namespace Duplex.Lattice
open Finset

noncomputable section

variable {p : ℕ}

/-- Simultaneous approximation: among `M ^ p + 1` multiples, two are in the same box modulo one. -/
theorem exists_integer_near (x : Fin p → ℝ) {M : ℕ} (hM : 0 < M) :
    ∃ k : ℕ, 0 < k ∧ k ≤ M ^ p ∧ ∃ a : Fin p → ℤ, ∀ i, |k * x i - a i| ≤ 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let f (k : Fin (M ^ p + 1)) (i : Fin p) : Fin M :=
    ⟨⌊Int.fract ((k : ℕ) * x i) * M⌋₊, by
      rw [Nat.floor_lt (by positivity)]
      exact mul_lt_of_lt_one_left hM' (Int.fract_lt_one _)⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  refine ⟨b - a, by omega, by omega, fun i => ⌊(b : ℕ) * x i⌋ - ⌊(a : ℕ) * x i⌋, fun i => ?_⟩
  have h1 : ⌊Int.fract ((a : ℕ) * x i) * M⌋₊ = ⌊Int.fract ((b : ℕ) * x i) * M⌋₊ := congrArg Fin.val (congrFun he i)
  have h2 (c : ℕ) := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((c : ℝ) * x i)) hM'.le)
  have h3 (c : ℕ) := Nat.lt_floor_add_one (Int.fract ((c : ℝ) * x i) * M)
  have h4 : ((b - a : ℕ) : ℝ) * x i - ((⌊(b : ℕ) * x i⌋ - ⌊(a : ℕ) * x i⌋ : ℤ) : ℝ) =
      Int.fract ((b : ℕ) * x i) - Int.fract ((a : ℕ) * x i) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have h5 := Int.self_sub_floor (((b : ℕ) : ℝ) * x i)
    have h6 := Int.self_sub_floor (((a : ℕ) : ℝ) * x i)
    linarith
  have h9 (t : ℝ) : |t| * M = |t * M| := by rw [abs_mul, abs_of_pos hM']
  rw [h4, le_div_iff₀ hM', h9, abs_le]
  have h5 := h2 a
  have h6 := h2 b
  have h7 := h3 a
  have h8 := h3 b
  rw [h1] at h5 h7
  constructor <;> linarith

/-- A vector orthogonal to a given space in each class. -/
theorem exists_orthogonal (K : Submodule ℝ (Fin p → ℝ)) (x₀ : Fin p → ℝ) :
    ∃ x, x₀ - x ∈ K ∧ ∀ y ∈ K, ∑ i, y i * x i = 0 := by
  let E := EuclideanSpace ℝ (Fin p)
  let φ : E ≃ₗ[ℝ] (Fin p → ℝ) := WithLp.linearEquiv 2 ℝ (Fin p → ℝ)
  let K' : Submodule ℝ E := K.comap φ.toLinearMap
  obtain ⟨y, hy, z, hz, he⟩ := K'.exists_add_mem_mem_orthogonal (φ.symm x₀)
  refine ⟨φ z, ?_, fun w hw => ?_⟩
  · have h1 : x₀ = φ y + φ z := by rw [← map_add, ← he, LinearEquiv.apply_symm_apply]
    rw [h1, add_sub_cancel_right]
    exact hy
  · have h2 := (Submodule.mem_orthogonal K' z).mp hz (φ.symm w) (by
      change φ (φ.symm w) ∈ K
      rwa [LinearEquiv.apply_symm_apply])
    rw [PiLp.inner_apply] at h2
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h2
    change w i * z i = z i * w i
    ring

theorem seminorm_le (q : Seminorm ℝ (Fin p → ℝ)) {A : ℝ} (hq : ∀ x, q x ≤ A * ∑ i, |x i|) {x : Fin p → ℝ} {t : ℝ} (hA : 0 ≤ A)
    (hx : ∀ i, |x i| ≤ t) : q x ≤ A * (p * t) := by
  refine (hq x).trans (mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => hx i).trans_eq ?_) hA)
  simp

/-- **Small representatives.** -/
theorem exists_small (q : Seminorm ℝ (Fin p → ℝ)) {N : ℕ} (hN : 2 ≤ N) (hp : p ≤ N) (hq : ∀ x, q x ≤ N ^ 2 * ∑ i, |x i|)
    (hmin : ∀ a : Fin p → ℤ, q (fun i => (a i : ℝ)) ≤ 1 / N ^ 2 → q (fun i => (a i : ℝ)) = 0) (x₀ : Fin p → ℝ) :
    ∃ x, q (x₀ - x) = 0 ∧ ‖x‖ ≤ N ^ (8 * p + 5) * q x := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp' : (p : ℝ) ≤ N := by exact_mod_cast hp
  let K : Submodule ℝ (Fin p → ℝ) :=
    { carrier := {x | q x = 0}
      zero_mem' := map_zero q
      add_mem' := fun {a b} ha hb => le_antisymm ((map_add_le_add q a b).trans_eq (by rw [ha, hb, add_zero])) (apply_nonneg _ _)
      smul_mem' := fun c x hx => by
        change q (c • x) = 0
        rw [map_smul_eq_mul, hx, mul_zero] }
  obtain ⟨x, h1, h2⟩ := exists_orthogonal K x₀
  refine ⟨x, h1, ?_⟩
  by_contra! hlt
  have hx0 : 0 < ‖x‖ := lt_of_le_of_lt (mul_nonneg (by positivity) (apply_nonneg _ _)) hlt
  -- normalise the maximum
  let y := ‖x‖⁻¹ • x
  have hy1 : ∀ i, |y i| ≤ 1 := fun i => by
    have h3 := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h3
    simp only [y, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm]
    rw [inv_mul_le_iff₀ hx0, mul_one]
    exact h3
  have hy2 : 1 ≤ ∑ i, y i * y i := by
    obtain ⟨i, hi⟩ : ∃ i, ‖x i‖ = ‖x‖ := by
      have : Nonempty (Fin p) := by
        by_contra hc
        rw [not_nonempty_iff] at hc
        rw [Subsingleton.elim x 0, norm_zero] at hx0
        exact lt_irrefl _ hx0
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x i‖
      exact ⟨i, le_antisymm (norm_le_pi_norm x i) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi)⟩
    have h3 : y i * y i = 1 := by
      simp only [y, Pi.smul_apply, smul_eq_mul]
      rw [Real.norm_eq_abs] at hi
      have h4 : x i * x i = ‖x‖ * ‖x‖ := by rw [← hi, abs_mul_abs_self]
      field_simp
      nlinarith
    rw [← h3]
    exact single_le_sum (f := fun i => y i * y i) (fun i _ => mul_self_nonneg _) (mem_univ i)
  have hy3 : N ^ (8 * p + 5) * q y < 1 := by
    simp only [y, map_smul_eq_mul, norm_inv, norm_norm]
    rw [mul_left_comm, inv_mul_lt_iff₀ hx0, mul_one]
    exact hlt
  have hy4 : ∀ w ∈ K, ∑ i, w i * y i = 0 := fun w hw => by
    have h3 : ∑ i, w i * y i = ‖x‖⁻¹ * ∑ i, w i * x i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by simp only [y, Pi.smul_apply, smul_eq_mul]; ring
    rw [h3, h2 w hw, mul_zero]
  obtain ⟨k, hk, hk', a, ha⟩ := exists_integer_near y (M := N ^ 8) (by positivity)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (k : ℝ) ≤ N ^ (8 * p) := by rw [pow_mul]; exact_mod_cast hk'
  push_cast at ha
  have hN8 : (1 : ℝ) / N ^ 8 ≤ 1 / N ^ 6 / N ^ 2 := by rw [div_div, ← pow_add]
  -- the integer vector is not in the kernel
  have h3 : q (fun i => (a i : ℝ)) ≠ 0 := fun h0 => by
    have h4 := hy4 _ h0
    have h5 : ∑ i, ((a i : ℝ) - k * y i) * y i = - (k * ∑ i, y i * y i) := by
      rw [mul_sum, ← sum_neg_distrib, ← add_zero (∑ i, -(k * (y i * y i))), ← h4, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h6 : |∑ i, ((a i : ℝ) - k * y i) * y i| ≤ p * (1 / N ^ 8) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1 / (N : ℝ) ^ 8) fun i _ => ?_).trans_eq (by simp))
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul (ha i) (hy1 i) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    rw [h5, abs_neg, abs_of_nonneg (by positivity)] at h6
    have h7 : (p : ℝ) * (1 / N ^ 8) ≤ N * (1 / N ^ 8) := by gcongr
    have h8 : (N : ℝ) * (1 / N ^ 8) = 1 / N ^ 7 := by field_simp
    have h9 : (1 : ℝ) / N ^ 7 < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by linarith) (by norm_num)
    nlinarith
  -- but its seminorm is small
  refine h3 (hmin a ?_)
  have h4 : q (fun i => (a i : ℝ)) ≤ q ((k : ℝ) • y) + q ((fun i => (a i : ℝ)) - (k : ℝ) • y) := by
    refine le_trans (le_of_eq ?_) (map_add_le_add q _ _)
    rw [add_sub_cancel]
  have h5 : q ((k : ℝ) • y) ≤ 1 / N ^ 5 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
    have h6 : (N : ℝ) ^ (8 * p + 5) * q y = N ^ (8 * p) * q y * N ^ 5 := by rw [pow_add]; ring
    rw [h6] at hy3
    refine le_trans ?_ hy3.le
    have := apply_nonneg q y
    gcongr
  have h6 : q ((fun i => (a i : ℝ)) - (k : ℝ) • y) ≤ N ^ 2 * (p * (1 / N ^ 8)) :=
    seminorm_le q hq (by positivity) fun i => by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_sub_comm]
      exact ha i
  have h7 : (N : ℝ) ^ 2 * (p * (1 / N ^ 8)) ≤ 1 / N ^ 5 := by
    calc _ ≤ (N : ℝ) ^ 2 * (N * (1 / N ^ 8)) := by gcongr
      _ = _ := by field_simp
  have h8 : (1 : ℝ) / N ^ 5 + 1 / N ^ 5 ≤ 1 / N ^ 2 := by
    have h9 : (1 : ℝ) / N ^ 5 = 1 / N ^ 3 * (1 / N ^ 2) := by field_simp
    have h10 : (1 : ℝ) / N ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    have h11 : (0 : ℝ) < 1 / N ^ 2 := by positivity
    rw [h9]
    nlinarith
  linarith

end

end Duplex.Lattice
