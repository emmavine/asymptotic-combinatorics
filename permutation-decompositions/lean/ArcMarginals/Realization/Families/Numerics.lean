module

public import ArcMarginals.Realization.Families.Access

@[expose] public section

/-!
# The order of the constants, and the inequalities at rank `n`
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Families

open Finset Filter Topology

/-- The constants. -/
structure Consts (a B D M : ℝ) (H0 : ℕ) where
  F : ℝ
  e : ℝ
  Jm : ℕ
  J3 : ℕ
  J1 : ℕ
  Hs : ℕ
  d : ℝ
  h : ℕ
  hF : F = B + D + 1
  he : e = 2 * F + 8
  eJ : e + 1 ≤ a * Jm
  r3 : 2 * F + 8 + (D + 1) * (4 * H0 + Jm) ≤ a * J3
  r1 : 2 * F + 8 + (D + 1) * (4 * ((J3 + Jm + H0 : ℕ) : ℝ) + ((Jm + J3 : ℕ) : ℝ)) ≤ a * J1
  Jm1 : 1 ≤ Jm
  J31 : 1 ≤ J3
  J11 : 1 ≤ J1
  Jmh : Jm ≤ h
  J3h : J3 ≤ h
  J1h : J1 ≤ h
  Hsr : 4 * ((J3 + Jm + H0) + J1 + (Jm + J3) + J3 + Jm + H0) + 10 ≤ Hs
  dH : (D + 1) * Hs + 2 ≤ d
  dM : M + 2 * F + 20 ≤ d
  d0 : 0 < d
  ah : 2 * (d + 2 * (D + 1) * Hs + D + 12) ≤ a * h
  dt : d + 2 < a * h / 4

lemma nat_ge {a x : ℝ} (ha : 0 < a) {j : ℕ} (hj : ⌈x / a⌉₊ + 1 ≤ j) : x ≤ a * j := by
  have h1 : x / a ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈x / a⌉₊ ≤ j by omega))
  rw [div_le_iff₀ ha] at h1
  linarith

lemma consts_exist {a B D M : ℝ} (H0 : ℕ) (ha : 0 < a) (hB : 1 ≤ B) (hD : 1 ≤ D) (hM : 0 < M) :
    Nonempty (Consts a B D M H0) := by
  set F := B + D + 1 with hF
  set e := 2 * F + 8 with he
  set Jm := ⌈(e + 1) / a⌉₊ + 1 with hJm
  set J3 := ⌈(2 * F + 8 + (D + 1) * (4 * (H0 : ℝ) + Jm)) / a⌉₊ + 1 with hJ3
  set J1 := ⌈(2 * F + 8 + (D + 1) * (4 * ((J3 + Jm + H0 : ℕ) : ℝ) + ((Jm + J3 : ℕ) : ℝ))) / a⌉₊ + 1 with hJ1
  set Hs := 4 * ((J3 + Jm + H0) + J1 + (Jm + J3) + J3 + Jm + H0) + 10 with hHs
  set d := (D + 1) * (Hs : ℝ) + M + 2 * F + 20 with hd
  set h := ⌈(2 * (d + 2 * (D + 1) * (Hs : ℝ) + D + 12)) / a⌉₊ + 1 + (⌈(4 * (d + 2)) / a⌉₊ + 1) +
    (J1 + J3 + Jm) with hh
  have F0 : 0 < F := by rw [hF]; linarith
  have P : 0 ≤ (D + 1) * (Hs : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have d0 : 0 < d := by rw [hd]; linarith
  have ah : 2 * (d + 2 * (D + 1) * Hs + D + 12) ≤ a * h := nat_ge ha (by omega)
  have dt : d + 2 < a * h / 4 := by
    have h1 : 4 * (d + 2) / a ≤ (⌈4 * (d + 2) / a⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 * (d + 2) / a⌉₊ : ℕ) : ℝ) + 1 ≤ h := by
      have : ⌈4 * (d + 2) / a⌉₊ + 1 ≤ h := by omega
      exact_mod_cast this
    rw [div_le_iff₀ ha] at h1
    have := mul_le_mul_of_nonneg_left h2 ha.le
    linarith
  exact ⟨⟨F, e, Jm, J3, J1, Hs, d, h, rfl, rfl, nat_ge ha le_rfl, nat_ge ha le_rfl, nat_ge ha le_rfl,
    by omega, by omega, by omega, by omega, by omega, by omega, le_rfl, by rw [hd]; linarith,
    by rw [hd]; linarith, d0, ah, dt⟩⟩

/-! ## Powers of `x = n` -/

variable {x : ℝ}

lemma rp_le (x1 : 1 ≤ x) {α β : ℝ} (h : α ≤ β) : x ^ α ≤ x ^ β := Real.rpow_le_rpow_of_exponent_le x1 h

/-- A constant at most `x` costs one power. -/
lemma cst_mul (x1 : 1 ≤ x) {c y α β : ℝ} (hc : c ≤ x) (hy : y ≤ x ^ α) (y0 : 0 ≤ y) (h : α + 1 ≤ β) :
    c * y ≤ x ^ β := by
  have x0 : 0 < x := lt_of_lt_of_le one_pos x1
  refine (mul_le_mul hc hy y0 x0.le).trans (le_trans (le_of_eq ?_) (rp_le x1 h))
  rw [Real.rpow_add x0, Real.rpow_one, mul_comm]

lemma mul_rp (x0 : 0 < x) {y z α β : ℝ} (hy : y ≤ x ^ α) (hz : z ≤ x ^ β) (z0 : 0 ≤ z) :
    y * z ≤ x ^ (α + β) := by
  rw [Real.rpow_add x0]
  exact mul_le_mul hy hz z0 (Real.rpow_nonneg x0.le _)

/-- The smallness condition of one routing, from crude bounds. -/
lemma small_num {J s μ ε β X N b : ℝ} (hβ : 0 ≤ β) (hN : 0 ≤ N) (L : ℝ)
    (hb : 0 ≤ b) (hε : ε = s * b) (J0 : 0 ≤ J) (s0 : 0 ≤ s) (μ3 : μ ≤ 3) (μ0 : 0 ≤ μ)
    (hX : X = (L + 1) ^ 2 * ((N + 1) * β)) (h1 : 48 * (16 * J * s + 2304 * J ^ 2 * s) * b ≤ 1 / 2)
    (h2 : 48 * 2352 * X ≤ 1 / 2) :
    48 * (16 * (J * ε) + 48 * ((L + 1) ^ 2 * β) + 256 * μ * 3 * (J ^ 2 * ε + (L + 1) ^ 2 * ((N + 1) * β))) ≤
      1 := by
  have hA : (L + 1) ^ 2 * β ≤ X := by
    rw [hX]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hβ (by linarith)) (sq_nonneg _)
  have X0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hβ)
  have e0 : 0 ≤ J ^ 2 * ε := by rw [hε]; exact mul_nonneg (sq_nonneg _) (mul_nonneg s0 hb)
  have m : 256 * μ * 3 * (J ^ 2 * ε + X) ≤ 2304 * (J ^ 2 * ε + X) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [← hX]
  have e : 48 * (16 * J * s + 2304 * J ^ 2 * s) * b = 48 * (16 * (J * ε) + 2304 * (J ^ 2 * ε)) := by
    rw [hε]; ring
  rw [e] at h1
  have e3 : 0 ≤ J * ε := by rw [hε]; exact mul_nonneg J0 (mul_nonneg s0 hb)
  nlinarith

end Realization.Families
