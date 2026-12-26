module

public import Groups.Install.Sizes
public import Groups.Labels.Asym

/-!
# The numerical conditions of the installation

`Q = q n`, `S = √q n`. The natural bounds are floors of multiples of `Q` and `S`.
-/

@[expose] public section

namespace Groups.Inst

open Finset Filter

/-- The first condition: enough cells. -/
theorem tot_one {n K c₀ : ℕ} {Q : ℝ} (Q0 : 0 ≤ Q) (hK : (K : ℝ) + 2 ≤ Q) (hQ : (38 + (1 + c₀) * (12 + 4 * c₀)) * Q ≤ n / 2) :
    K + ⌊Q⌋₊ + (2 * ⌊2 * Q⌋₊ + (16 * ⌊2 * Q⌋₊ + 1)) +
      ((1 + c₀) * (⌊4 * Q⌋₊ + (2 * ⌊2 * Q⌋₊ + ⌊2 * Q⌋₊ * c₀) * 2) + (n / 4 + 1)) < n := by
  have h1 : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le Q0
  have h2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by positivity)
  have h4 : (⌊4 * Q⌋₊ : ℝ) ≤ 4 * Q := Nat.floor_le (by positivity)
  have h5 : ((n / 4 : ℕ) : ℝ) ≤ n / 4 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n) (n := 4)
  have c0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have a : (1 + (c₀ : ℝ)) * (⌊4 * Q⌋₊ + (2 * ⌊2 * Q⌋₊ + ⌊2 * Q⌋₊ * c₀) * 2) ≤ (1 + c₀) * (4 * Q + (2 * (2 * Q) + 2 * Q * c₀) * 2) := by
    have : (⌊2 * Q⌋₊ : ℝ) * c₀ ≤ 2 * Q * c₀ := mul_le_mul_of_nonneg_right h2 c0
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b : (1 + (c₀ : ℝ)) * (4 * Q + (2 * (2 * Q) + 2 * Q * c₀) * 2) = (1 + c₀) * (12 + 4 * c₀) * Q := by ring
  rw [b] at a
  have n0 : (0 : ℝ) < n := by
    have : 0 ≤ (1 + (c₀ : ℝ)) * (12 + 4 * c₀) * Q := by positivity
    have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    linarith
  have : ((K + ⌊Q⌋₊ + (2 * ⌊2 * Q⌋₊ + (16 * ⌊2 * Q⌋₊ + 1)) +
      ((1 + c₀) * (⌊4 * Q⌋₊ + (2 * ⌊2 * Q⌋₊ + ⌊2 * Q⌋₊ * c₀) * 2) + (n / 4 + 1)) : ℕ) : ℝ) < n := by
    push_cast at a h5 ⊢
    linarith
  exact_mod_cast this

/-- The second condition: the paths can avoid everything. -/
theorem tot_two {n K c₀ kk lam : ℕ} {Q S s Λ L : ℝ} (n0 : 0 < n) (hS : S = s * n) (S1 : 1 ≤ S) (Q1 : 1 ≤ Q) (QS : Q ≤ S)
    (hK : (K : ℝ) ≤ Q) (Λ1 : 1 ≤ Λ) (hlam : (lam : ℝ) ≤ Λ) (hkk : (kk : ℝ) ≤ c₀ * L)
    (tot : s * Λ * ((25 + 26 * c₀) * Λ + (43 + 66 * c₀) * (1 + 4 * (c₀ * L))) < 1) :
    ((2 * (⌊4 * Q⌋₊ + (2 * ⌊2 * Q⌋₊ + ⌊2 * Q⌋₊ * c₀) * 2 + ⌊2 * Q⌋₊ * c₀ * (3 * lam)) + ⌈6 * c₀ * Λ * S⌉₊ : ℕ) : ℝ) * (Λ / n) +
      (((n * (K + ⌊Q⌋₊ + (2 * ⌊2 * Q⌋₊ + (16 * ⌊2 * Q⌋₊ + 1)) + 2 * (⌈S⌉₊ + (16 * ⌊2 * Q⌋₊ + 1) * c₀)) : ℕ) : ℝ) *
        (Λ / (n : ℝ) ^ 2) +
        ((4 * kk : ℕ) : ℝ) * (((K + ⌊Q⌋₊ + (2 * ⌊2 * Q⌋₊ + (16 * ⌊2 * Q⌋₊ + 1)) + 2 * (⌈S⌉₊ + (16 * ⌊2 * Q⌋₊ + 1) * c₀) : ℕ) : ℝ) *
          (Λ / n))) < 1 := by
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  have c0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have h1 : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have h2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have h4 : (⌊4 * Q⌋₊ : ℝ) ≤ 4 * Q := Nat.floor_le (by linarith)
  have h5 : (⌈S⌉₊ : ℝ) ≤ S + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h6 : (⌈6 * c₀ * Λ * S⌉₊ : ℝ) ≤ 6 * c₀ * Λ * S + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have w0 : (0 : ℝ) ≤ ⌊2 * Q⌋₊ := Nat.cast_nonneg _
  have wS : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * S := by linarith
  have wc : (⌊2 * Q⌋₊ : ℝ) * c₀ ≤ 2 * S * c₀ := mul_le_mul_of_nonneg_right wS c0
  have SΛ : S ≤ S * Λ := le_mul_of_one_le_right (by linarith) Λ1
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℕ, T₁ = 2 * (⌊4 * Q⌋₊ + (2 * ⌊2 * Q⌋₊ + ⌊2 * Q⌋₊ * c₀) * 2 + ⌊2 * Q⌋₊ * c₀ * (3 * lam)) +
    ⌈6 * c₀ * Λ * S⌉₊ := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : ℕ, T₂ = K + ⌊Q⌋₊ + (2 * ⌊2 * Q⌋₊ + (16 * ⌊2 * Q⌋₊ + 1)) +
    2 * (⌈S⌉₊ + (16 * ⌊2 * Q⌋₊ + 1) * c₀) := ⟨_, rfl⟩
  rw [← hT₁, ← hT₂]
  have t1 : (T₁ : ℝ) ≤ S * Λ * (25 + 26 * c₀) := by
    have a : (⌊2 * Q⌋₊ : ℝ) * c₀ * (3 * lam) ≤ 2 * S * c₀ * (3 * Λ) :=
      mul_le_mul wc (by linarith) (by positivity) (by positivity)
    have b : S * c₀ ≤ S * Λ * c₀ := mul_le_mul_of_nonneg_right SΛ c0
    rw [hT₁]; push_cast
    have e : S * Λ * (25 + 26 * (c₀ : ℝ)) = 25 * (S * Λ) + 26 * (S * Λ * c₀) := by ring
    have e2 : 2 * S * c₀ * (3 * Λ) = 6 * (S * Λ * c₀) := by ring
    have h6' := h6.trans (le_of_eq (by ring : 6 * c₀ * Λ * S + 1 = 6 * (S * Λ * c₀) + 1))
    have z : 0 ≤ S * Λ * c₀ := by positivity
    rw [e]; rw [e2] at a
    linarith
  have t2 : (T₂ : ℝ) ≤ S * (43 + 66 * c₀) := by
    have a : (c₀ : ℝ) ≤ S * c₀ := le_mul_of_one_le_left c0 S1
    rw [hT₂]; push_cast
    have e : S * (43 + 66 * (c₀ : ℝ)) = 43 * S + 66 * (S * c₀) := by ring
    rw [e]; linarith
  have key : (T₁ : ℝ) * (Λ / n) + (((n * T₂ : ℕ) : ℝ) * (Λ / (n : ℝ) ^ 2) + ((4 * kk : ℕ) : ℝ) * ((T₂ : ℝ) * (Λ / n))) =
      (Λ / n) * (T₁ + T₂ * (1 + 4 * kk)) := by
    push_cast; field_simp
  rw [key]
  have L0 : 0 ≤ (c₀ : ℝ) * L := (Nat.cast_nonneg _).trans hkk
  have t3 : (T₂ : ℝ) * (1 + 4 * kk) ≤ S * (43 + 66 * c₀) * (1 + 4 * (c₀ * L)) :=
    mul_le_mul t2 (by linarith) (by positivity) (by positivity)
  calc Λ / n * (T₁ + T₂ * (1 + 4 * kk)) ≤ Λ / n * (S * Λ * (25 + 26 * c₀) + S * (43 + 66 * c₀) * (1 + 4 * (c₀ * L))) :=
        mul_le_mul_of_nonneg_left (add_le_add t1 t3) (by positivity)
    _ = s * Λ * ((25 + 26 * c₀) * Λ + (43 + 66 * c₀) * (1 + 4 * (c₀ * L))) := by rw [hS]; field_simp
    _ < 1 := tot

/-- What is needed about `n`. -/
structure Big (a Cp : ℝ) (K c₀ n : ℕ) : Prop where
  pos : 0 < n
  log : 1 ≤ Real.log n
  tq : 6 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 13))
  tl : 6 * ((n : ℝ) ^ (-a) * n) ≤ (n : ℝ) ^ (1 - 99 / 100 * a)
  kl : 3 * (K : ℝ) ≤ (n : ℝ) ^ (1 - 99 / 100 * a)
  kq : 3 * (K : ℝ) + 2 ≤ (n : ℝ) ^ (-(a / 13)) * n
  pq : (n : ℝ) ^ (-(4 * a)) * n + (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (-(a / 13)) * n
  qs : (38 + (1 + (c₀ : ℝ)) * (12 + 4 * c₀)) * (n : ℝ) ^ (-(a / 13)) ≤ 1 / 2
  sl : (n : ℝ) ^ (-(a / 26)) * (Cp * Real.log n ^ 2) *
    ((25 + 26 * c₀) * (Cp * Real.log n ^ 2) + (43 + 66 * c₀) * (1 + 4 * (c₀ * Real.log n))) < 1

theorem ev_big {a Cp : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 10) (hC : 1 ≤ Cp) (K c₀ : ℕ) : ∀ᶠ n : ℕ in atTop, Big a Cp K c₀ n := by
  set A : ℝ := Cp * ((25 + 26 * c₀) * Cp + (43 + 66 * c₀) * (1 + 4 * c₀)) with hA
  filter_upwards [eventually_gt_atTop 0, Labels.log_ge 1,
    Labels.log_pow_mul_le 6 0 (show -a < -(a / 13) by linarith),
    Labels.log_pow_mul_le 6 0 (show 1 - a < 1 - 99 / 100 * a by linarith),
    Labels.log_pow_mul_le (3 * K) 0 (show (0 : ℝ) < 1 - 99 / 100 * a by linarith),
    Labels.log_pow_mul_le (3 * K + 2) 0 (show (0 : ℝ) < 1 - a / 13 by linarith),
    Labels.log_pow_mul_le 2 0 (show 1 - 4 * a < 1 - a / 13 by linarith),
    Labels.log_pow_mul_le 2 0 (show (2 / 3 : ℝ) < 1 - a / 13 by linarith),
    Labels.log_pow_mul_le (2 * (38 + (1 + (c₀ : ℝ)) * (12 + 4 * c₀))) 0 (show -(a / 13) < 0 by linarith),
    Labels.log_pow_mul_le (2 * A) 4 (show -(a / 26) < 0 by linarith)] with n n0 l h1 h2 h3 h4 h5 h6 h7 h8
  have np : (0 : ℝ) < n := by exact_mod_cast n0
  have mv : ∀ x : ℝ, (n : ℝ) ^ x * n = (n : ℝ) ^ (1 + x) := fun x => by
    rw [← Real.rpow_add_one np.ne']; congr 1; ring
  simp only [pow_zero, mul_one, Real.rpow_zero] at h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨n0, l, h1, ?_, h3, ?_, ?_, by linarith, ?_⟩
  · rw [mv]; exact (le_of_eq (by ring_nf)).trans h2
  · rw [mv]; exact h4.trans (le_of_eq (by ring_nf))
  · rw [mv, mv]
    have e1 : (1 : ℝ) + -(4 * a) = 1 - 4 * a := by ring
    have e2 : (1 : ℝ) + -(a / 13) = 1 - a / 13 := by ring
    rw [e1, e2]; linarith
  · set L := Real.log n with hL
    have x0 : 0 ≤ (n : ℝ) ^ (-(a / 26)) := Real.rpow_nonneg np.le _
    have c0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    have L2 : 1 ≤ L ^ 2 := one_le_pow₀ l
    have LL : L ≤ L ^ 2 := le_self_pow₀ l (by norm_num)
    have b : (25 + 26 * c₀) * (Cp * L ^ 2) + (43 + 66 * c₀) * (1 + 4 * (c₀ * L)) ≤
        ((25 + 26 * c₀) * Cp + (43 + 66 * c₀) * (1 + 4 * c₀)) * L ^ 2 := by
      have : 1 + 4 * (c₀ * L) ≤ (1 + 4 * c₀) * L ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left LL c0]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 43 + 66 * c₀)]
    have z : 0 ≤ (n : ℝ) ^ (-(a / 26)) * (Cp * L ^ 2) := by positivity
    calc _ ≤ (n : ℝ) ^ (-(a / 26)) * (Cp * L ^ 2) * (((25 + 26 * c₀) * Cp + (43 + 66 * c₀) * (1 + 4 * c₀)) * L ^ 2) :=
          mul_le_mul_of_nonneg_left b z
      _ = A * L ^ 4 * (n : ℝ) ^ (-(a / 26)) := by rw [hA]; ring
      _ < 1 := by linarith

end Groups.Inst
