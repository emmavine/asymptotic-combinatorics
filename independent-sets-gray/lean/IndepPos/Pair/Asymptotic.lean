module

public import IndepPos.Asymptotic

/-!
# Choice of the parameters (general case)
-/

@[expose] public section

namespace IndepPos

open Filter Topology

set_option maxHeartbeats 1000000 in
/-- All the numerical conditions used in the proof. -/
theorem parameters_pair (Δ B : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) : ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    32 ≤ n ∧ 6 ≤ ⌊γ * n⌋₊ ∧
    (∀ r : ℕ, α * n ≤ r → (2 * ⌊γ * n⌋₊ + Δ + ⌊γ * n⌋₊ * (Δ * Δ)) * (16 * 2 ^ (Δ + Δ * Δ)) ≤ r) ∧
    2 * (1 + (n : ℝ) ^ B * n) ≤ 4 ^ ⌊γ * n⌋₊ ∧
    2 * (⌊γ * n⌋₊ / 4 + Δ * (Nat.sqrt n + 2)) + Δ * (Nat.sqrt n + 2) + (4 * Δ + 10) ≤ ⌊γ * n⌋₊ ∧
    2 * (1 - ((⌊γ * n⌋₊ / 4 : ℕ) : ℝ) / n) ^ (Nat.sqrt n + 1) ≤ 1 / (n : ℝ) ^ (B + 16) ∧
    ((Nat.sqrt n : ℝ) + 2) / n + 1 / (2 * (n : ℝ) ^ 2) ≤ 2 * (n : ℝ) ^ (-(2 / 5) : ℝ) ∧
    2 * (n : ℝ) ^ (B + 16) ≤ 2 ^ ⌊γ * n⌋₊ ∧
    2 * (2 * n * (n + 1) ^ 5 * (4 ^ Δ * n + 1)) + 2 * ((1 + (n : ℝ) ^ B * n) * (2 * 4 ^ (Δ + 1)) + (n : ℝ) ^ B) *
      (12 * 4 ^ (4 * Δ + 10) * (2 * n * (n + 1) ^ 5 * (4 ^ Δ * n + 1)) * n) ≤ (n : ℝ) ^ (B + 10) := by
  set Q : ℝ := 16 * 2 ^ (Δ + Δ * Δ) with hQ
  have hQ0 : 0 < Q := by positivity
  set γ : ℝ := α / (2 * (2 + Δ * Δ) * Q) with hγd
  have hD : (0 : ℝ) < 2 + Δ * Δ := by positivity
  have hγ : 0 < γ := by positivity
  refine ⟨γ, hγ, ?_⟩
  set ρ : ℝ := max (1 - γ / 8) 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hρ1 : ρ < 1 := max_lt (by linarith) one_pos
  have e1 : ∀ᶠ n : ℕ in atTop, 32 ≤ n := eventually_ge_atTop 32
  have e2 : ∀ᶠ n : ℕ in atTop, 16 / γ ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e3 : ∀ᶠ n : ℕ in atTop, 2 * Δ * Q / α ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e4 := pow_le_two_pow 4 (B + 1) hγ
  have e5 := pow_le_two_pow 2 (B + 16) hγ
  have e6 : ∀ᶠ n : ℕ in atTop, (24 * Δ + 40) / γ ≤ (Nat.sqrt n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp sqrt_tendsto).eventually_ge_atTop _
  have e7 : ∀ᶠ n : ℕ in atTop, 3 ≤ Nat.sqrt n := sqrt_tendsto.eventually_ge_atTop 3
  have e8 : ∀ᶠ n : ℕ in atTop, 2 * (((Nat.sqrt n + 1 : ℕ) : ℝ) ^ (2 * (B + 16)) * ρ ^ (Nat.sqrt n + 1)) ≤ 1 := by
    have h1 := (tendsto_pow_const_mul_const_pow_of_lt_one (2 * (B + 16)) hρ0 hρ1).const_mul 2
    rw [mul_zero] at h1
    have h2 : Tendsto (fun n => Nat.sqrt n + 1) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ _) sqrt_tendsto
    exact (h1.comp h2).eventually_le_const zero_lt_one
  set C : ℝ := 256 * 4 ^ Δ + 2 * (2 * (2 * 4 ^ (Δ + 1)) + 1) * (12 * 4 ^ (4 * Δ + 10) * (128 * 4 ^ Δ)) with hC
  have e9 : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and e9))))))))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hn₀ n hn
  set q := ⌊γ * n⌋₊ with hq
  set k := Nat.sqrt n with hk
  have f1' : (32 : ℝ) ≤ n := by exact_mod_cast f1
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have f7' : (3 : ℝ) ≤ k := by exact_mod_cast f7
  rw [div_le_iff₀ hγ] at f2 f6
  rw [div_le_iff₀ hα] at f3
  have hqle : (q : ℝ) ≤ γ * n := Nat.floor_le (by positivity)
  have hqge : γ * n < q + 1 := Nat.lt_floor_add_one _
  have hkk : (k : ℝ) * k ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hkk' : (n : ℝ) ≤ (k + 1) * (k + 1) := by exact_mod_cast (Nat.lt_succ_sqrt n).le
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hγ1 : γ ≤ 1 := by
    rw [hγd, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 ^ (Δ + Δ * Δ) := one_le_pow₀ one_le_two
    have h2 : (1 : ℝ) ≤ 2 + Δ * Δ := by nlinarith
    have h3 : (16 : ℝ) ≤ Q := by rw [hQ]; linarith
    nlinarith
  have hpB : (1 : ℝ) ≤ (n : ℝ) ^ B := one_le_pow₀ hn1
  have hpB1 : (1 : ℝ) ≤ (n : ℝ) ^ (B + 1) := one_le_pow₀ hn1
  have e0 : (n : ℝ) ^ B * n = n ^ (B + 1) := (pow_succ _ _).symm
  refine ⟨f1, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, f5, ?_⟩
  · exact Nat.le_floor (by push_cast; linarith)
  · have h1 : (2 * (q : ℝ) + Δ + q * (Δ * Δ)) * Q ≤ r := by
      have h2 : γ * n * (2 + Δ * Δ) * Q = α * n / 2 := by rw [hγd]; field_simp
      have h3 : (2 * (q : ℝ) + Δ + q * (Δ * Δ)) * Q = q * ((2 + Δ * Δ) * Q) + Δ * Q := by ring
      have h4 : (q : ℝ) * ((2 + Δ * Δ) * Q) ≤ γ * n * ((2 + Δ * Δ) * Q) :=
        mul_le_mul_of_nonneg_right hqle (by positivity)
      rw [h3]; linarith
    rw [hQ] at h1
    exact_mod_cast h1
  · rw [e0]
    have h1 : (2 : ℝ) ^ q ≤ 4 ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
    linarith
  · have h1 : 2 * (3 * (Δ * (k + 2)) + (4 * Δ + 10)) ≤ q := by
      have h2 : (2 : ℝ) * (3 * (Δ * (k + 2)) + (4 * Δ + 10)) ≤ q := by
        have h3 : (24 * (Δ : ℝ) + 40) * k ≤ k * γ * k := mul_le_mul_of_nonneg_right f6 (by linarith)
        have h4 : (k : ℝ) * γ * k ≤ γ * n := by
          have := mul_le_mul_of_nonneg_left hkk hγ.le
          linarith
        have h5 : 3 * (Δ : ℝ) ≤ Δ * k := by nlinarith
        nlinarith
      exact_mod_cast h2
    omega
  · set c := q / 4 with hc
    have h1 : (q : ℝ) ≤ 4 * c + 3 := by exact_mod_cast (by omega : q ≤ 4 * c + 3)
    have h2 : (c : ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q 4
    have h3 : 0 ≤ 1 - (c : ℝ) / n := by
      rw [sub_nonneg, div_le_one hn0]; nlinarith
    have h4 : 1 - (c : ℝ) / n ≤ ρ := by
      refine le_trans ?_ (le_max_left _ _)
      have : γ / 8 ≤ (c : ℝ) / n := by rw [le_div_iff₀ hn0]; linarith
      linarith
    have h5 := pow_le_pow_left₀ h3 h4 (k + 1)
    have h6 : (n : ℝ) ^ (B + 16) ≤ ((k + 1 : ℕ) : ℝ) ^ (2 * (B + 16)) := by
      rw [pow_mul]
      refine pow_le_pow_left₀ hn0.le ?_ _
      push_cast; rw [pow_two]; exact hkk'
    rw [le_div_iff₀ (by positivity)]
    have h7 : 0 ≤ ρ ^ (k + 1) := pow_nonneg hρ0 _
    calc _ ≤ 2 * ρ ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (2 * (B + 16)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 two_pos.le) h6 (by positivity) (by positivity)
      _ = 2 * (((k + 1 : ℕ) : ℝ) ^ (2 * (B + 16)) * ρ ^ (k + 1)) := by ring
      _ ≤ 1 := f8
  · have h1 : ((k : ℝ) + 2) / n + 1 / (2 * (n : ℝ) ^ 2) ≤ 2 * (k / n) := by
      have h2 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / n := one_div_le_one_div_of_le hn0 (by nlinarith)
      have h3 : 2 * ((k : ℝ) / n) = (k + 2) / n + (k - 2) / n := by ring
      have h4 : 1 / (n : ℝ) ≤ (k - 2) / n := div_le_div_of_nonneg_right (by linarith) hn0.le
      linarith
    have h5 : (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by rw [pow_two]; exact hkk)
    have h6 : (k : ℝ) / n ≤ (n : ℝ) ^ (-(2 / 5) : ℝ) := by
      calc (k : ℝ) / n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / n := div_le_div_of_nonneg_right h5 hn0.le
        _ = (n : ℝ) ^ (1 / 2 - 1 : ℝ) := by rw [Real.rpow_sub hn0, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    linarith
  · rw [e0]
    have h1 : (n : ℝ) ^ B ≤ n ^ (B + 1) := pow_le_pow_right₀ hn1 (by omega)
    set x := (n : ℝ) ^ (B + 1) with hx
    have hP4 : (0 : ℝ) < 4 ^ (Δ + 1) := by positivity
    have hP1 : (1 : ℝ) ≤ 4 ^ Δ := one_le_pow₀ (by norm_num)
    have h2 : (1 + x) * (2 * 4 ^ (Δ + 1)) + (n : ℝ) ^ B ≤ (2 * (2 * 4 ^ (Δ + 1)) + 1) * x := by nlinarith
    have h3 : 2 * (n : ℝ) * (n + 1) ^ 5 * (4 ^ Δ * n + 1) ≤ 128 * 4 ^ Δ * n ^ 7 := by
      have k2 : ((n : ℝ) + 1) ^ 5 ≤ (2 * n) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have k3 : 4 ^ Δ * (n : ℝ) + 1 ≤ 2 * 4 ^ Δ * n := by nlinarith
      calc _ ≤ 2 * (n : ℝ) * (2 * n) ^ 5 * (2 * 4 ^ Δ * n) :=
            mul_le_mul (mul_le_mul_of_nonneg_left k2 (by linarith)) k3 (by positivity) (by positivity)
        _ = _ := by ring
    have h4 : (n : ℝ) ^ 7 ≤ x * n ^ 8 := by
      have k1 : (n : ℝ) ^ 7 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right hpB1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 8)]
    set P : ℝ := 4 ^ (4 * Δ + 10) with hP
    have hP0 : 0 < P := by positivity
    calc _ ≤ 2 * (128 * 4 ^ Δ * n ^ 7) + 2 * ((2 * (2 * 4 ^ (Δ + 1)) + 1) * x) *
            (12 * P * (128 * 4 ^ Δ * (n : ℝ) ^ 7) * n) := by
          refine add_le_add (by linarith) ?_
          refine mul_le_mul (mul_le_mul_of_nonneg_left h2 two_pos.le) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hn0.le
      _ ≤ 2 * (128 * 4 ^ Δ * (x * n ^ 8)) + 2 * ((2 * (2 * 4 ^ (Δ + 1)) + 1) * x) *
            (12 * P * (128 * 4 ^ Δ * (n : ℝ) ^ 7) * n) := by
          refine add_le_add ?_ le_rfl
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) two_pos.le
      _ = C * (x * n ^ 8) := by rw [hC]; ring
      _ ≤ n * (x * n ^ 8) := mul_le_mul_of_nonneg_right f9 (by positivity)
      _ = _ := by rw [hx]; ring

end IndepPos
