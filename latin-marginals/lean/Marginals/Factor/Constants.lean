module

public import Marginals.Factor.Common
public import Marginals.Full.Constants

@[expose] public section

/-! # The constants exist -/

namespace Marginals.Factor
open Finset Marginals.Full

/-- Real inequalities behind the integer constants of the absorption. -/
theorem absorption_constants {α h Δ R D : ℝ} (hα : 0 < α) (hα4 : α ≤ 1 / 4) (hh : 50 / α ^ 2 ≤ h)
    (hΔ : Δ ≤ 3 / 2 * (α ^ 2 / 1000) * h + 1) (hΔ0 : 0 ≤ Δ) (hR : R ≤ α / 16 * h + 1) (hD : D ≤ Δ / (2 * (α / 16))) :
    2 * (4 * Δ + D + 1) + 4 * R + Δ < α * h - 1 := by
  have h1 : 50 / α ≤ α * h := by
    have : α * (50 / α ^ 2) ≤ α * h := by gcongr
    calc 50 / α = α * (50 / α ^ 2) := by field_simp
      _ ≤ _ := this
  have h2 : 4 ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
  have h3 : 50 / α = 50 * (1 / α) := by ring
  have h4 : D ≤ 3 / 250 * (α * h) + 8 * (1 / α) := by
    calc D ≤ Δ / (2 * (α / 16)) := hD
      _ ≤ (3 / 2 * (α ^ 2 / 1000) * h + 1) / (2 * (α / 16)) := by gcongr
      _ = _ := by field_simp; ring
  have h5 : 3 / 2 * (α ^ 2 / 1000) * h ≤ 3 / 8000 * (α * h) := by
    have : 0 ≤ α * h := le_trans (by positivity) h1
    calc 3 / 2 * (α ^ 2 / 1000) * h = 3 / 2000 * α * (α * h) := by ring
      _ ≤ 3 / 2000 * (1 / 4) * (α * h) := by gcongr
      _ = _ := by ring
  linarith

set_option maxHeartbeats 1000000 in
theorem constants : Constants := by
  intro a₀ ha₀ ha₀2
  -- the constants which do not depend on `h`
  obtain ⟨b, hb⟩ := exists_nat_ge (160 / a₀)
  have hba : 160 ≤ b * a₀ := by rwa [div_le_iff₀ ha₀] at hb
  have hb320 : (320 : ℝ) ≤ b := by
    have := mul_le_mul_of_nonneg_left ha₀2 (Nat.cast_nonneg (α := ℝ) b); linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hbN : 320 ≤ b := by exact_mod_cast hb320
  obtain ⟨α, hα⟩ : ∃ y : ℝ, y = 1 / (4 * b ^ 2) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hαb : α ≤ 1 / (4 * b) := by
    rw [hα]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hα4 : α ≤ 1 / 1000 := hαb.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  obtain ⟨γ, hγ⟩ : ∃ y : ℝ, y = α ^ 2 / 1000 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγα : γ ≤ α / 1000 := by rw [hγ]; gcongr; nlinarith
  have hγ1 : γ ≤ 1 := by linarith
  obtain ⟨a, ha⟩ : ∃ y : ℝ, y = γ ^ 2 / 5 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have haγ : a ≤ γ / 5 := by rw [ha]; gcongr; nlinarith
  have hγb : γ ≤ 1 / (4 * b) := by linarith
  have h1b : 1 / (4 * (b : ℝ)) = 1 / b / 4 := by field_simp
  have hb1 : 1 / (b : ℝ) ≤ a₀ / 160 := by
    rw [div_le_div_iff₀ hb0 (by norm_num)]; linarith
  have haa : a ≤ a₀ / 2 := by rw [h1b] at hγb; linarith
  obtain ⟨κP, hκP, n₀, hP⟩ := Full.constants a ha0 (by linarith)
  have hlogev := ((isLittleO_log_rpow_atTop one_pos).bound (show 0 < κP / 2 by positivity)).natCast_atTop
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 hlogev
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (50 / α ^ 2)
  refine ⟨min (κP / 2) (1 / (4 * b)), by positivity, n₀ + n₁ + n₂ + 2 * b + 16, fun h hh => ?_⟩
  obtain ⟨P, hPa, hPω, hPv⟩ := hP (2 * h) (by omega)
  -- sizes
  have hh2 : 50 / α ^ 2 ≤ h := hn₂.trans (by exact_mod_cast (by omega : n₂ ≤ h))
  have hh2b : 2 * (b : ℝ) ≤ h := by exact_mod_cast (by omega : 2 * b ≤ h)
  have hh16 : (16 : ℝ) ≤ h := by exact_mod_cast (by omega : 16 ≤ h)
  have hh0 : (0 : ℝ) < h := by linarith
  obtain ⟨n, hn⟩ : ∃ y : ℝ, y = ((2 * h : ℕ) : ℝ) := ⟨_, rfl⟩
  have hn2 : n = 2 * h := by rw [hn]; push_cast; ring
  have hn0 : 0 < n := by rw [hn2]; linarith
  have hlog : 0 < Real.log n := Real.log_pos (by rw [hn2]; linarith)
  have hlogn : 2 * Real.log n ≤ κP * n := by
    have h1 := hn₁ (2 * h) (by omega)
    rw [Real.rpow_one, ← hn, Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hn0.le] at h1
    linarith
  -- the last colours
  obtain ⟨q, hq⟩ : ∃ y : ℕ, y = (2 * h - 1) / b := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ y : ℕ, y = 2 * h - 1 - q := ⟨_, rfl⟩
  have hq1 : q * b ≤ 2 * h - 1 := by rw [hq]; exact Nat.div_mul_le_self _ _
  have hq2 : 2 * h ≤ q * b + b := by
    have h1 := Nat.div_add_mod (2 * h - 1) b
    have h2 := Nat.mod_lt (2 * h - 1) (by omega : 0 < b)
    have h3 : b * ((2 * h - 1) / b) = q * b := by rw [hq, mul_comm]
    omega
  have hq1' : (q : ℝ) * b ≤ n := by
    rw [hn]; exact_mod_cast hq1.trans (Nat.sub_le _ _)
  have hq2' : n ≤ q * b + b := by rw [hn]; exact_mod_cast hq2
  have hqn : (q : ℝ) ≤ n / b := by rwa [le_div_iff₀ hb0]
  have hqn' : n / b - 1 ≤ q := by
    rw [sub_le_iff_le_add, div_le_iff₀ hb0]; linarith
  have hq0 : 0 < q := by
    by_contra hc
    have h1 : q = 0 := by omega
    rw [h1] at hq2; omega
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqle : q ≤ 2 * h - 1 := (Nat.le_mul_of_pos_right q (by omega)).trans hq1
  have hmq : m + q + 1 = 2 * h := by omega
  have hmr : (m : ℝ) = n - 1 - q := by
    have h1 : ((m + q + 1 : ℕ) : ℝ) = n := by rw [hmq, hn]
    push_cast at h1; linarith
  have hnb : n / b ≤ n / 320 := by gcongr
  have hm34 : 3 / 4 * n ≤ m := by rw [hmr, hn2] at *; linarith
  have hm0' : (0 : ℝ) < m := by linarith
  have hm0 : 0 < m := by exact_mod_cast hm0'
  -- the cross target
  obtain ⟨β, hβ⟩ : ∃ y : ℝ, y = (q - (h - 1) * γ) / h := ⟨_, rfl⟩
  have hβh : h * β = q - (h - 1) * γ := by rw [hβ]; field_simp
  have hβq : β ≤ q / h := by
    rw [hβ]; gcongr
    have : 0 ≤ ((h : ℝ) - 1) * γ := mul_nonneg (by linarith) hγ0.le
    linarith
  have hβ2 : β ≤ 2 / b := by
    refine hβq.trans ?_
    rw [div_le_div_iff₀ hh0 hb0]; rw [hn2] at hq1'; linarith
  have hβ1 : 1 / b ≤ β := by
    have h1 : h / b ≤ h * β := by
      rw [hβh]
      have h2 : n / b = 2 * (h / b) := by rw [hn2]; ring
      have h3 : 2 ≤ (h : ℝ) / b := by rw [le_div_iff₀ hb0]; exact hh2b
      have h4 : (h - 1) * γ ≤ h / b / 4 := by
        calc (h - 1) * γ ≤ h * (1 / (4 * b)) := by gcongr; linarith
          _ = _ := by field_simp
      linarith
    have h5 : (h : ℝ) * (1 / b) ≤ h * β := by
      calc (h : ℝ) * (1 / b) = h / b := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_left h5 hh0
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ1
  -- the size of the final part of `P`
  have hPm : n - P.m ≤ n * a / 10 := by
    have h1 := hPv.rest_le
    rw [hPa, ← hn] at h1
    have h2 : 0 ≤ n - P.m := by
      have : P.m < 2 * h := hPv.m_lt
      have : (P.m : ℝ) < n := by rw [hn]; exact_mod_cast this
      linarith
    have h3 : (n - P.m) / n * (1 / a) ≤ 1 / 10 := by
      have h4 : 0 ≤ (n - P.m) / n := by positivity
      have h5 : 0 ≤ 1 / n := by positivity
      have h7 : (n - P.m) / n * (1 + 1 / a) = (n - P.m) / n + (n - P.m) / n * (1 / a) := by ring
      linarith
    have h6 : (n - P.m) / n * (1 / a) = (n - P.m) / (n * a) := by field_simp
    rw [h6, div_le_iff₀ (by positivity)] at h3
    linarith
  have hε : P.ε ≤ a / 10 := by
    have h1 := hPv.rest_ge
    rw [← hn] at h1
    have h2 : P.ε * n ≤ a / 10 * n := by linarith
    exact le_of_mul_le_mul_right h2 hn0
  have hs : P.s ≤ a := by have := hPv.s_le_a; rwa [hPa] at this
  -- the integers of the absorption
  obtain ⟨Δ, hΔ⟩ : ∃ y : ℕ, y = ⌈3 / 2 * γ * h⌉₊ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ y : ℕ, y = ⌈α / 16 * h⌉₊ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ y : ℕ, y = h * Δ / (2 * R) := ⟨_, rfl⟩
  have hΔ1 : 3 / 2 * γ * h ≤ Δ := by rw [hΔ]; exact Nat.le_ceil _
  have hΔ2 : (Δ : ℝ) ≤ 3 / 2 * (α ^ 2 / 1000) * h + 1 := by
    rw [hΔ, hγ]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hR1 : α / 16 * h ≤ R := by rw [hR]; exact Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ α / 16 * h + 1 := by rw [hR]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hR0' : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR1
  have hR0 : 0 < R := by exact_mod_cast hR0'
  have hD1 : (D : ℝ) ≤ Δ / (2 * (α / 16)) := by
    calc (D : ℝ) ≤ ((h * Δ : ℕ) : ℝ) / ((2 * R : ℕ) : ℝ) := by rw [hD]; exact Nat.cast_div_le
      _ = h * Δ / (2 * R) := by push_cast; ring
      _ ≤ h * Δ / (2 * (α / 16 * h)) := by gcongr
      _ = _ := by field_simp
  have habs := absorption_constants hα0 (by linarith) hh2 hΔ2 (Nat.cast_nonneg _) hR2 hD1
  have hκr : α * h ≤ β ^ 2 * h / 4 := by
    have h1 : (1 / (b : ℝ)) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by positivity) hβ1 2
    calc α * h = (1 / (b : ℝ)) ^ 2 * h / 4 := by rw [hα]; field_simp
      _ ≤ _ := by gcongr
  obtain ⟨κ, hκ⟩ : ∃ y : ℕ, y = ⌊β ^ 2 * h / 4⌋₊ := ⟨_, rfl⟩
  have hκ1 : (κ : ℝ) ≤ β ^ 2 * h / 4 := by rw [hκ]; exact Nat.floor_le (by positivity)
  have hκ2 : α * h - 1 < κ := by
    have h1 := Nat.lt_floor_add_one (β ^ 2 * h / 4)
    rw [← hκ] at h1; linarith
  have hαq : α * h - 1 ≤ q := by
    have h1 : α * h ≤ n / b := by
      calc α * h ≤ 1 / (4 * b) * h := by gcongr
        _ ≤ 2 * h / b := by rw [h1b, div_div, one_div, inv_mul_eq_div]; gcongr <;> linarith
        _ = n / b := by rw [hn2]
    linarith
  have ht : ((2 * h : ℕ) : ℝ) ^ 2 * Real.exp (-(4 * b * Real.log n / b)) < 1 / 2 := by
    have e : 4 * b * Real.log n / b = Real.log (n ^ 4) := by rw [Real.log_pow]; field_simp; norm_num
    rw [e, Real.exp_neg, Real.exp_log (by positivity), ← hn]
    have h1 : n ^ 2 * (n ^ 4)⁻¹ = 1 / n ^ 2 := by field_simp
    rw [h1, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h2 : 32 ≤ n := by rw [hn2]; linarith
    have h3 := mul_le_mul h2 h2 (by norm_num) hn0.le
    rw [← sq] at h3; linarith
  have h3bm : 3 / ((b : ℝ) * m) ≤ 4 / (b * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 3 * (b * n) = 4 * b * (3 / 4 * n) := by ring
      _ ≤ 4 * b * m := by gcongr
      _ = _ := by ring
  have h4b : 4 / ((b : ℝ) * n) ≤ a₀ / 40 / n := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hba hn0.le
    linarith
  refine ⟨⟨P, b, q, m, Δ, R, 4 * Δ + D + 1, κ, γ, β, 4 * b * Real.log n⟩, ?_⟩
  constructor
  · exact hPv
  · exact (by omega : 16 ≤ h)
  · exact (by omega : 0 < b)
  · exact hq0
  · exact hm0
  · exact hq1
  · exact hmq
  · -- `m ≤ P.m`
    have h1 : (m : ℝ) ≤ P.m := by
      have h2 : n * a / 10 ≤ n / b := by
        have h3 : a / 10 ≤ 1 / b := by rw [h1b] at hγb; have : 0 < 1 / (b : ℝ) := by positivity
                                       linarith
        calc n * a / 10 = n * (a / 10) := by ring
          _ ≤ n * (1 / b) := by gcongr
          _ = _ := by ring
      rw [hmr]; linarith
    exact_mod_cast h1
  · exact hγ0
  · have h1 : (0 : ℝ) < 1 / b := by positivity
    change γ ≤ β
    rw [h1b] at hγb; linarith
  · change β ≤ 3 / b
    refine hβ2.trans ?_
    gcongr; norm_num
  · change ((h : ℝ) - 1) * γ + h * β = q
    rw [hβh]; ring
  · change 0 < 4 * (b : ℝ) * Real.log n
    positivity
  · change 4 * (b : ℝ) * Real.log n * (min (κP / 2) (1 / (4 * b)) / Real.log ((2 * h : ℕ) : ℝ)) ≤ 1
    rw [← hn]
    calc _ = 4 * (b : ℝ) * min (κP / 2) (1 / (4 * b)) := by field_simp
      _ ≤ 4 * b * (1 / (4 * b)) := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  · exact ht
  · change P.a / ((2 * h : ℕ) : ℝ) + 3 / ((b : ℝ) * m) ≤ a₀ / ((2 * h : ℕ) : ℝ)
    rw [hPa, ← hn]
    have h1 : a / n ≤ a₀ / 2 / n := by gcongr
    have h2 : a₀ / n = a₀ / 2 / n + a₀ / 2 / n := by ring
    have h3 : a₀ / 40 / n ≤ a₀ / 2 / n := by gcongr; norm_num
    linarith
  · change min (κP / 2) (1 / (4 * (b : ℝ))) / Real.log ((2 * h : ℕ) : ℝ) + 3 / ((b : ℝ) * m) ≤ P.ω
    rw [hPω, ← hn]
    have h1 : min (κP / 2) (1 / (4 * (b : ℝ))) / Real.log n ≤ κP / 2 / Real.log n := by gcongr; exact min_le_left _ _
    have h2 : a₀ / 40 / n ≤ κP / 2 / Real.log n := by
      rw [div_le_div_iff₀ hn0 hlog]
      have := mul_le_mul_of_nonneg_right ha₀2 hlog.le
      linarith
    have h3 : κP / Real.log n = κP / 2 / Real.log n + κP / 2 / Real.log n := by ring
    linarith
  · change 1 / (h : ℝ) ≤ P.ω
    rw [hPω, ← hn, div_le_div_iff₀ hh0 hlog]
    rw [hn2] at hlogn ⊢; linarith
  · change P.s ≤ γ
    linarith
  · -- `corr_ge`
    change 2304 / γ ^ 4 + 1 ≤ 18 / (P.ε * P.s ^ 2)
    have hε0 := hPv.eps_pos
    have hs0 := hPv.s_pos
    have h1 : P.ε * P.s ^ 2 ≤ γ ^ 4 / 250 := by
      have h2 : P.s ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hs0.le hs 2
      calc P.ε * P.s ^ 2 ≤ a / 10 * a ^ 2 := mul_le_mul hε h2 (by positivity) (by positivity)
        _ ≤ 1 / 10 * (γ ^ 2 / 5) ^ 2 := by rw [← ha]; gcongr; linarith
        _ = _ := by ring
    have h3 : 18 / (γ ^ 4 / 250) ≤ 18 / (P.ε * P.s ^ 2) := by gcongr
    have h4 : 18 / (γ ^ 4 / 250) = 4500 / γ ^ 4 := by field_simp; norm_num
    have h5 : 1 ≤ 1 / γ ^ 4 := by rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hγ0.le hγ1
    have h6 : 2304 / γ ^ 4 + 1 / γ ^ 4 ≤ 4500 / γ ^ 4 := by rw [← add_div]; gcongr; norm_num
    linarith
  · -- `cost`
    change 2 / (b : ℝ) * (1 + β / q * (((2 * h : ℕ) : ℝ) / a₀)) + 3 / ((b : ℝ) * m) * (((2 * h : ℕ) : ℝ) / a₀) ≤ 1 / 10
    rw [← hn]
    have h1 : β / q ≤ 2 / n := by
      rw [div_le_div_iff₀ hq0' hn0, hn2]
      rw [le_div_iff₀ hh0] at hβq; linarith
    have h2 : β / q * (n / a₀) ≤ 2 / a₀ := by
      calc _ ≤ 2 / n * (n / a₀) := by gcongr
        _ = _ := by field_simp
    have h3 : 3 / ((b : ℝ) * m) * (n / a₀) ≤ 1 / 40 := by
      calc _ ≤ a₀ / 40 / n * (n / a₀) := mul_le_mul_of_nonneg_right (h3bm.trans h4b) (by positivity)
        _ = _ := by field_simp
    have h4 : 2 / (b : ℝ) ≤ a₀ / 80 := by
      have : 2 / (b : ℝ) = 2 * (1 / b) := by ring
      linarith
    have h5 : 2 / (b : ℝ) * (1 + β / q * (n / a₀)) ≤ a₀ / 80 * (1 + 2 / a₀) := by gcongr
    have h6 : a₀ / 80 * (1 + 2 / a₀) = a₀ / 80 + 1 / 40 := by field_simp; ring
    linarith
  · exact hΔ1
  · exact hκ1
  · exact hR0
  · change 8 * Δ * R + h * Δ < 2 * (4 * Δ + D + 1) * R
    have h1 : h * Δ < 2 * R * (D + 1) := by rw [hD]; exact Nat.lt_mul_div_succ (h * Δ) (by omega)
    have e : 2 * (4 * Δ + D + 1) * R = 8 * Δ * R + 2 * R * (D + 1) := by ring
    omega
  · change 4 * Δ + D + 1 + Δ + 2 * R < q
    have h1 : ((4 * Δ + D + 1 + Δ + 2 * R : ℕ) : ℝ) < q := by
      push_cast
      have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      linarith
    exact_mod_cast h1
  · change 2 * (4 * Δ + D + 1) + 4 * R + Δ < κ
    have h1 : ((2 * (4 * Δ + D + 1) + 4 * R + Δ : ℕ) : ℝ) < κ := by push_cast; linarith
    exact_mod_cast h1

end Marginals.Factor
