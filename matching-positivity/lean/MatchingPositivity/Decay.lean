module

public import MatchingPositivity.DecayBound

/-! # Uniform exponential decay: assembly -/

@[expose] public section


open Finset Real

namespace MatchingPositivity

noncomputable def AA (n d k : ℕ) : ℝ :=
  PowerSeries.coeff k (genF (1 / (d : ℝ) - 1) (1 / d) (n - k + 1) (n * d - k + 1 - n))

noncomputable def VV (n d k : ℕ) : ℝ :=
  ((n * d).choose k : ℝ) / ((n * d - n).choose k : ℝ) ^ 2 * AA n d k ^ 2

lemma log_diff_le {a b : ℝ} (ha : 0 < 1 + a) (hb : 0 < 1 + b) (h : 0 ≤ (b - a) * a) :
    log (1 + b) - log (1 + a) ≤ b - a := by
  rw [← log_div hb.ne' ha.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one ha.ne', div_le_iff₀ ha]; nlinarith

/-- the two pieces of the logarithm at the radius `u` -/
noncomputable def GG (n k d σ u : ℝ) : ℝ :=
  (n - k) * log (1 + σ * u) + (n * (d - 1) - k) * log (1 - σ * u / (d - 1))

noncomputable def QQ (n k d u : ℝ) : ℝ :=
  (n * d * log (n * d) + k * log k - (n * d - k) * log (n * d - k)) / 2 +
    (n * (d - 1) - k) * log (n * (d - 1) - k) - n * (d - 1) * log (n * (d - 1)) -
    k * log (u * d / (d - 1))

lemma exponent_eq {n k d σ u : ℝ} (hd : 3 ≤ d) (hσ : σ ^ 2 = 1) (hk : 0 < k) (hkn : k ≤ n)
    (hu : 0 < u) (hu1 : u ≤ 1) (hu2 : u ^ 2 = (d - 1) * k / (n * d - k)) :
    QQ n k d u - GG n k d σ u = n * ee d σ u ∧ n * xx d u = k := by
  have hn : 0 < n := hk.trans_le hkn
  have hD : 0 < d - 1 := by linarith
  have hd0 : 0 < d := by linarith
  have hNk : 0 < n * d - k := by nlinarith
  have hS : 0 < n * (d - 1) - k := by nlinarith
  have hσ' : -1 ≤ σ ∧ σ ≤ 1 := abs_le.1 (by rw [← sq_le_one_iff_abs_le_one, hσ])
  have hs1 : -1 ≤ σ * u ∧ σ * u ≤ 1 := by constructor <;> nlinarith
  have hp : 0 < d - 1 + σ * u := by linarith
  have hm : 0 < d - 1 - σ * u := by linarith
  have e1 : d - 1 + u ^ 2 = (d - 1) * (n * d) / (n * d - k) := by
    have := hNk.ne'
    rw [hu2, eq_div_iff this, add_mul, div_mul_cancel₀ _ this]; ring
  have hx : n * xx d u = k := by
    rw [xx, e1, hu2]; field_simp
  refine ⟨?_, hx⟩
  have hx1 : n * (d - xx d u) = n * d - k := by rw [mul_sub, hx]
  have hx2 : n * (d - 1 - xx d u) = n * (d - 1) - k := by rw [mul_sub, hx]
  have hx3 : n * (1 - xx d u) = n - k := by rw [mul_sub, hx, mul_one]
  have l1 : log (d - 1 + u ^ 2) = log (d - 1) + (log n + log d) - log (n * d - k) := by
    rw [e1, log_div (by positivity) hNk.ne', log_mul hD.ne' (by positivity), log_mul hn.ne' hd0.ne']
  have l2 : 2 * log u = log (d - 1) + log k - log (n * d - k) := by
    rw [← log_mul hD.ne' hk.ne', ← log_div (by positivity) hNk.ne', ← hu2, log_pow]; norm_num
  have l3 : log (d - 1 - σ * u) + log (d - 1 + σ * u) =
      log (d - 1) + log d + log (n * (d - 1) - k) - log (n * d - k) := by
    rw [← log_mul hm.ne' hp.ne', ← log_mul hD.ne' hd0.ne', ← log_mul (by positivity) hS.ne',
      ← log_div (by positivity) hNk.ne']
    congr 1
    have : (d - 1 - σ * u) * (d - 1 + σ * u) = (d - 1) ^ 2 - u ^ 2 := by
      linear_combination (-u ^ 2) * hσ
    have h' := hNk.ne'
    rw [this, hu2, eq_div_iff h', sub_mul, div_mul_cancel₀ _ h']; ring
  have l4 : log (n * d) = log n + log d := log_mul hn.ne' hd0.ne'
  have l5 : log (n * (d - 1)) = log n + log (d - 1) := log_mul hn.ne' hD.ne'
  have l6 : log (u * d / (d - 1)) = log u + log d - log (d - 1) := by
    rw [log_div (by positivity) hD.ne', log_mul hu.ne' hd0.ne']
  have l7 : log (1 - σ * u / (d - 1)) = log (d - 1 - σ * u) - log (d - 1) := by
    rw [← log_div hm.ne' hD.ne']; congr 1; field_simp
  have e : n * ee d σ u = -(n * d - k) / 2 * log (d - 1) - n * (d - 2) / 2 * log (d - 1 + u ^ 2) +
      (n * (d - 1) - k) * log (d - 1 + σ * u) - (n - k) * log (1 + σ * u) := by
    rw [ee, ← hx1, ← hx2, ← hx3]; ring
  rw [e, QQ, GG, l1, l4, l5, l6, l7]
  linear_combination (-(n * (d - 1) - k)) * l3 - k / 2 * l2

/-- a slightly smaller radius costs at most a constant -/
lemma GG_shift {n k d σ u u₀ : ℝ} (hd : 3 ≤ d) (hσ : σ = 1 ∨ σ = -1) (hk : 0 < k) (hkn : k ≤ n)
    (hu0 : 0 < u₀) (huu : u₀ < u) (hu1 : u ≤ 1) (hu1' : u < 1 ∨ n = k) (hD : k * (u - u₀) ≤ 1) :
    GG n k d σ u - GG n k d σ u₀ ≤ 1 := by
  have hn : 0 < n := hk.trans_le hkn
  have hd1 : 2 ≤ d - 1 := by linarith
  have hS : 0 < n * (d - 1) - k := by nlinarith
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsu : ∀ v : ℝ, 0 < v → v < 1 → 0 < 1 + σ * v := by
    intro v h0 h1; rcases hσ with rfl | rfl <;> linarith
  have hsd : ∀ v : ℝ, 0 < v → v ≤ 1 → 0 < 1 + -(σ * v / (d - 1)) := by
    intro v h0 h1
    have : v / (d - 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 : 0 < v / (d - 1) := by positivity
    rw [mul_div_assoc]
    rcases hσ with rfl | rfl <;> linarith
  have a1 : (n - k) * (log (1 + σ * u) - log (1 + σ * u₀)) ≤ (n - k) * (σ * u - σ * u₀) := by
    rcases hu1' with h | h
    · refine mul_le_mul_of_nonneg_left (log_diff_le (hsu _ hu0 (by linarith))
        (hsu _ (by linarith) h) ?_) (by linarith)
      have : (σ * u - σ * u₀) * (σ * u₀) = (σ * σ) * ((u - u₀) * u₀) := by ring
      rw [this, hσ2, one_mul]; exact mul_nonneg (by linarith) hu0.le
    · rw [h, sub_self, zero_mul, zero_mul]
  have a2 : (n * (d - 1) - k) * (log (1 + -(σ * u / (d - 1))) - log (1 + -(σ * u₀ / (d - 1)))) ≤
      (n * (d - 1) - k) * (-(σ * u / (d - 1)) - -(σ * u₀ / (d - 1))) := by
    refine mul_le_mul_of_nonneg_left (log_diff_le (hsd _ hu0 (by linarith))
      (hsd _ (by linarith) hu1) ?_) hS.le
    have : (-(σ * u / (d - 1)) - -(σ * u₀ / (d - 1))) * -(σ * u₀ / (d - 1)) =
      (σ * σ) * ((u - u₀) * u₀) / (d - 1) ^ 2 := by field_simp; ring
    rw [this, hσ2, one_mul]
    exact div_nonneg (mul_nonneg (by linarith) hu0.le) (by positivity)
  have a3 : (n - k) * (σ * u - σ * u₀) +
      (n * (d - 1) - k) * (-(σ * u / (d - 1)) - -(σ * u₀ / (d - 1))) =
      -(σ * (1 - 1 / (d - 1)) * (k * (u - u₀))) := by field_simp; ring
  have a4 : -(σ * (1 - 1 / (d - 1)) * (k * (u - u₀))) ≤ 1 := by
    have h1 : 0 < 1 / (d - 1) := by positivity
    have h2 : 1 / (d - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h3 : 0 ≤ k * (u - u₀) := mul_nonneg hk.le (by linarith)
    rcases hσ with rfl | rfl <;> nlinarith
  simp only [GG, sub_eq_add_neg (1 : ℝ)]
  linarith

lemma AA_bound {n d k : ℕ} (hd : 3 ≤ d) (hk : 0 < k) (hkn : k ≤ n) {u : ℝ} (hu : 0 < u)
    (hu1 : u ≤ 1) (hu1' : u < 1 ∨ n = k) (hu2 : u ^ 2 = ((d : ℝ) - 1) * k / (n * d - k)) :
    |AA n d k| ≤ 2 * (k + 1) * exp (2 - rate d * k - QQ n k d u - k * log (u * d / (d - 1))) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hD : 0 < (d : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  set q : ℝ := ((d : ℝ) - 1) / d with hq
  have hq0 : 0 < q := by positivity
  set β : ℝ := 1 / (d : ℝ) with hβ
  have hβ0 : 0 < β := by positivity
  have hqβ : β - 1 = -q := by rw [hq, hβ]; field_simp; ring
  set u₀ : ℝ := k / (k + 1) * u with hu₀
  have hfr : (k : ℝ) / (k + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hu00 : 0 < u₀ := by positivity
  have huu : u₀ < u := by rw [hu₀]; nlinarith
  have hu01 : u₀ < 1 := by linarith
  set r₀ : ℝ := u₀ / q with hr₀
  have hr0 : 0 < r₀ := by positivity
  have hqr : q * r₀ = u₀ := by rw [hr₀]; field_simp
  have hβr : β * r₀ = u₀ / (d - 1) := by rw [hr₀, hq, hβ]; field_simp
  have hβr1 : u₀ / ((d : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hD (by norm_num)]; linarith
  set S : ℕ := n * d - n - k with hS
  have hSle : n + k ≤ n * d := by nlinarith
  have hS' : (S : ℝ) = n * (d - 1) - k := by
    rw [hS, Nat.sub_sub, Nat.cast_sub hSle]; push_cast; ring
  have hs : n * d - k + 1 - n = S + 1 := by omega
  have hnk : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hkn
  set B : ℝ := 1 - rate d * k - QQ n k d u with hB
  -- the bound on the exponent
  have hG : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → -GG n k d σ u₀ ≤ B := by
    intro σ hσ
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨h1, h2⟩ := exponent_eq hd' hσ2 hk' hkn' hu hu1 hu2
    have h3 := ee_le hd' hσ2 hu.le hu1
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 hn0
    have h5 : k * (u - u₀) ≤ 1 := by
      have : (k : ℝ) * (u - u₀) = k / (k + 1) * u := by rw [hu₀]; field_simp; ring
      rw [this]; linarith
    have h6 := GG_shift hd' hσ hk' hkn' hu00 huu hu1
      (hu1'.imp id fun h => by exact_mod_cast h) h5
    have h7 : (n : ℝ) * -(rate d * xx d u) = -(rate d * k) := by rw [← h2]; ring
    linarith
  -- Cauchy's estimate
  have hev : Ev (genF (β - 1) β (n - k + 1) (S + 1))
      (fun w => (1 - ((β - 1 : ℝ) : ℂ) * w)⁻¹ ^ (n - k + 1) * (1 - (β : ℂ) * w)⁻¹ ^ (S + 1))
      (1 / q) := by
    refine ((Ev.lin_inv ?_).pow _).mul ((Ev.lin_inv ?_).pow _)
    · rw [hqβ, abs_neg, abs_of_pos hq0]; exact (mul_one_div_cancel hq0.ne').le
    · rw [abs_of_pos hβ0, mul_one_div, div_le_one hq0, hq, hβ]
      gcongr; linarith
  have hr1 : r₀ < 1 / q := by rw [hr₀]; gcongr
  have hsup : ∀ w : ℂ, ‖w‖ = r₀ →
      ‖(1 - ((β - 1 : ℝ) : ℂ) * w)⁻¹ ^ (n - k + 1) * (1 - (β : ℂ) * w)⁻¹ ^ (S + 1)‖ ≤
        2 * (k + 1) * exp B := by
    intro w hw
    have h1 : (1 : ℂ) - ((β - 1 : ℝ) : ℂ) * w = 1 + (q : ℂ) * w := by rw [hqβ]; push_cast; ring
    rw [h1, pow_succ, pow_succ]
    have h2 := circle_bound hq0 hβ0 hr0 (by rw [hqr]; exact hu01) (by rw [hβr]; linarith)
      (n - k) S hw (B := B) (by
        have := hG 1 (Or.inl rfl)
        rw [hqr, hβr, hnk, hS']; simpa [GG] using this) (by
        have := hG (-1) (Or.inr rfl)
        rw [hqr, hβr, hnk, hS']; simpa [GG, sub_eq_add_neg, neg_div] using this)
    have n1 : ‖(1 + (q : ℂ) * w)⁻¹‖ ≤ k + 1 := by
      rw [norm_inv]
      have h3 : 1 / ((k : ℝ) + 1) ≤ ‖1 + (q : ℂ) * w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-((q : ℂ) * w))
        rw [sub_neg_eq_add, norm_neg, norm_mul, hw, norm_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hq0, hqr] at this
        have h4 : 1 / ((k : ℝ) + 1) = 1 - k / (k + 1) := by field_simp; ring
        have h5 : u₀ ≤ k / (k + 1) := by rw [hu₀]; exact mul_le_of_le_one_right (by positivity) hu1
        linarith
      calc _ ≤ (1 / ((k : ℝ) + 1))⁻¹ := inv_anti₀ (by positivity) h3
        _ = _ := by rw [one_div, inv_inv]
    have n2 : ‖(1 - (β : ℂ) * w)⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have h3 : 1 / (2 : ℝ) ≤ ‖1 - (β : ℂ) * w‖ := by
        have := norm_sub_norm_le (1 : ℂ) ((β : ℂ) * w)
        rw [norm_mul, hw, norm_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hβ0, hβr] at this
        linarith
      calc _ ≤ (1 / (2 : ℝ))⁻¹ := inv_anti₀ (by positivity) h3
        _ = _ := by norm_num
    have e : (1 + (q : ℂ) * w)⁻¹ ^ (n - k) * (1 + (q : ℂ) * w)⁻¹ *
        ((1 - (β : ℂ) * w)⁻¹ ^ S * (1 - (β : ℂ) * w)⁻¹) =
        ((1 + (q : ℂ) * w)⁻¹ ^ (n - k) * (1 - (β : ℂ) * w)⁻¹ ^ S) *
          ((1 + (q : ℂ) * w)⁻¹ * (1 - (β : ℂ) * w)⁻¹) := by ring
    rw [e, norm_mul, norm_mul (1 + (q : ℂ) * w)⁻¹]
    calc _ ≤ exp B * ((k + 1) * 2) := by gcongr
      _ = _ := by ring
  have hC := hev.cauchy hr0 hr1 hsup k
  rw [AA, hs]
  refine hC.trans ?_
  -- replace the radius
  have hr : r₀ ^ k = (k / (k + 1) : ℝ) ^ k * (u * d / (d - 1)) ^ k := by
    rw [← mul_pow]; congr 1; rw [hr₀, hu₀, hq]; field_simp
  have hpos : 0 < u * d / ((d : ℝ) - 1) := by positivity
  have h8 : (u * d / ((d : ℝ) - 1)) ^ k = exp (k * log (u * d / (d - 1))) := by
    rw [exp_nat_mul, exp_log hpos]
  have h9 : exp (-1) ≤ (k / (k + 1) : ℝ) ^ k := by
    have h10 : ((k + 1) / k : ℝ) ^ k ≤ exp 1 := by
      have h14 : ((k + 1) / k : ℝ) ≤ exp (1 / k) := by
        have := add_one_le_exp (1 / (k : ℝ))
        refine le_trans (le_of_eq ?_) this
        field_simp; ring
      calc _ ≤ exp (1 / k) ^ k := pow_le_pow_left₀ (by positivity) h14 k
        _ = _ := by rw [← exp_nat_mul]; congr 1; field_simp
    have h11 : (k / (k + 1) : ℝ) ^ k = (((k + 1) / k : ℝ) ^ k)⁻¹ := by rw [← inv_pow, inv_div]
    rw [h11, exp_neg]
    exact inv_anti₀ (by positivity) h10
  rw [hr, h8, div_le_iff₀ (by positivity)]
  have e2 : exp (2 - rate d * k - QQ n k d u - k * log (u * d / (d - 1))) =
      exp B * exp 1 * (exp (k * log (u * d / (d - 1))))⁻¹ := by
    rw [← exp_neg, ← exp_add, ← exp_add]; congr 1; rw [hB]; ring
  rw [e2]
  have h12 : 1 ≤ exp 1 * (k / (k + 1) : ℝ) ^ k := by
    calc (1 : ℝ) = exp 1 * exp (-1) := by rw [← exp_add]; simp
      _ ≤ _ := by gcongr
  have h13 : exp (k * log (u * d / ((d : ℝ) - 1))) ≠ 0 := (exp_pos _).ne'
  calc 2 * ((k : ℝ) + 1) * exp B = 2 * (k + 1) * exp B * 1 := by ring
    _ ≤ 2 * (k + 1) * exp B * (exp 1 * (k / (k + 1) : ℝ) ^ k) := by gcongr
    _ = _ := by field_simp

lemma choose_ratio {n d k : ℕ} (hd : 3 ≤ d) (hkn : k ≤ n) (hk : 0 < k) (u : ℝ) :
    ((n * d).choose k : ℝ) / ((n * d - n).choose k : ℝ) ^ 2 ≤
      exp (5 + log (k + 1) / 2 + 2 * (QQ n k d u + k * log (u * d / (d - 1)))) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : n * 3 ≤ n * d := Nat.mul_le_mul_left _ hd
  set S : ℕ := n * d - n - k with hS
  set M : ℕ := n * d - n with hM
  set L : ℕ := n * d - k with hL
  have hS' : (S : ℝ) = n * (d - 1) - k := by
    rw [hS, Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  have hM' : (M : ℝ) = n * (d - 1) := by rw [hM, Nat.cast_sub (by omega)]; push_cast; ring
  have hL' : (L : ℝ) = n * d - k := by rw [hL, Nat.cast_sub (by omega)]; push_cast; ring
  have e : ((n * d).choose k : ℝ) / (M.choose k : ℝ) ^ 2 =
      exp (log (n * d).factorial + log k.factorial - log L.factorial +
        2 * (log S.factorial - log M.factorial)) := by
    rw [exp_add, exp_sub, exp_add, two_mul, exp_add, exp_sub]
    have f : ∀ m : ℕ, exp (log m.factorial) = m.factorial := fun m => exp_log (by positivity)
    simp only [f]
    rw [Nat.cast_choose ℝ (show k ≤ n * d by omega), Nat.cast_choose ℝ (show k ≤ M by omega)]
    rw [show M - k = S by omega, show n * d - k = L from rfl]
    have p1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have p2 : (L.factorial : ℝ) ≠ 0 := by positivity
    have p3 : (S.factorial : ℝ) ≠ 0 := by positivity
    have p4 : (M.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [e, exp_le_exp]
  have b1 := (log_factorial_bounds (n * d)).2
  have b2 := (log_factorial_bounds k).2
  have b3 := (log_factorial_bounds L).1
  have b4 := (log_factorial_bounds S).2
  have b5 := (log_factorial_bounds M).1
  have c1 : log (((n * d : ℕ) : ℝ) + 1) ≤ log 2 + log ((L : ℝ) + 1) := by
    rw [← log_mul (by norm_num) (by positivity)]
    refine log_le_log (by positivity) ?_
    have : n * d + 1 ≤ 2 * (L + 1) := by omega
    exact_mod_cast this
  have c2 : log ((S : ℝ) + 1) ≤ log ((M : ℝ) + 1) := by
    refine log_le_log (by positivity) ?_
    have : S + 1 ≤ M + 1 := by omega
    exact_mod_cast this
  have c3 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  rw [hS'] at b4 c2
  rw [hM'] at b5 c2
  rw [hL'] at b3 c1
  push_cast at b1 c1
  unfold st at b1 b2 b3 b4 b5
  unfold QQ
  rw [hS', hM', hL'] at *
  push_cast
  linarith

theorem VV_decay {d : ℕ} (hd : 3 ≤ d) : ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ n k : ℕ, k ≤ n → VV n d k ≤ C * ρ ^ k := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc := rate_pos hd'
  -- absorb the polynomial factor
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ k : ℕ, ((k : ℝ) + 1) ^ 3 * exp (-rate d) ^ k ≤ C := by
    have h0 : |exp (-rate d)| < 1 := by rw [abs_of_pos (exp_pos _), exp_lt_one_iff]; linarith
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 h0
    have h2 := (h1.comp (Filter.tendsto_add_atTop_nat 1)).mul_const (exp (-rate d))⁻¹
    obtain ⟨C, hC⟩ := h2.bddAbove_range
    refine ⟨C, fun k => ?_⟩
    have := hC ⟨k, rfl⟩
    refine le_trans (le_of_eq ?_) this
    simp only [Function.comp]; push_cast
    rw [pow_succ (exp (-rate d)) k]
    have := (exp_pos (-rate d)).ne'
    field_simp
  have hC0 : 1 ≤ C := by simpa using hC 0
  refine ⟨4 * exp 9 * C, exp (-rate d), by positivity, exp_pos _, by
    rw [exp_lt_one_iff]; linarith, fun n k hkn => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : VV n d 0 = 1 := by simp [VV, AA, genF, lin_inv]
    rw [this, pow_zero, mul_one]
    have : 1 ≤ exp 9 := one_le_exp (by norm_num)
    nlinarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hNk : (0 : ℝ) < n * d - k := by nlinarith
  have hD : 0 < (d : ℝ) - 1 := by linarith
  set y : ℝ := ((d : ℝ) - 1) * k / (n * d - k) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one hNk]; nlinarith
  have hu2 : √y ^ 2 = y := sq_sqrt hy0.le
  have hu1' : √y < 1 ∨ n = k := by
    rcases Nat.lt_or_ge k n with h | h
    · left
      have h' : (k : ℝ) < n := by exact_mod_cast h
      have : y < 1 := by rw [hy, div_lt_one hNk]; nlinarith
      rw [sqrt_lt' one_pos]; simpa using this
    · right; omega
  have hA := AA_bound hd hk hkn (sqrt_pos.2 hy0) (sqrt_le_one.2 hy1) hu1' hu2
  have hR := choose_ratio hd hkn hk (√y)
  have hA2 : AA n d k ^ 2 ≤ (2 * (k + 1) *
      exp (2 - rate d * k - QQ n k d √y - k * log (√y * d / (d - 1)))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  calc VV n d k ≤ exp (5 + log (k + 1) / 2 + 2 * (QQ n k d √y + k * log (√y * d / (d - 1)))) *
        (2 * (k + 1) * exp (2 - rate d * k - QQ n k d √y - k * log (√y * d / (d - 1)))) ^ 2 := by
        unfold VV; gcongr
    _ = 4 * exp 9 * ((k + 1) ^ 2 * exp (log (k + 1) / 2) * exp (-rate d * k)) *
          exp (-rate d * k) := by
        rw [mul_pow, mul_pow, ← exp_nat_mul]
        have : ∀ a b c d' e' : ℝ, a * (2 ^ 2 * b ^ 2 * c) = 4 * b ^ 2 * (a * c) := by intros; ring
        rw [this _ _ _ 0 0, ← exp_add]
        have : 4 * exp 9 * (((k : ℝ) + 1) ^ 2 * exp (log (k + 1) / 2) * exp (-rate d * k)) *
          exp (-rate d * k) = 4 * ((k : ℝ) + 1) ^ 2 * (exp 9 * exp (log (k + 1) / 2) *
            exp (-rate d * k) * exp (-rate d * k)) := by ring
        rw [this, ← exp_add, ← exp_add, ← exp_add]
        congr 2; push_cast; ring
    _ ≤ 4 * exp 9 * C * exp (-rate d) ^ k := by
        have e1 : exp (-rate d * k) = exp (-rate d) ^ k := by rw [← exp_nat_mul]; congr 1; ring
        have e2 : exp (log ((k : ℝ) + 1) / 2) ≤ k + 1 := by
          calc _ ≤ exp (log ((k : ℝ) + 1)) := by
                rw [exp_le_exp]; have : 0 ≤ log ((k : ℝ) + 1) := log_nonneg (by linarith)
                linarith
            _ = _ := exp_log (by positivity)
        rw [e1]
        have e3 : ((k : ℝ) + 1) ^ 2 * exp (log (k + 1) / 2) * exp (-rate d) ^ k ≤ C := by
          refine le_trans ?_ (hC k)
          rw [pow_succ _ 2]; gcongr
        gcongr

end MatchingPositivity
