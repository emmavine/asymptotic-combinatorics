module

public import Jackson.OrdGame

/-! # The numbers of the bipartite clearing phases -/

@[expose] public section

namespace Jackson
open Real

lemma exp_dom : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 2 * x ^ 10 ≤ exp (√x) := by
  have h1 : ∀ᶠ y : ℝ in Filter.atTop, 2 * y ^ 20 ≤ exp y := by
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))
    filter_upwards [this] with y hy
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos y)] at hy; linarith
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max Y 0 ^ 2, fun x hx => ?_⟩
  have x0 : 0 ≤ x := (sq_nonneg _).trans hx
  have h2 : Y ≤ √x := (le_max_left _ _).trans (le_sqrt_of_sq_le hx)
  have h3 := hY _ h2
  rwa [show √x ^ 20 = x ^ 10 by rw [show (20:ℕ) = 2 * 10 by norm_num, pow_mul, sq_sqrt x0]] at h3

set_option maxRecDepth 20000 in
/-- The numerical hypothesis of the local lemma. -/
lemma lll_num {t D : ℕ} {x : ℝ} (hx : (10000000:ℝ) ≤ x) (Dp : (0:ℝ) < D) (Du : (D:ℝ) ≤ 2 * x ^ 10) (x10 : 1 ≤ x ^ 10) (t1 : (t:ℝ) + 1 ≤ 2 * x ^ 200) (tl : x ^ 200 ≤ (t:ℝ)) :
    2 * Real.exp (-((((t + 1 : ℕ) : ℝ) / (2 * D) ^ 2) ^ 2 / (8 * ((t + 1) * (D + 1) : ℕ)))) ≤ 1 / (((t + 1) * (D + 1) * (2 * (D + 1)) : ℕ) + 1 : ℝ) ^ 2 := by
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  have hx' : (1000:ℝ) ≤ x := by linarith
  have up1 : ∀ k : ℕ, 1 ≤ x ^ k := fun k => one_le_pow₀ x1
  push_cast
  have T0 : (0:ℝ) < (t:ℝ) + 1 := by linarith [up1 200]
  have e1 : (((t:ℝ) + 1) / (2 * D) ^ 2) ^ 2 / (8 * ((t + 1) * (D + 1))) = (t + 1) / (128 * D ^ 4 * (D + 1)) := by field_simp; ring
  rw [e1]
  have h1 : x ^ 100 ≤ ((t:ℝ) + 1) / (128 * D ^ 4 * (D + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have a1 : (D:ℝ) ^ 4 ≤ 16 * x ^ 40 := by
      refine (pow_le_pow_left₀ Dp.le Du 4).trans (le_of_eq ?_); ring
    have a2 : (D:ℝ) + 1 ≤ 3 * x ^ 10 := by linarith
    have a3 : 128 * (D:ℝ) ^ 4 * (D + 1) ≤ (128 * (16 * x ^ 40)) * (3 * x ^ 10) := mul_le_mul (by linarith) a2 (by positivity) (by positivity)
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ x ^ 100 by positivity)
    have a5 : x ^ 100 * ((128 * (16 * x ^ 40)) * (3 * x ^ 10)) = 6144 * x ^ 150 := by
      rw [show x ^ 150 = x ^ 100 * (x ^ 40 * x ^ 10) by rw [← pow_add, ← pow_add]]; ring
    have a6 : 10000000 * x ^ 150 ≤ x ^ 200 := by
      rw [show x ^ 200 = x ^ 50 * x ^ 150 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_self_pow₀ x1 (by norm_num))) (by positivity)
    linarith [up1 150]
  have h2 : exp (-(((t:ℝ) + 1) / (128 * D ^ 4 * (D + 1)))) ≤ exp (-(x ^ 100)) := exp_le_exp.2 (by linarith)
  have h3 : (x ^ 100) ^ 5 / (Nat.factorial 5) ≤ exp (x ^ 100) := pow_div_factorial_le_exp _ (by positivity) 5
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (t + 1) * (D + 1) * (2 * (D + 1)) + 1 := ⟨_, rfl⟩
  rw [← hM]
  have M0 : 0 < M := by rw [hM]; positivity
  have M1 : M ≤ x ^ 222 := by
    have a2 : (D:ℝ) + 1 ≤ 3 * x ^ 10 := by linarith
    have a3 : ((t:ℝ) + 1) * (D + 1) ≤ (2 * x ^ 200) * (3 * x ^ 10) := mul_le_mul t1 a2 (by positivity) (by positivity)
    have a4 : ((t:ℝ) + 1) * (D + 1) * (2 * (D + 1)) ≤ ((2 * x ^ 200) * (3 * x ^ 10)) * (2 * (3 * x ^ 10)) := mul_le_mul a3 (by linarith) (by positivity) (by positivity)
    have a5 : ((2 * x ^ 200) * (3 * x ^ 10)) * (2 * (3 * x ^ 10)) = 36 * x ^ 220 := by
      rw [show x ^ 220 = x ^ 200 * (x ^ 10 * x ^ 10) by rw [← pow_add, ← pow_add]]; ring
    have a6 : 1000 * x ^ 220 ≤ x ^ 222 := by
      rw [show x ^ 222 = x ^ 2 * x ^ 220 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_right (hx'.trans (le_self_pow₀ x1 (by norm_num))) (by positivity)
    rw [hM]; linarith [up1 220]
  have h4 : 2 * M ^ 2 ≤ exp (x ^ 100) := by
    have a1 : M ^ 2 ≤ x ^ 444 := by
      refine (pow_le_pow_left₀ M0.le M1 2).trans (le_of_eq ?_); rw [← pow_mul]
    have a2 : (x ^ 100) ^ 5 = x ^ 56 * x ^ 444 := by rw [← pow_mul, ← pow_add]
    have a3 : 1000 ≤ x ^ 56 := by have := le_self_pow₀ x1 (show 56 ≠ 0 by norm_num); linarith
    have a4 : 1000 * x ^ 444 ≤ x ^ 56 * x ^ 444 := mul_le_mul_of_nonneg_right a3 (by positivity)
    rw [a2] at h3
    have a5 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    have a6 : 0 ≤ x ^ 444 := by positivity
    rw [a5, div_le_iff₀ (by norm_num)] at h3
    linarith
  refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma bip_numbers (b : ℕ) {t : ℕ} {x : ℝ} (hx : Scale t x) (hX : (1000000 * (b + 10 : ℝ) ^ 2) ^ 2 ≤ x) (hexp : 2 * x ^ 10 ≤ exp (√x)) :
    ∃ D T₁ T₂ q z cc l : ℕ, D = Dd t + 3 ∧ 0 < D ∧ 0 < t ∧ 2 * lam t ≤ t ∧
      2 * (T₁ + T₂) + z * T₁ + q * T₂ + 2 * (lam t * (2 * (cc + 24 * (z + q)) + 12)) + (b + 1) * (2 * (t + 1)) <
        lam t * (t - 2 * (gg (nxt t) + 26 * lam t)) ∧
      D + (gg (nxt t) + 3) ≤ l ∧ cc + 24 * (z + q) + 4 ≤ l ∧
      2 * (2 * ((b + 2) * (t + 1))) ≤ z * (2 * D) ^ 2 ∧ 2 * ((t + 1) * D) + 2 * ((b + 2) * (t + 1)) ≤ cc * (2 * D) ^ 2 ∧ q ≤ cc ∧
      (1 - 1 / ((2 * D : ℝ) ^ 2)) ^ T₁ * D ≤ 1 ∧ (b + 3) * (q * D + 4 * ((b + 2) * (t + 1))) < q * T₂ ∧
      2 * Real.exp (-((((t + 1 : ℕ) : ℝ) / (2 * D) ^ 2) ^ 2 / (8 * ((t + 1) * (D + 1) : ℕ)))) ≤ 1 / (((t + 1) * (D + 1) * (2 * (D + 1)) : ℕ) + 1 : ℝ) ^ 2 ∧
      26 * lam t + gg (nxt t) ≤ gg t ∧ (T₁ + T₂) + 1 * nxt t + Dd (nxt t) + 1 ≤ 1 * t ∧ Dd t + 1 ≤ 1 * nxt t ∧
      2 * (T₁ + T₂) + 2 * (1 * (t + 1) + Dd t) + 2 * (lam t * 12) + (b + 1) * (2 * (t + 1)) < lam t * (t - 2 * (gg (nxt t) + 26 * lam t)) ∧
      ((b + 1 + 26 * lam t + gg (nxt t) + 7 : ℕ) : ℝ) * (2 * x) ≤ Dd (nxt t) ∧ 2 * x ^ 2 ≤ Dd (nxt t) ∧
      (l : ℝ) * (2 * x) + 2 * x ^ 2 + (T₁ + T₂ : ℕ) + (1 : ℕ) * nxt t + 1 ≤ (1 : ℕ) * (t : ℝ) ∧
      ((1 : ℕ) : ℝ) * (nxt t + 1) + gg (nxt t) + 1 + (1 : ℕ) ≤ x ^ 198 := by
  obtain ⟨tx, n1, n2, D0, D1, D2, D3, g1, g2, g3, l1, l2, -, -, -⟩ := hx
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
  -- the square root of `x`
  obtain ⟨y, hy⟩ : ∃ y, y = √x := ⟨_, rfl⟩
  have xnn : 0 ≤ x := (sq_nonneg _).trans hX
  have y2 : y ^ 2 = x := by rw [hy]; exact sq_sqrt xnn
  have yM : 1000000 * (b + 10 : ℝ) ^ 2 ≤ y := by rw [hy]; exact le_sqrt_of_sq_le hX
  rw [← hy] at hexp
  have b10 : (10:ℝ) ≤ (b:ℝ) + 10 := by linarith
  have bb : (b:ℝ) + 10 ≤ (b + 10) ^ 2 := by nlinarith
  have y1 : 1000000 * (b + 10 : ℝ) ≤ y := by linarith
  have y7 : (10000000:ℝ) ≤ y := by linarith
  have y0 : 0 < y := by linarith
  have yx : y ≤ x := by rw [← y2]; nlinarith
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  -- a uniform way to bound powers
  have small : ∀ k : ℕ, k ≤ 199 → 10000000 * x ^ k ≤ x ^ 200 := fun k hk => by
    have h1 : x ^ k ≤ x ^ 199 := pow_le_pow_right₀ x1 hk
    have h2 : x ^ 200 = x * x ^ 199 := pow_succ' x 199
    have h3 : 10000000 * x ^ 199 ≤ x * x ^ 199 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have up1 : ∀ k : ℕ, 1 ≤ x ^ k := fun k => one_le_pow₀ x1
  have x10 : 10000000 ≤ x ^ 10 := by have := le_self_pow₀ x1 (show 10 ≠ 0 by norm_num); linarith
  obtain ⟨D, hD⟩ : ∃ D, D = Dd t + 3 := ⟨_, rfl⟩
  have Dr : (D:ℝ) = Dd t + 3 := by rw [hD]; push_cast; ring
  have Dl : x ^ 10 ≤ D := by rw [Dr]; linarith
  have Du : (D:ℝ) ≤ 2 * x ^ 10 := by rw [Dr]; linarith
  have Dp : (0:ℝ) < D := by linarith
  have Dn : 0 < D := by exact_mod_cast Dp
  have DD : (0:ℝ) < D * D := by positivity
  have DDu : (D:ℝ) * D ≤ 4 * x ^ 20 := by
    refine (mul_le_mul Du Du Dp.le (by positivity)).trans (le_of_eq ?_); ring
  have DDl : x ^ 20 ≤ (D:ℝ) * D := by
    refine le_trans (le_of_eq ?_) (mul_le_mul Dl Dl (by positivity) Dp.le); ring
  have t0 : (0:ℝ) < t := by rw [tx]; positivity
  have tn : 0 < t := by exact_mod_cast t0
  -- the parameters
  obtain ⟨q, hq⟩ : ∃ q, q = t / (D * D) := ⟨_, rfl⟩
  obtain ⟨e₀, he⟩ : ∃ e₀, e₀ = (b + 2) * (t + 1) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = e₀ / (D * D) + 1 := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc, cc = ((t + 1) * D + e₀) / (D * D) + 1 + q := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = ⌈y⌉₊ := ⟨_, rfl⟩
  obtain ⟨T₁, hT1⟩ : ∃ T₁, T₁ = (2 * D) ^ 2 * y' := ⟨_, rfl⟩
  obtain ⟨T₂, hT2⟩ : ∃ T₂, T₂ = (b + 3) * (D + (4 * e₀ / q + 1)) + 1 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = lam t * (t - 2 * (gg (nxt t) + 26 * lam t)) := ⟨_, rfl⟩
  have er : (e₀:ℝ) = (b + 2) * (t + 1) := by rw [he]; push_cast; ring
  have t1 : (t:ℝ) + 1 ≤ 2 * x ^ 200 := by rw [tx]; linarith [up1 200]
  have eu : (e₀:ℝ) ≤ 2 * (b + 2) * x ^ 200 := by
    rw [er]; have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ (b:ℝ) + 2 by linarith); linarith
  have x200 : x ^ 200 = x ^ 180 * x ^ 20 := by rw [← pow_add]
  have qu : (q:ℝ) ≤ x ^ 180 := by
    rw [hq]; refine (Nat.cast_div_le).trans ?_
    push_cast; rw [div_le_iff₀ DD, tx, x200]
    exact mul_le_mul_of_nonneg_left DDl (by positivity)
  have ql : x ^ 179 ≤ q := by
    have h1 : (t:ℝ) < (q + 1) * (D * D) := by
      have h2 : t < (q + 1) * (D * D) := by
        have := Nat.lt_mul_div_succ t (show 0 < D * D by exact_mod_cast DD)
        rw [← hq] at this; rw [mul_comm]; exact this
      exact_mod_cast h2
    have h2 : (q + 1 : ℝ) * (D * D) ≤ (q + 1) * (4 * x ^ 20) := mul_le_mul_of_nonneg_left DDu (by positivity)
    have h3 : x ^ 180 < 4 * (q + 1) := by
      by_contra hc; push Not at hc
      have h4 : (4 * (q + 1) : ℝ) * x ^ 20 ≤ x ^ 180 * x ^ 20 := mul_le_mul_of_nonneg_right hc (by positivity)
      rw [tx, x200] at h1; linarith
    have h5 : 1000 * x ^ 179 ≤ x ^ 180 := by
      rw [show x ^ 180 = x * x ^ 179 from pow_succ' x 179]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [up1 179]
  have qr : (0:ℝ) < q := by linarith [up1 179]
  have q0 : 0 < q := by exact_mod_cast qr
  have zu : (z:ℝ) ≤ e₀ / (D * D) + 1 := by
    rw [hz]; push_cast; have := Nat.cast_div_le (α := ℝ) (m := e₀) (n := D * D); push_cast at this; linarith
  have yu : (y':ℝ) ≤ 2 * y := by rw [hy']; have := (Nat.ceil_lt_add_one y0.le).le; linarith
  have yl : y ≤ y' := by rw [hy']; exact Nat.le_ceil _
  have T1r : (T₁:ℝ) = 4 * (D * D) * y' := by rw [hT1]; push_cast; ring
  have T1u : (T₁:ℝ) ≤ 32 * x ^ 21 := by
    rw [T1r]
    have h1 : 4 * ((D:ℝ) * D) * y' ≤ (4 * (4 * x ^ 20)) * (2 * x) := mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (by positivity)
    refine h1.trans (le_of_eq ?_); ring
  have zT : (z:ℝ) * T₁ ≤ 8 * e₀ * y + 32 * x ^ 21 := by
    have h1 : (z:ℝ) * T₁ ≤ (e₀ / (D * D) + 1) * T₁ := mul_le_mul_of_nonneg_right zu (Nat.cast_nonneg _)
    have h2 : ((e₀:ℝ) / (D * D) + 1) * T₁ = 4 * e₀ * y' + T₁ := by rw [T1r]; field_simp
    have h3 : 4 * (e₀:ℝ) * y' ≤ 4 * e₀ * (2 * y) := mul_le_mul_of_nonneg_left yu (by positivity)
    linarith
  -- comparison with the bundles
  have key1 : 1000 * (b + 10) ^ 2 * y * x ^ 200 ≤ x * x ^ 200 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← y2, sq y]; exact mul_le_mul_of_nonneg_right (by nlinarith) y0.le
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = x ^ 200 := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have Rl : x * Z / 2 ≤ R := by
    have h0 : ((x:ℝ) - 1) * (x ^ 200 - 56 * x) ≤ R := by
      rw [hR]; push_cast
      have h1 : (t:ℝ) ≤ ((t - 2 * (gg (nxt t) + 26 * lam t) : ℕ) : ℝ) + 2 * (gg (nxt t) + 26 * lam t) := by
        exact_mod_cast (show t ≤ t - 2 * (gg (nxt t) + 26 * lam t) + 2 * (gg (nxt t) + 26 * lam t) by omega)
      have h2 : 0 ≤ x ^ 200 - 56 * x := by have := small 1 (by norm_num); rw [pow_one] at this; linarith
      exact mul_le_mul l1 (by rw [tx] at h1; linarith) h2 (Nat.cast_nonneg _)
    refine le_trans ?_ h0
    have h1 : 56 * x ≤ Z / 8 := by have := small 1 (by norm_num); rw [pow_one, ← hZ] at this; linarith
    rw [← hZ]
    have h2 : (x - 1) * (7 / 8 * Z) ≤ (x - 1) * (Z - 56 * x) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : 8 * Z ≤ x * Z := mul_le_mul_of_nonneg_right (by linarith) Z0.le
    linarith
  rw [← hZ] at key1
  have yZ : 0 < y * Z := mul_pos y0 Z0
  have byZ : (b + 10) * (y * Z) ≤ (b + 10 : ℝ) ^ 2 * (y * Z) := mul_le_mul_of_nonneg_right bb yZ.le
  have ZyZ : 1000000 * Z ≤ y * Z := mul_le_mul_of_nonneg_right (by linarith) Z0.le
  have bZ : (b:ℝ) * Z ≤ b * (y * Z) := mul_le_mul_of_nonneg_left (by linarith) b0
  have b2yZ : (0:ℝ) ≤ b * (y * Z) := by positivity
  have hzT : (z:ℝ) * T₁ ≤ 17 * (b + 2) * (y * Z) := by
    have h1 : 8 * (e₀:ℝ) * y ≤ 8 * (2 * (b + 2) * Z) * y := by rw [hZ]; exact mul_le_mul_of_nonneg_right (by linarith) y0.le
    have h2 := small 21 (by norm_num); rw [← hZ] at h2
    have h3 : 8 * (2 * ((b:ℝ) + 2) * Z) * y = 16 * (b + 2) * (y * Z) := by ring
    linarith
  have qT : (q:ℝ) * T₂ ≤ (b + 3) * (9 * (b + 2) * Z + 2 * Z) := by
    have h1 : (q:ℝ) * T₂ = (b + 3) * (q * D + (q * ((4 * e₀ / q : ℕ) : ℝ) + q)) + q := by rw [hT2]; push_cast; ring
    have h2 : (q:ℝ) * ((4 * e₀ / q : ℕ) : ℝ) ≤ 4 * e₀ := by exact_mod_cast Nat.mul_div_le (4 * e₀) q
    have h3 : (q:ℝ) * D ≤ 2 * x ^ 190 := by
      refine (mul_le_mul qu Du Dp.le (by positivity)).trans (le_of_eq ?_)
      rw [show x ^ 190 = x ^ 180 * x ^ 10 by rw [← pow_add]]; ring
    have h4 := small 190 (by norm_num); have h5 := small 180 (by norm_num)
    rw [← hZ] at h4 h5
    have h6 : (e₀:ℝ) ≤ 2 * (b + 2) * Z := by rw [hZ]; exact eu
    have h7 : (q:ℝ) * D + (q * ((4 * e₀ / q : ℕ) : ℝ) + q) ≤ 8 * (b + 2) * Z + Z := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ (b:ℝ) + 3 by linarith)
    rw [h1]
    have h9 : (0:ℝ) ≤ (b + 3) * ((b + 2) * Z) := by positivity
    have h10 : (q:ℝ) ≤ Z := by linarith
    have h11 : Z ≤ (b + 3) * Z := le_mul_of_one_le_left Z0.le (by linarith)
    linarith
  have hqT : (q:ℝ) * T₂ ≤ (b + 10) ^ 2 * (y * Z) := by
    refine qT.trans ?_
    have h1 : ((b:ℝ) + 3) * (9 * (b + 2) * Z + 2 * Z) ≤ 11 * ((b + 10) ^ 2 * Z) := by nlinarith [mul_nonneg b0 Z0.le, mul_nonneg (mul_nonneg b0 b0) Z0.le]
    have h2 : 11 * ((b + 10 : ℝ) ^ 2 * Z) ≤ (b + 10) ^ 2 * (y * Z) := by
      have := mul_le_mul_of_nonneg_left (show 11 * Z ≤ y * Z by linarith) (show 0 ≤ (b + 10 : ℝ) ^ 2 by positivity); linarith
    linarith
  have T2u : (T₂:ℝ) ≤ x ^ 24 := by
    have h1 : ((4 * e₀ / q : ℕ) : ℝ) ≤ 8 * (b + 2) * x ^ 21 := by
      refine (Nat.cast_div_le).trans ?_
      push_cast; rw [div_le_iff₀ qr]
      have h2 : 8 * (b + 2) * x ^ 21 * x ^ 179 ≤ 8 * (b + 2) * x ^ 21 * q := mul_le_mul_of_nonneg_left ql (by positivity)
      have h3 : x ^ 200 = x ^ 21 * x ^ 179 := by rw [← pow_add]
      rw [h3] at eu; linarith
    have h2 : (T₂:ℝ) = (b + 3) * (D + (((4 * e₀ / q : ℕ) : ℝ) + 1)) + 1 := by rw [hT2]; push_cast; ring
    have h3 : x ^ 10 ≤ x ^ 21 := pow_le_pow_right₀ x1 (by norm_num)
    have h4 : (D:ℝ) + (((4 * e₀ / q : ℕ) : ℝ) + 1) ≤ x * x ^ 21 := by
      have : 10 * (b + 2) * x ^ 21 ≤ x * x ^ 21 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : 0 ≤ (b:ℝ) * x ^ 21 := by positivity
      linarith
    have h5 : ((b:ℝ) + 3) * (D + (((4 * e₀ / q : ℕ) : ℝ) + 1)) ≤ (x / 2) * (x * x ^ 21) := mul_le_mul (by linarith) h4 (by positivity) (by positivity)
    have h6 : (x / 2) * (x * x ^ 21) = x ^ 23 / 2 := by rw [← pow_succ']; ring
    have h7 : x ^ 23 ≤ x ^ 24 := pow_le_pow_right₀ x1 (by norm_num)
    have h8 : x ≤ x ^ 24 := le_self_pow₀ x1 (by norm_num)
    linarith
  -- covered points
  have cu : (cc:ℝ) + 24 * (z + q) ≤ x ^ 192 := by
    have h1 : ((((t + 1) * D + e₀) / (D * D) : ℕ) : ℝ) ≤ 6 * x ^ 190 + 2 * (b + 2) * x ^ 180 := by
      refine (Nat.cast_div_le).trans ?_
      push_cast; rw [div_le_iff₀ DD]
      have h2 : ((t:ℝ) + 1) * D ≤ (2 * x ^ 200) * D := mul_le_mul_of_nonneg_right t1 Dp.le
      have h3 : (2 * x ^ 200) * (D:ℝ) ≤ 2 * x ^ 190 * (D * D) := by
        have : x ^ 200 = x ^ 190 * x ^ 10 := by rw [← pow_add]
        rw [this]
        have := mul_le_mul_of_nonneg_left Dl (show 0 ≤ 2 * x ^ 190 * D by positivity)
        linarith
      have h4 : 2 * ((b:ℝ) + 2) * x ^ 200 ≤ 2 * (b + 2) * x ^ 180 * (D * D) := by
        rw [x200]; have := mul_le_mul_of_nonneg_left DDl (show 0 ≤ 2 * ((b:ℝ) + 2) * x ^ 180 by positivity); linarith
      have h5 : 0 ≤ x ^ 190 * ((D:ℝ) * D) := by positivity
      linarith
    have h2 : (e₀:ℝ) / (D * D) ≤ 2 * (b + 2) * x ^ 180 := by
      rw [div_le_iff₀ DD]
      refine eu.trans ?_
      rw [x200]; have := mul_le_mul_of_nonneg_left DDl (show 0 ≤ 2 * ((b:ℝ) + 2) * x ^ 180 by positivity); linarith
    have h3 : (cc:ℝ) = (((t + 1) * D + e₀) / (D * D) : ℕ) + 1 + q := by rw [hcc]; push_cast; ring
    have h4 : x ^ 180 ≤ x ^ 190 := pow_le_pow_right₀ x1 (by norm_num)
    have h5 : (b:ℝ) * x ^ 180 ≤ b * x ^ 190 := mul_le_mul_of_nonneg_left h4 b0
    have h6 : 1000 * (b + 10) * x ^ 190 ≤ x * x ^ 190 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h7 : x * x ^ 190 ≤ x ^ 192 := by rw [← pow_succ']; exact pow_le_pow_right₀ x1 (by norm_num)
    have h8 := up1 190
    have h9 : 0 ≤ (b:ℝ) * x ^ 190 := by positivity
    linarith
  have lc : (lam t : ℝ) * (2 * (cc + 24 * (z + q)) + 12) ≤ Z / 1000 := by
    have h1 : (lam t : ℝ) * (2 * (cc + 24 * (z + q)) + 12) ≤ x * (14 * x ^ 192) := mul_le_mul l2 (by linarith [up1 192]) (by positivity) x0.le
    have h2 : x * (14 * x ^ 192) = 14 * x ^ 193 := by rw [show x ^ 193 = x * x ^ 192 from pow_succ' x 192]; ring
    have h3 := small 193 (by norm_num); rw [← hZ] at h3
    linarith
  have bt : ((b:ℝ) + 1) * (2 * (t + 1)) ≤ 4 * (b + 1) * Z := by
    have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ (b:ℝ) + 1 by linarith); rw [← hZ] at this; linarith
  have s1 := small 1 (by norm_num); rw [pow_one, ← hZ] at s1
  have s2 := small 2 (by norm_num); rw [← hZ] at s2
  have s5 := small 5 (by norm_num); rw [← hZ] at s5
  have s10 := small 10 (by norm_num); rw [← hZ] at s10
  have s21 := small 21 (by norm_num); rw [← hZ] at s21
  have s24 := small 24 (by norm_num); rw [← hZ] at s24
  have s100 := small 100 (by norm_num); rw [← hZ] at s100
  have s193 := small 193 (by norm_num); rw [← hZ] at s193
  have txZ : (t:ℝ) = Z := by rw [hZ]; exact tx
  have KK1 : 1000 * ((b + 10 : ℝ) ^ 2 * (y * Z)) ≤ x * Z := by linarith
  have x3 : 1000 ≤ x ^ 3 := by have := le_self_pow₀ x1 (show 3 ≠ 0 by norm_num); linarith
  have x52 : 1000 * x ^ 2 ≤ x ^ 5 := by
    rw [show x ^ 5 = x ^ 3 * x ^ 2 by ring]; exact mul_le_mul_of_nonneg_right x3 (sq_nonneg x)
  refine ⟨D, T₁, T₂, q, z, cc, D + (gg (nxt t) + 3) + (cc + 24 * (z + q) + 4), hD, Dn, tn, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (2:ℝ) * lam t ≤ t := by rw [txZ]; linarith
    exact_mod_cast this
  · rw [← hR]
    have : (2:ℝ) * (T₁ + T₂) + z * T₁ + q * T₂ + 2 * (lam t * (2 * (cc + 24 * (z + q)) + 12)) + (b + 1) * (2 * (t + 1)) < R := by linarith
    exact_mod_cast this
  · have h1 : e₀ < D * D * z := by rw [hz]; exact Nat.lt_mul_div_succ _ (Nat.mul_pos Dn Dn)
    rw [← he]
    calc 2 * (2 * e₀) ≤ 4 * (D * D * z) := by omega
      _ = z * (2 * D) ^ 2 := by ring
  · have h1 : (t + 1) * D + e₀ < D * D * (((t + 1) * D + e₀) / (D * D) + 1) := Nat.lt_mul_div_succ _ (Nat.mul_pos Dn Dn)
    rw [← he]
    have h2 : D * D * (((t + 1) * D + e₀) / (D * D) + 1) ≤ D * D * cc := Nat.mul_le_mul_left _ (by rw [hcc]; omega)
    calc 2 * ((t + 1) * D) + 2 * e₀ ≤ 4 * (D * D * cc) := by omega
      _ = cc * (2 * D) ^ 2 := by ring
  · rw [hcc]; exact Nat.le_add_left _ _
  · -- geometric decrease
    have Q0 : (0:ℝ) < (2 * D : ℝ) ^ 2 := by positivity
    have h0 : 0 ≤ 1 - 1 / (2 * D : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one Q0]
      have : (1:ℝ) ≤ 2 * D := by linarith
      exact one_le_pow₀ this
    have h1 : 1 - 1 / (2 * D : ℝ) ^ 2 ≤ exp (-(1 / (2 * D : ℝ) ^ 2)) := by have := add_one_le_exp (-(1 / (2 * D : ℝ) ^ 2)); linarith
    have h2 := pow_le_pow_left₀ h0 h1 T₁
    rw [← exp_nat_mul] at h2
    have h3 : (T₁:ℝ) * -(1 / (2 * D : ℝ) ^ 2) = -y' := by rw [hT1]; push_cast; field_simp
    rw [h3] at h2
    have h4 : (D:ℝ) ≤ exp y' := (Du.trans hexp).trans (exp_le_exp.2 yl)
    calc (1 - 1 / (2 * D : ℝ) ^ 2) ^ T₁ * D ≤ exp (-y') * exp y' := mul_le_mul h2 h4 Dp.le (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  · rw [← he]
    have h2 : 4 * e₀ < q * (4 * e₀ / q + 1) := Nat.lt_mul_div_succ _ q0
    have h3 : (b + 3) * (q * D + 4 * e₀) ≤ (b + 3) * (q * D + q * (4 * e₀ / q + 1)) := Nat.mul_le_mul_left _ (by omega)
    have h4 : q * T₂ = (b + 3) * (q * D + q * (4 * e₀ / q + 1)) + q := by rw [hT2]; ring
    omega
  · -- the local lemma
    exact lll_num (by linarith) Dp Du (by linarith) t1 (by rw [tx])
  · have : (26:ℝ) * lam t + gg (nxt t) ≤ gg t := by
      have : 100 * x ≤ x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) x0.le
      linarith
    exact_mod_cast this
  · have : ((T₁:ℝ) + T₂) + 1 * nxt t + Dd (nxt t) + 1 ≤ 1 * t := by rw [txZ]; linarith
    exact_mod_cast this
  · have h1 : 100 * x ^ 10 ≤ x ^ 100 := by
      rw [show x ^ 100 = x ^ 90 * x ^ 10 by rw [← pow_add]]
      have a2 : x ≤ x ^ 90 := le_self_pow₀ x1 (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : (Dd t : ℝ) + 1 ≤ 1 * nxt t := by linarith
    exact_mod_cast this
  · rw [← hR]
    have : (2:ℝ) * (T₁ + T₂) + 2 * (1 * (t + 1) + Dd t) + 2 * (lam t * 12) + (b + 1) * (2 * (t + 1)) < R := by linarith
    exact_mod_cast this
  · push_cast
    refine le_trans ?_ D2
    have h1 : (b:ℝ) + 1 + 26 * lam t + gg (nxt t) + 7 ≤ 30 * x := by linarith
    refine (mul_le_mul_of_nonneg_right h1 (by linarith)).trans ?_
    have : 30 * x * (2 * x) = 60 * x ^ 2 := by ring
    linarith
  · exact le_trans (by linarith) D2
  · push_cast
    have h1 : (D:ℝ) + (gg (nxt t) + 3) + (cc + 24 * (z + q) + 4) ≤ 2 * x ^ 192 := by
      have a1 : 100 * x ^ 10 ≤ x ^ 192 := by
        rw [show x ^ 192 = x ^ 182 * x ^ 10 by rw [← pow_add]]
        have a2 : x ≤ x ^ 182 := le_self_pow₀ x1 (by norm_num)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have a3 : x ≤ x ^ 10 := le_self_pow₀ x1 (by norm_num)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * x by linarith)
    have h3 : 2 * x ^ 192 * (2 * x) = 4 * x ^ 193 := by rw [show x ^ 193 = x * x ^ 192 from pow_succ' x 192]; ring
    rw [txZ]; linarith
  · push_cast
    have a1 : x ^ 198 = x ^ 98 * x ^ 100 := by rw [← pow_add]
    have a2 : x ≤ x ^ 98 := le_self_pow₀ x1 (by norm_num)
    have a3 := mul_le_mul_of_nonneg_right (show 1000 ≤ x ^ 98 by linarith) (show 0 ≤ x ^ 100 by positivity)
    have a4 : x ≤ x ^ 100 := le_self_pow₀ x1 (by norm_num)
    rw [a1]; linarith

end Jackson
