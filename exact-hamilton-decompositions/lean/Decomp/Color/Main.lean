module

public import Decomp.Color.Statement
public import Decomp.Color.Covariance
public import Decomp.Color.Symmetry
public import Decomp.Color.Influence

@[expose] public section

/-!
# The colouring lemma: choice of the constants

`c₁ = min (β / 2) (1 / 10)`, `R ≥ (max A C + 3) / c₁`; for the deviation `μ = η / (8 (2 R + 1))`, `M = ⌈n ^ μ⌉`, and a moment of
order `2 ^ (k + 1)` with `2 ^ k` of the order of `n ^ (μ / 2)`.
-/

noncomputable section

namespace Decomp.Color

open Finset Function ArcMarginals Decomp.Prob Filter

/-! ### Large `n` -/

lemma ev_pow (K : ℝ) {u v : ℝ} (h : u < v) : ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ u ≤ (n : ℝ) ^ v := by
  have h1 := (tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h1.eventually_ge_atTop K, eventually_gt_atTop 0] with n hn h0
  have h0' : (0 : ℝ) < n := by exact_mod_cast h0
  have h2 : (n : ℝ) ^ v = (n : ℝ) ^ (v - u) * (n : ℝ) ^ u := by rw [← Real.rpow_add h0']; congr 1; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

lemma ev_log (K : ℝ) (hK : 0 ≤ K) {v : ℝ} (h : 0 < v) : ∀ᶠ n : ℕ in atTop, K * Real.log n ≤ (n : ℝ) ^ v := by
  filter_upwards [ev_pow (K * (2 / v)) (show v / 2 < v by linarith), eventually_gt_atTop 0] with n hn h0
  have h0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := Real.log_le_rpow_div h0' (half_pos h)
  refine le_trans ?_ hn
  calc K * Real.log n ≤ K * ((n : ℝ) ^ (v / 2) / (v / 2)) := mul_le_mul_of_nonneg_left h1 hK
    _ = _ := by field_simp

/-- What we use about `n` for the first properties. -/
structure Large (β K ε c₁ : ℝ) (R n : ℕ) : Prop where
  big : 8 ≤ n
  density : K * (n : ℝ) ^ (-β) ≤ 1 / 64
  base : 4 * R * K * (n : ℝ) ^ (-β) + R * ((n : ℝ) ^ ε + 1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-c₁)
  rounds : R + 1 ≤ n

lemma ev_large {β K ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hε1 : ε < 1 / 10) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, Large β K ε (min (β / 2) (1 / 10)) R n := by
  have h1 : min (β / 2) (1 / 10) < β := (min_le_left _ _).trans_lt (by linarith)
  have h2 : min (β / 2) (1 / 10) ≤ (1 / 10 : ℝ) := min_le_right _ _
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (R + 1), ev_pow (64 * K) (show -β < 0 by linarith),
    ev_pow (2 * (4 * R * K)) (neg_lt_neg h1), ev_pow (2 * (2 * R)) (show ε - 1 / 4 < -min (β / 2) (1 / 10) by linarith)]
    with n h8 hR e1 e2 e3
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨h8, ?_, ?_, hR⟩
  · rw [Real.rpow_zero] at e1; linarith
  · have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn hε.le
    have h4 : (n : ℝ) ^ (ε - 1 / 4) = (n : ℝ) ^ ε * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add (by linarith)]; congr 1
    have h5 : (R : ℝ) * ((n : ℝ) ^ ε + 1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ R * (2 * (n : ℝ) ^ ε) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      gcongr; linarith
    rw [h4] at e3
    linarith

section Fixed

variable {V E κ Λ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ] {R : ℕ} {q : V × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1}
  {G : OGraph V E} {a n : ℕ} {β K ε c₁ : ℝ}

/-- The base of the failure probability. -/
lemma base_le (hL : Large β K ε c₁ R n) (hε : 0 ≤ ε) (hp1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ Fintype.card κ)
    (ha : (a : ℝ) ≤ K * (n : ℝ) ^ (-β) * Fintype.card κ) {t : ℕ} (ht : (t : ℝ) ≤ (n : ℝ) ^ ε + 1) :
    4 * a * R * (Fintype.card κ : ℝ)⁻¹ + t * R * √(Fintype.card κ : ℝ)⁻¹ ≤ (n : ℝ) ^ (-c₁) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by have := hL.big; omega : 0 < n)
  have hp0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h1 : (a : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤ K * (n : ℝ) ^ (-β) := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hp0]
  have h2 : √(Fintype.card κ : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h3 : ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le]; congr 1; norm_num
    rw [h3]
    exact inv_anti₀ (by positivity) hp1
  refine le_trans ?_ hL.base
  refine add_le_add ?_ ?_
  · calc _ = 4 * R * (a * (Fintype.card κ : ℝ)⁻¹) := by ring
      _ ≤ 4 * R * (K * (n : ℝ) ^ (-β)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  · rw [mul_comm (R : ℝ)]
    gcongr

lemma rpow_neg_pow (hn : (0 : ℝ) < n) (c : ℝ) (R : ℕ) : ((n : ℝ) ^ (-c)) ^ R = (n : ℝ) ^ (-(c * R)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; ring

/-- (L3), with some margin. -/
lemma fail_le (hL : Large β K ε c₁ R n) (hε : 0 ≤ ε) (hG : G.DegLE a) (hp1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ Fintype.card κ)
    (ha : (a : ℝ) ≤ K * (n : ℝ) ^ (-β) * Fintype.card κ) {A : ℝ} (hA : A + 1 ≤ c₁ * R) (e : E) :
    (space R E q q0 q1).prob (fun ω => colour G (props ω) e = none) ≤ (n : ℝ) ^ (-(A + 1)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := hL.big; omega : 1 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have h1 := prob_uncoloured (q0 := q0) (q1 := q1) (R := R) hG {e}
  simp only [mem_singleton, forall_eq, card_singleton, one_mul, Nat.cast_one] at h1
  refine h1.trans ?_
  have h2 := base_le (t := 1) hL hε hp1 ha (by push_cast; linarith [Real.rpow_nonneg hn.le ε])
  rw [Nat.cast_one, one_mul] at h2
  refine (pow_le_pow_left₀ (by positivity) h2 R).trans ?_
  rw [rpow_neg_pow hn]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

/-- (L6). -/
lemma many_le (hL : Large β K ε c₁ R n) (hε : 0 ≤ ε) (hG : G.DegLE a) (hp1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ Fintype.card κ)
    (ha : (a : ℝ) ≤ K * (n : ℝ) ^ (-β) * Fintype.card κ) {C : ℝ} (hC : C + 1 ≤ c₁ * R) (S : Finset E)
    (hS : (#S : ℝ) ≤ (n : ℝ) ^ C) : (space R E q q0 q1).prob
      (fun ω => ⌈(n : ℝ) ^ ε⌉₊ ≤ #{e ∈ S | colour G (props ω) e = none}) ≤ Real.exp (-(n : ℝ) ^ ε) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := hL.big; omega : 1 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hL.big
  set t := ⌈(n : ℝ) ^ ε⌉₊ with ht
  have h0 : (space R E q q0 q1).prob (fun ω => t ≤ #{e ∈ S | colour G (props ω) e = none}) ≤
      (space R E q q0 q1).prob (fun ω => ∃ T ∈ S.powersetCard t, ∀ e ∈ T, colour G (props ω) e = none) := by
    refine FinProd.prob_mono _ fun ω h => ?_
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h
    exact ⟨T, mem_powersetCard.mpr ⟨fun e he => (mem_filter.mp (hT he)).1, hTc⟩, fun e he => (mem_filter.mp (hT he)).2⟩
  refine h0.trans ((prob_many hG S t).trans ?_)
  have h2 := base_le (t := t) hL hε hp1 ha (Nat.ceil_lt_add_one (by positivity)).le
  have h3 : (#S : ℝ) * (4 * a * R * (Fintype.card κ : ℝ)⁻¹ + t * R * √(Fintype.card κ : ℝ)⁻¹) ^ R ≤ Real.exp (-1) := by
    calc _ ≤ (n : ℝ) ^ C * ((n : ℝ) ^ (-c₁)) ^ R := by gcongr
      _ = (n : ℝ) ^ (C - c₁ * R) := by rw [rpow_neg_pow hn, ← Real.rpow_add hn]; congr 1
      _ ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = (n : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      _ = _ := (Real.exp_neg 1).symm
  refine (pow_le_pow_left₀ (by positivity) h3 t).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith [Nat.le_ceil ((n : ℝ) ^ ε)])

lemma degree_le (hL : Large β K ε c₁ R n) (ha : (a : ℝ) ≤ K * (n : ℝ) ^ (-β) * Fintype.card κ) :
    (a : ℝ) ≤ Fintype.card κ / 64 := by
  have := mul_le_mul_of_nonneg_right hL.density (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
  linarith

/-- (L5). -/
lemma pair_ge (hL : Large β K ε c₁ R n) (hG : G.DegLE a) (hp1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ Fintype.card κ)
    (ha : (a : ℝ) ≤ K * (n : ℝ) ^ (-β) * Fintype.card κ) (e : E) {c c' : κ} (hc : c ≠ c')
    (hf : (space R E q q0 q1).prob (fun ω => colour G (props ω) e = none) ≤ 1 / 8) :
    3 / (4 * Fintype.card κ : ℝ) ≤ (space R E q q0 q1).prob fun ω =>
      colour G (props ω) e = some c ∧ ∀ f, G.Adj e f → colour G (props ω) f ≠ some c' := by
  classical
  have hp0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hp2 : (2 : ℝ) ≤ Fintype.card κ := by
    refine le_trans ?_ hp1
    have h8 : (4 : ℝ) ≤ n := by exact_mod_cast (by have := hL.big; omega : 4 ≤ n)
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
  have h1 := prob_second (q0 := q0) (q1 := q1) (R := R) G hG e hc
  have h2 := prob_colour (q0 := q0) (q1 := q1) (R := R) G e c
  have h3 := sum_prob (space R E q q0 q1) (univ : Finset Bool)
    (fun b ω => bif b then colour G (props ω) e = some c ∧ ∃ f, G.Adj e f ∧ colour G (props ω) f = some c'
      else colour G (props ω) e = some c ∧ ∀ f, G.Adj e f → colour G (props ω) f ≠ some c') (fun ω => colour G (props ω) e = some c)
    (fun ω b _ h => by cases b <;> exact h.1)
    (fun ω h => by
      by_cases h4 : ∃ f, G.Adj e f ∧ colour G (props ω) f = some c'
      · exact ⟨true, mem_univ _, h, h4⟩
      · exact ⟨false, mem_univ _, h, fun f hf hfc => h4 ⟨f, hf, hfc⟩⟩)
    (fun ω b _ b' _ h h' => by
      cases b <;> cases b'
      · rfl
      · obtain ⟨f, hf, hfc⟩ := h'.2; exact absurd hfc (h.2 f hf)
      · obtain ⟨f, hf, hfc⟩ := h.2; exact absurd hfc (h'.2 f hf)
      · rfl)
  rw [Fintype.sum_bool] at h3
  simp only [cond_true, cond_false] at h3
  set x := (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c ∧ ∃ f, G.Adj e f ∧ colour G (props ω) f = some c')
  set z := (space R E q q0 q1).prob (fun ω => colour G (props ω) e = some c)
  have h4 : 7 / 8 / (Fintype.card κ : ℝ) ≤ z := by rw [h2]; gcongr; linarith
  have hz : 0 ≤ z := FinProd.prob_nonneg _ _
  have ha' := degree_le hL ha
  have h5 : x ≤ z / 8 := by
    have h6 : ((Fintype.card κ : ℝ) - 1) * x ≤ ((Fintype.card κ : ℝ) - 1) * (z / 8) := by
      refine h1.trans ?_
      have : 4 * (a : ℝ) ≤ ((Fintype.card κ : ℝ) - 1) / 8 := by linarith
      calc _ ≤ ((Fintype.card κ : ℝ) - 1) / 8 * z := mul_le_mul_of_nonneg_right this hz
        _ = _ := by ring
    exact le_of_mul_le_mul_left h6 (by linarith)
  have h7 : 3 / (4 * Fintype.card κ : ℝ) ≤ 7 / 8 * (7 / 8 / (Fintype.card κ : ℝ)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hp0]; nlinarith
  linarith

lemma four_mul_le (hL : Large β K ε c₁ R n) (hp2 : (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ (2 : ℝ))
    (ha : (a : ℝ) ≤ K * (n : ℝ) ^ (-β) * Fintype.card κ) : 4 * a + 1 ≤ n ^ 3 := by
  have h1 := degree_le hL ha
  have h2 : (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hp2
  have h3 : a ≤ n ^ 2 := by
    have h0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
    have h3 : (Fintype.card κ : ℝ) / 64 ≤ Fintype.card κ := by linarith
    have : (a : ℝ) ≤ (n : ℝ) ^ 2 := h1.trans (h3.trans h2)
    exact_mod_cast this
  have h4 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by have := hL.big; omega)
  calc 4 * a + 1 ≤ 5 * n ^ 2 := by omega
    _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (by have := hL.big; omega)
    _ = n ^ 3 := by ring

end Fixed

/-! ### The deviation for large `n` -/

/-- The product of the two bounds for the influences is a polynomial in `M`. -/
lemma bounds_le (R M : ℕ) : bound₁ R M * bound₂ R M ≤
    2 * (3 * (R + 1)) ^ R * ((R + 4 * R ^ 2) * (3 * (R + 1)) ^ R + 2 * R + 1) * (M + 1) ^ (2 * R + 1) := by
  have h1 : 1 + confDeg R M ≤ 3 * (R + 1) * (M + 1) := by unfold confDeg; nlinarith [Nat.zero_le (R * M)]
  have h2 : (1 + confDeg R M) ^ R ≤ (3 * (R + 1)) ^ R * (M + 1) ^ R := by rw [← mul_pow]; exact Nat.pow_le_pow_left h1 R
  have h3 : 1 ≤ (M + 1) ^ (R + 1) := Nat.one_le_pow _ _ (by omega)
  have h4 : M * (1 + confDeg R M) ^ R ≤ (3 * (R + 1)) ^ R * (M + 1) ^ (R + 1) := by
    calc _ ≤ (M + 1) * ((3 * (R + 1)) ^ R * (M + 1) ^ R) := Nat.mul_le_mul (by omega) h2
      _ = _ := by ring
  have h5 : bound₁ R M ≤ 2 * (3 * (R + 1)) ^ R * (M + 1) ^ R := by unfold bound₁; rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h2
  have h6 : bound₂ R M ≤ ((R + 4 * R ^ 2) * (3 * (R + 1)) ^ R + 2 * R + 1) * (M + 1) ^ (R + 1) := by
    unfold bound₂
    have h7 := Nat.mul_le_mul_left (R + 4 * R ^ 2) h4
    have h8 := Nat.mul_le_mul_left (2 * R + 1) h3
    calc _ = (R + 4 * R ^ 2) * (M * (1 + confDeg R M) ^ R) + (2 * R + 1) * 1 := by ring
      _ ≤ (R + 4 * R ^ 2) * ((3 * (R + 1)) ^ R * (M + 1) ^ (R + 1)) + (2 * R + 1) * (M + 1) ^ (R + 1) := Nat.add_le_add h7 h8
      _ = _ := by ring
  calc _ ≤ (2 * (3 * (R + 1)) ^ R * (M + 1) ^ R) * (((R + 4 * R ^ 2) * (3 * (R + 1)) ^ R + 2 * R + 1) * (M + 1) ^ (R + 1)) :=
        Nat.mul_le_mul h5 h6
    _ = _ := by rw [show 2 * R + 1 = R + (R + 1) by omega, pow_add]; ring

/-- What we use about `n` for the deviation, with `μ = η / (8 (2 R + 1))`. -/
structure LargeDev (β K C η μ B : ℝ) (R n : ℕ) : Prop where
  load : 2 * R * K * (n : ℝ) ^ (-β) ≤ Real.exp (-1)
  log : (2 * C + 9 + 6 * R) * Real.log n ≤ (n : ℝ) ^ (μ / 2)
  half : 2 * (n : ℝ) ^ (μ / 4) ≤ (n : ℝ) ^ (μ / 2)
  small : 32 * B * (n : ℝ) ^ (-(η / 8)) ≤ Real.exp (-1)

lemma ev_largeDev {β K C η μ B : ℝ} (hβ : 0 < β) (hC : 0 < C) (hη : 0 < η) (hμ : 0 < μ) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, LargeDev β K C η μ B R n := by
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  filter_upwards [ev_pow (2 * R * K / Real.exp (-1)) (show -β < 0 by linarith),
    ev_log (2 * C + 9 + 6 * R) (by positivity) (half_pos hμ), ev_pow 2 (show μ / 4 < μ / 2 by linarith),
    ev_pow (32 * B / Real.exp (-1)) (show -(η / 8) < 0 by linarith)] with n h1 h2 h3 h4
  refine ⟨?_, h2, h3, ?_⟩
  · rwa [Real.rpow_zero, div_mul_eq_mul_div, div_le_one he] at h1
  · rwa [Real.rpow_zero, div_mul_eq_mul_div, div_le_one he] at h4

section Fixed

variable {V E κ Λ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ] {R : ℕ} {q : V × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1}
  {G : OGraph V E} {a n : ℕ} {β K ε c₁ : ℝ}

/-- (L8). -/
theorem deviation_le {C η μ : ℝ} (hC : 0 < C) (hη : 0 < η) (hμ : 0 < μ) (hμη : μ * (2 * R + 1) = η / 8) (hL : Large β K ε c₁ R n)
    (hD : LargeDev β K C η μ (3 ^ (2 * R + 1) * (2 * (3 * (R + 1)) ^ R * ((R + 4 * R ^ 2) * (3 * (R + 1)) ^ R + 2 * R + 1) : ℕ)) R n)
    (hG : G.DegLE a) (hp2 : (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ (2 : ℝ)) (ha : (a : ℝ) ≤ K * (n : ℝ) ^ (-β) * Fintype.card κ)
    (c : κ) (φ : V → State → Λ → Prop) (S : Finset V) (w : V → ℝ) (hS : (#S : ℝ) ≤ (n : ℝ) ^ C)
    (hw : ∑ x ∈ S, w x ^ 2 ≤ (n : ℝ) ^ (-η)) :
    (space R E q q0 q1).prob (fun ω => (n : ℝ) ^ (-η / 4) / 2 <
      |wsum S w (Active G c φ) ω - (space R E q q0 q1).expect (wsum S w (Active G c φ))|) ≤ Real.exp (-(n : ℝ) ^ (μ / 4)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := hL.big; omega : 1 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hp0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hap : a ≤ Fintype.card κ := by
    have := degree_le hL ha
    exact_mod_cast (by linarith : (a : ℝ) ≤ Fintype.card κ)
  have ha3 := four_mul_le hL hp2 ha
  -- the order of the moment
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (Real.one_le_rpow hn1 (half_pos hμ).le) (one_lt_two (α := ℝ))
  set M := ⌈(n : ℝ) ^ μ⌉₊ with hM
  have hM1 : (n : ℝ) ^ μ ≤ M := Nat.le_ceil _
  have hM2 : ((M : ℝ) + 1) ≤ 3 * (n : ℝ) ^ μ := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ μ by positivity)).le
    have h2 : 1 ≤ (n : ℝ) ^ μ := Real.one_le_rpow hn1 hμ.le
    linarith
  -- the number of variables that are read
  have hs : ((2 * a * ((4 * a + 1) ^ R * R) + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (4 + 3 * R : ℝ) := by
    have h1 : 2 * a * ((4 * a + 1) ^ R * R) + 1 ≤ n ^ (4 + 3 * R) := by
      have h2 : (4 * a + 1) ^ R ≤ (n ^ 3) ^ R := Nat.pow_le_pow_left ha3 R
      have h3 : 1 ≤ n ^ 3 * (n ^ 3) ^ R := Nat.mul_pos (Nat.pos_of_ne_zero (by have := hL.big; positivity))
        (Nat.pos_of_ne_zero (by have := hL.big; positivity))
      calc _ ≤ n ^ 3 * ((n ^ 3) ^ R * R) + n ^ 3 * (n ^ 3) ^ R :=
            Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ h2)) h3
        _ = (R + 1) * (n ^ 3 * (n ^ 3) ^ R) := by ring
        _ ≤ n * (n ^ 3 * (n ^ 3) ^ R) := Nat.mul_le_mul_right _ hL.rounds
        _ = _ := by rw [← pow_mul]; ring
    calc _ ≤ ((n ^ (4 + 3 * R) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by rw [Nat.cast_pow, ← Real.rpow_natCast]; push_cast; rfl
  -- the exceptional event
  have hbad : (space R E q q0 q1).prob (fun ω => ¬ Good G S M (props ω)) * max 1 (#S * (n : ℝ) ^ (4 + 3 * R : ℝ)) ^ 2 ^ k ≤ 1 := by
    have h1 : (space R E q q0 q1).prob (fun ω => ¬ Good G S M (props ω)) ≤ (n : ℝ) ^ (C + 5 + 3 * R) * Real.exp (-(n : ℝ) ^ μ) := by
      refine (prob_bad hG S M).trans ?_
      have h2 : (#(near G R S) : ℝ) ≤ (n : ℝ) ^ C * (n : ℝ) ^ (3 + 3 * R : ℝ) := by
        have h3 : #(near G R S) ≤ #S * n ^ (3 + 3 * R) := by
          refine (card_near hG S).trans (Nat.mul_le_mul_left _ ?_)
          have h2 : (4 * a + 1) ^ R ≤ (n ^ 3) ^ R := Nat.pow_le_pow_left ha3 R
          calc _ = 4 * a * (4 * a + 1) ^ R := by ring
            _ ≤ n ^ 3 * (n ^ 3) ^ R := Nat.mul_le_mul (by omega) h2
            _ = _ := by rw [← pow_mul]; ring
        calc (#(near G R S) : ℝ) ≤ #S * ((n : ℝ) ^ (3 + 3 * R)) := by exact_mod_cast h3
          _ ≤ (n : ℝ) ^ C * (n : ℝ) ^ (3 + 3 * R) := by gcongr
          _ = _ := by rw [← Real.rpow_natCast]; push_cast; rfl
      have h3 : 2 * a * R * (Fintype.card κ : ℝ)⁻¹ ≤ Real.exp (-1) := by
        refine le_trans ?_ hD.load
        have h4 : (a : ℝ) * (Fintype.card κ : ℝ)⁻¹ ≤ K * (n : ℝ) ^ (-β) := by rwa [← div_eq_mul_inv, div_le_iff₀ hp0]
        calc _ = 2 * R * (a * (Fintype.card κ : ℝ)⁻¹) := by ring
          _ ≤ 2 * R * (K * (n : ℝ) ^ (-β)) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = _ := by ring
      have h5 : (2 * a * R * (Fintype.card κ : ℝ)⁻¹) ^ (M + 1) ≤ Real.exp (-(n : ℝ) ^ μ) := by
        refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        push_cast; linarith
      calc _ ≤ (n : ℝ) ^ C * (n : ℝ) ^ (3 + 3 * R : ℝ) * (n : ℝ) ^ (2 : ℝ) * Real.exp (-(n : ℝ) ^ μ) := by gcongr
        _ = _ := by rw [← Real.rpow_add hn, ← Real.rpow_add hn]; congr 2; ring
    have h2 : max 1 (#S * (n : ℝ) ^ (4 + 3 * R : ℝ)) ≤ (n : ℝ) ^ (C + 4 + 3 * R) := by
      refine max_le (Real.one_le_rpow hn1 (by positivity)) ?_
      calc _ ≤ (n : ℝ) ^ C * (n : ℝ) ^ (4 + 3 * R : ℝ) := by gcongr
        _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
    have h3 : max 1 (#S * (n : ℝ) ^ (4 + 3 * R : ℝ)) ^ 2 ^ k ≤ Real.exp ((C + 4 + 3 * R) * Real.log n * (n : ℝ) ^ (μ / 2)) := by
      refine (pow_le_pow_left₀ (by positivity) h2 _).trans ?_
      rw [Real.rpow_def_of_pos hn, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have h4 : 0 ≤ Real.log n * (C + 4 + 3 * R) := mul_nonneg (Real.log_nonneg hn1) (by positivity)
      push_cast
      calc (2 : ℝ) ^ k * (Real.log n * (C + 4 + 3 * R)) ≤ (n : ℝ) ^ (μ / 2) * (Real.log n * (C + 4 + 3 * R)) :=
            mul_le_mul_of_nonneg_right hk1 h4
        _ = _ := by ring
    calc _ ≤ (n : ℝ) ^ (C + 5 + 3 * R) * Real.exp (-(n : ℝ) ^ μ) * Real.exp ((C + 4 + 3 * R) * Real.log n * (n : ℝ) ^ (μ / 2)) :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = Real.exp (Real.log n * (C + 5 + 3 * R) + (C + 4 + 3 * R) * Real.log n * (n : ℝ) ^ (μ / 2) - (n : ℝ) ^ μ) := by
          rw [Real.rpow_def_of_pos hn (C + 5 + 3 * R), ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have h4 : (n : ℝ) ^ μ = (n : ℝ) ^ (μ / 2) * (n : ℝ) ^ (μ / 2) := by rw [← Real.rpow_add hn]; congr 1; ring
          have h5 : 1 ≤ (n : ℝ) ^ (μ / 2) := Real.one_le_rpow hn1 (half_pos hμ).le
          have h6 : 0 ≤ Real.log n * (C + 5 + 3 * R) := mul_nonneg (Real.log_nonneg hn1) (by positivity)
          have h7 := mul_le_mul_of_nonneg_right hD.log (by linarith : 0 ≤ (n : ℝ) ^ (μ / 2))
          have h8 := mul_le_mul_of_nonneg_left h5 h6
          rw [h4]
          linarith
  -- conclusion
  refine (deviation hG hap c φ S w M k (σ := (n : ℝ) ^ (-η)) (by positivity) (by positivity) hw hs hbad).trans ?_
  have hB : ((bound₁ R M : ℝ) * bound₂ R M) ≤
      (3 ^ (2 * R + 1) * (2 * (3 * (R + 1)) ^ R * ((R + 4 * R ^ 2) * (3 * (R + 1)) ^ R + 2 * R + 1) : ℕ)) * (n : ℝ) ^ (η / 8) := by
    have h1 : ((bound₁ R M * bound₂ R M : ℕ) : ℝ) ≤ ((2 * (3 * (R + 1)) ^ R * ((R + 4 * R ^ 2) * (3 * (R + 1)) ^ R + 2 * R + 1) *
        (M + 1) ^ (2 * R + 1) : ℕ) : ℝ) := by exact_mod_cast bounds_le R M
    have h2 : ((M : ℝ) + 1) ^ (2 * R + 1) ≤ 3 ^ (2 * R + 1) * (n : ℝ) ^ (η / 8) := by
      refine (pow_le_pow_left₀ (by positivity) hM2 _).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ μ), ← Real.rpow_mul hn.le]
      congr 2; push_cast; exact hμη
    rw [Nat.cast_mul, Nat.cast_mul _ ((M + 1) ^ (2 * R + 1))] at h1
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ)
      (2 * (3 * (R + 1)) ^ R * ((R + 4 * R ^ 2) * (3 * (R + 1)) ^ R + 2 * R + 1)))
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact h3.trans_eq (by ring)
  set B : ℝ := 3 ^ (2 * R + 1) * (2 * (3 * (R + 1)) ^ R * ((R + 4 * R ^ 2) * (3 * (R + 1)) ^ R + 2 * R + 1) : ℕ) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hk3 : ((2 : ℝ) ^ k) ^ 2 ≤ (n : ℝ) ^ (η / 8) := by
    calc ((2 : ℝ) ^ k) ^ 2 ≤ ((n : ℝ) ^ (μ / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hk1 2
      _ = (n : ℝ) ^ μ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by
          rw [← hμη]; exact le_mul_of_one_le_right hμ.le (by linarith [Nat.cast_nonneg (α := ℝ) R]))
  have hδ : ((n : ℝ) ^ (-η / 4) / 2) ^ 2 = (n : ℝ) ^ (-(η / 2)) / 4 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 2 <;> [(push_cast; ring); norm_num]
  have hratio : 8 * (2 ^ k) ^ 2 * (bound₁ R M * bound₂ R M * (n : ℝ) ^ (-η)) / ((n : ℝ) ^ (-η / 4) / 2) ^ 2 ≤ Real.exp (-1) := by
    rw [hδ, div_le_iff₀ (by positivity)]
    calc 8 * ((2 : ℝ) ^ k) ^ 2 * (bound₁ R M * bound₂ R M * (n : ℝ) ^ (-η)) ≤
          8 * (n : ℝ) ^ (η / 8) * (B * (n : ℝ) ^ (η / 8) * (n : ℝ) ^ (-η)) := by gcongr
      _ = 32 * B * ((n : ℝ) ^ (η / 8) * (n : ℝ) ^ (η / 8) * (n : ℝ) ^ (-η)) / 4 := by ring
      _ ≤ 32 * B * ((n : ℝ) ^ (-(η / 8)) * (n : ℝ) ^ (-(η / 2))) / 4 := by
          rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn]
          have := Real.rpow_le_rpow_of_exponent_le hn1 (show η / 8 + η / 8 + -η ≤ -(η / 8) + -(η / 2) by linarith)
          gcongr
      _ = 32 * B * (n : ℝ) ^ (-(η / 8)) * ((n : ℝ) ^ (-(η / 2)) / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD.small (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hratio _).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (n : ℝ) ^ (μ / 2) ≤ 2 * 2 ^ k := by rw [pow_succ] at hk2; linarith
  push_cast
  linarith [hD.half]

end Fixed

/-- **The colouring lemma** holds. -/
theorem colouringLemma : ColouringLemma := by
  intro β K A C ε hβ hK hA hC hε hε1
  set c₁ := min (β / 2) (1 / 10) with hc₁
  have hc0 : 0 < c₁ := lt_min (by linarith) (by norm_num)
  set R := ⌈(max A C + 1) / c₁⌉₊ with hR
  have hR1 : max A C + 1 ≤ c₁ * R := by
    have := Nat.le_ceil ((max A C + 1) / c₁)
    rwa [div_le_iff₀ hc0, mul_comm] at this
  refine ⟨R, covConst R, 3 * R, fun η hη => ?_⟩
  set μ := η / (8 * (2 * R + 1)) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμη : μ * (2 * R + 1) = η / 8 := by rw [hμ]; field_simp
  refine ⟨μ / 4, by linarith, ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((ev_large (K := K) hβ hε hε1 R).and
    (ev_largeDev (K := K) (B := 3 ^ (2 * R + 1) * (2 * (3 * (R + 1)) ^ R * ((R + 4 * R ^ 2) * (3 * (R + 1)) ^ R + 2 * R + 1) : ℕ))
      hβ hC hη hμ0 R))
  refine ⟨n₀, fun n hn => ?_⟩
  intro V E κ Λ _ _ _ _ _ _ _ _ _ G a q q0 q1 hG hp1 hp2 ha
  classical
  obtain ⟨hL, hD⟩ := hn₀ n hn
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hL.big
  have hn0 : (0 : ℝ) < n := by linarith
  have hap : a ≤ Fintype.card κ := by
    have := degree_le hL ha
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)] : (a : ℝ) ≤ Fintype.card κ)
  have hfail (e : E) := fail_le (q0 := q0) (q1 := q1) hL hε.le hG hp1 ha (A := A) (by linarith [le_max_left A C]) e
  have hstep : 4 * (n : ℝ) ^ (-(A + 1)) ≤ (n : ℝ) ^ (-A) := by
    have h1 : (n : ℝ) ^ (-A) = n * (n : ℝ) ^ (-(A + 1)) := by
      rw [← Real.rpow_one_add' hn0.le (by linarith)]; congr 1; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsmall : (n : ℝ) ^ (-(A + 1)) ≤ 1 / 8 := by
    calc (n : ℝ) ^ (-(A + 1)) ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (n : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) hn8
  refine ⟨?_, ?_, ?_, fun e f h => h.symm fun _ _ h => h.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω e f hef he h
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp he
    exact run_proper (props ω) R hef hc (h.symm.trans hc)
  · intro e ω ω' h
    exact run_congr R e fun f hf j => h (.inl (f, j)) ⟨f, j, hf, rfl⟩
  · intro e
    have h1 := (card_reach hG e R).trans (Nat.pow_le_pow_left (four_mul_le hL hp2 ha) R)
    have h2 : (#{f | Reach G.Adj R e f} : ℝ) ≤ ((n : ℝ) ^ 3) ^ R := by exact_mod_cast h1
    refine h2.trans_eq ?_
    rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
  · intro e
    have : 0 ≤ (n : ℝ) ^ (-(A + 1)) := by positivity
    linarith [hfail e]
  · intro c φ x
    exact (prob_active hG hap hfail (by positivity) c φ x).trans hstep
  · intro e c c' hc
    exact pair_ge hL hG hp1 ha e hc ((hfail e).trans hsmall)
  · intro S hS
    exact many_le hL hε.le hG hp1 ha (by linarith [le_max_right A C]) S hS
  · intro c φ φ' x y hxy
    exact covariance hG hap c φ φ' hxy
  · intro c φ S w hS hw
    exact deviation_le hC hη hμ0 hμη hL hD hG hp2 ha c φ S w hS hw

end Decomp.Color
