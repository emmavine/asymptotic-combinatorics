module

public import RuskeySavage.Crossing.FirstRounding
public import RuskeySavage.Crossing.LastDraw

@[expose] public section

/-!
# The crossing proposition

The initial weights are put on a grid, then doubled five times (the small-change lemma): once freely, three times to
separate the conflicts (three matchings), and once together with the removal of the chords. The last draw
uses the choice theorem with one graph per region.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Cr

open Finset SimpleGraph RuskeySavage Filter Topology Ctx
open Combined.Proofs

variable {n : ℕ}

/-! ## Thresholds -/

lemma ev_pow {p q k : ℝ} (hk : 0 < k) (h : q < p) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-p) ≤ k * (n : ℝ) ^ (-q) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have e := (tendsto_rpow_neg_atTop (show 0 < p - q by linarith)).comp hcast
  filter_upwards [e.eventually (ge_mem_nhds hk), eventually_gt_atTop 0] with n h1 h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h2
  simp only [Function.comp_apply] at h1
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le (-q))
  rw [← Real.rpow_add hn0] at h3
  rwa [show -(p - q) + -q = -p by ring] at h3

/-- `A n^{-p} ≤ k n^{-q}` for `q < p`. -/
lemma ev_mul {A k p q : ℝ} (hA : 0 < A) (hk : 0 < k) (h : q < p) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ (-p) ≤ k * (n : ℝ) ^ (-q) := by
  filter_upwards [ev_pow (p := p) (q := q) (div_pos hk hA) h] with n h1
  have := mul_le_mul_of_nonneg_left h1 hA.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hA.ne'] at this

/-- `n^{-p}` is smaller than the inverse of any multiple of `⌈log n⌉`. -/
lemma ev_log {A p : ℝ} (hA : 0 < A) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ (-p) * (Real.log n + 1) < 1 := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have e1 := (isLittleO_log_rpow_atTop hp).bound (show (0 : ℝ) < 1 / (4 * A) by positivity)
  have e2 := (tendsto_rpow_atTop hp).eventually_ge_atTop (4 * A)
  filter_upwards [hcast.eventually e1, hcast.eventually e2, eventually_ge_atTop 1] with n h1 h2 h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn0 _
  rw [Real.norm_of_nonneg (Real.log_nonneg hn1), Real.norm_of_nonneg hx.le] at h1
  rw [Real.rpow_neg hn0.le]
  have h4 : A * (Real.log n + 1) ≤ (n : ℝ) ^ p / 2 := by
    have h5 := mul_le_mul_of_nonneg_left h1 hA.le
    have h6 : A * (1 / (4 * A) * (n : ℝ) ^ p) = (n : ℝ) ^ p / 4 := by field_simp
    linarith
  have h7 : A * ((n : ℝ) ^ p)⁻¹ * (Real.log n + 1) = A * (Real.log n + 1) / (n : ℝ) ^ p := by
    rw [div_eq_mul_inv]; ring
  rw [h7, div_lt_one hx]
  linarith

lemma ev_ceil_log (K : ℝ) : ∀ᶠ n : ℕ in atTop, K ≤ (⌈Real.log n⌉₊ : ℝ) := by
  have e := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [e.eventually_ge_atTop K] with n h
  exact h.trans (Nat.le_ceil _)

lemma ev_Ln : ∀ᶠ n : ℕ in atTop, ⌈Real.log n⌉₊ ≤ n := by
  filter_upwards [eventually_ge_atTop 1] with n h
  refine Nat.ceil_le.2 ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h
  have := Real.log_le_sub_one_of_pos hn0
  linarith

/-! ## The chain -/

/-- All the thresholds. `K1 … K3` are the constants of the three kinds of calls of the small-change lemma. -/
structure Big (a B cm Kg Kd₁ Kd₂ Kd₃ Kd₄ Kc Kf : ℝ) (n : ℕ) : Prop where
  n40 : 40 ≤ n
  L24 : 24 ≤ ⌈Real.log n⌉₊
  Ln : ⌈Real.log n⌉₊ ≤ n
  LK : Kg + Kd₁ + Kd₂ + Kd₃ + Kd₄ + Kc ≤ (⌈Real.log n⌉₊ : ℝ)
  C₀n : (n : ℝ) ^ (-(B + 1)) ≤ cm / 2 * (n : ℝ) ^ (-(1 / 5) : ℝ)
  C₀B : (n : ℝ) ^ (-(B + 1)) ≤ 1 / 4096 * (n : ℝ) ^ (-B)
  minw : 4 * (n : ℝ) ^ (-(B + 1)) ≤ 1 / 8192 * (n : ℝ) ^ (-B)
  gap : (n : ℝ) ^ (-(2 * (B + 1) + 8)) ≤ 1 / 2916 * (n : ℝ) ^ (-(2 * (B + 1) + 7))
  a0 : 4 * (n : ℝ) ^ (-a) ≤ 1 * (n : ℝ) ^ (-(90 / 100 * a))
  a1 : 3 * (n : ℝ) ^ (-(90 / 100 * a)) ≤ 1 * (n : ℝ) ^ (-(85 / 100 * a))
  a2 : 3 * (n : ℝ) ^ (-(85 / 100 * a)) ≤ 1 * (n : ℝ) ^ (-(80 / 100 * a))
  a3 : 3 * (n : ℝ) ^ (-(80 / 100 * a)) ≤ 1 * (n : ℝ) ^ (-(75 / 100 * a))
  a4 : 3 * (n : ℝ) ^ (-(75 / 100 * a)) ≤ 1 * (n : ℝ) ^ (-(70 / 100 * a))
  a5 : 3 * (n : ℝ) ^ (-(70 / 100 * a)) ≤ 1 * (n : ℝ) ^ (-(65 / 100 * a))
  a6 : 2 * (n : ℝ) ^ (-(65 / 100 * a)) ≤ 1 * (n : ℝ) ^ (-(64 / 100 * a))
  a7 : 3 * (n : ℝ) ^ (-(64 / 100 * a)) ≤ 1 / 2 * (n : ℝ) ^ (-(60 / 100 * a))
  a8 : 8 * (n : ℝ) ^ (-(65 / 100 * a)) ≤ 1 / 2 * (n : ℝ) ^ (-(60 / 100 * a))
  a9 : 2 * (n : ℝ) ^ (-(60 / 100 * a)) ≤ 1 * (n : ℝ) ^ (-(55 / 100 * a))
  a10 : 48 * (n : ℝ) ^ (-(60 / 100 * a)) ≤ 1 * (n : ℝ) ^ (-(a / 2))
  rel : Kf * (n : ℝ) ^ (-(55 / 100 * a / 4)) ≤ 1 / 2
  small : 32 * 4 * (n : ℝ) ^ (-a) * (Real.log n + 1) < 1
  chordsmall : 4 * (n : ℝ) ^ (-(65 / 100 * a)) * (Real.log n + 1) < 1
  tnum : TNum cm 12 n
  big : 24 ≤ cm * (n : ℝ) ^ (7 / 10 : ℝ)

lemma eventually_big {a B cm Kg Kd₁ Kd₂ Kd₃ Kd₄ Kc Kf : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hcm : 0 < cm) (hKf : 0 < Kf) : ∀ᶠ n : ℕ in atTop, Big a B cm Kg Kd₁ Kd₂ Kd₃ Kd₄ Kc Kf n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hC₀n := ev_pow (p := B + 1) (q := 1 / 5) (half_pos hcm) (by linarith)
  have hC₀B := ev_pow (p := B + 1) (q := B) (k := 1 / 4096) (by norm_num) (by linarith)
  have hmin := ev_mul (A := 4) (k := 1 / 8192) (p := B + 1) (q := B) (by norm_num) (by norm_num)
    (by linarith)
  have hgap := ev_pow (p := 2 * (B + 1) + 8) (q := 2 * (B + 1) + 7) (k := 1 / 2916) (by norm_num)
    (by linarith)
  have h0 := ev_mul (A := 4) (k := 1) (p := a) (q := 90 / 100 * a) (by norm_num) one_pos (by linarith)
  have h1 := ev_mul (A := 3) (k := 1) (p := 90 / 100 * a) (q := 85 / 100 * a) (by norm_num) one_pos
    (by linarith)
  have h2 := ev_mul (A := 3) (k := 1) (p := 85 / 100 * a) (q := 80 / 100 * a) (by norm_num) one_pos
    (by linarith)
  have h3 := ev_mul (A := 3) (k := 1) (p := 80 / 100 * a) (q := 75 / 100 * a) (by norm_num) one_pos
    (by linarith)
  have h4 := ev_mul (A := 3) (k := 1) (p := 75 / 100 * a) (q := 70 / 100 * a) (by norm_num) one_pos
    (by linarith)
  have h5 := ev_mul (A := 3) (k := 1) (p := 70 / 100 * a) (q := 65 / 100 * a) (by norm_num) one_pos
    (by linarith)
  have h6 := ev_mul (A := 2) (k := 1) (p := 65 / 100 * a) (q := 64 / 100 * a) (by norm_num) one_pos
    (by linarith)
  have h7 := ev_mul (A := 3) (k := 1 / 2) (p := 64 / 100 * a) (q := 60 / 100 * a) (by norm_num)
    (by norm_num) (by linarith)
  have h8 := ev_mul (A := 8) (k := 1 / 2) (p := 65 / 100 * a) (q := 60 / 100 * a) (by norm_num)
    (by norm_num) (by linarith)
  have h9 := ev_mul (A := 2) (k := 1) (p := 60 / 100 * a) (q := 55 / 100 * a) (by norm_num) one_pos
    (by linarith)
  have h10 := ev_mul (A := 48) (k := 1) (p := 60 / 100 * a) (q := a / 2) (by norm_num) one_pos
    (by linarith)
  have hrel : ∀ᶠ n : ℕ in atTop, Kf * (n : ℝ) ^ (-(55 / 100 * a / 4)) ≤ 1 / 2 := by
    have := ev_mul (A := Kf) (k := 1 / 2) (p := 55 / 100 * a / 4) (q := 0) hKf (by norm_num)
      (by positivity)
    filter_upwards [this] with n h
    simpa using h
  have hsmall := ev_log (A := 32 * 4) (p := a) (by norm_num) ha
  have hch := ev_log (A := 4) (p := 65 / 100 * a) (by norm_num) (by positivity)
  have hbig : ∀ᶠ n : ℕ in atTop, 24 ≤ cm * (n : ℝ) ^ (7 / 10 : ℝ) := by
    have e := (tendsto_rpow_atTop (show (0 : ℝ) < 7 / 10 by norm_num)).eventually_ge_atTop (24 / cm)
    filter_upwards [hcast.eventually e] with n h
    rw [div_le_iff₀ hcm] at h
    linarith
  filter_upwards [eventually_ge_atTop 40, ev_ceil_log 24, ev_Ln,
    ev_ceil_log (Kg + Kd₁ + Kd₂ + Kd₃ + Kd₄ + Kc), hC₀n, hC₀B, hmin, hgap, h0, h1, h2, h3, h4, h5,
    h6, h7, h8, h9, h10, hrel, hsmall, hch, eventually_TNum (C := 12) hcm le_rfl, hbig]
    with n q0 q1 q2 q3 q4 q5 q6 q7 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
  exact ⟨q0, by exact_mod_cast q1, q2, q3, q4, q5, q6, q7, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9,
    r10, r11, r12, r13, r14, r15⟩

end Combined.Proofs.Cr

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology
open Combined.Proofs Combined.Proofs.Cr Combined.Proofs.Cr.Ctx

set_option maxHeartbeats 4000000 in
/-- **The crossing proposition**: the hypothesis `StepCross` of the main proof. -/
theorem stepCross : StepCross := by
  classical
  intro cm hcm
  refine ⟨cm / 4, by positivity, fun a B ha _ hB => ?_⟩
  set Bg : ℝ := 2 * (B + 1) + 8 with hBg
  have hBg0 : 0 < Bg := by rw [hBg]; linarith
  obtain ⟨n1, Kg, hKg, call1⟩ := toolSmall (90 / 100 * a) Bg (B + 3) 2 (by positivity) hBg0
    (by linarith) two_pos
  obtain ⟨n2, Kd1, hKd1, call2⟩ := toolSmall (85 / 100 * a) Bg 3 2 (by positivity) hBg0
    (by norm_num) two_pos
  obtain ⟨n3, Kd2, hKd2, call3⟩ := toolSmall (80 / 100 * a) Bg 3 2 (by positivity) hBg0
    (by norm_num) two_pos
  obtain ⟨n4, Kd3, hKd3, call4⟩ := toolSmall (75 / 100 * a) Bg 3 2 (by positivity) hBg0
    (by norm_num) two_pos
  obtain ⟨n5, Kd4, hKd4, call5⟩ := toolSmall (70 / 100 * a) Bg 3 2 (by positivity) hBg0
    (by norm_num) two_pos
  obtain ⟨n6, Kc, hKc, call6⟩ := toolSmall (64 / 100 * a) Bg 3 2 (by positivity) hBg0
    (by norm_num) two_pos
  obtain ⟨Kf, n7, hKf, choice⟩ := choice_labelled (a := 55 / 100 * a) (A := 1) (B := Bg) (C := 12)
    (by positivity) one_pos hBg0 (by norm_num)
  obtain ⟨n8, hbig⟩ := eventually_atTop.1 (eventually_big (Kg := Kg) (Kd₁ := Kd1) (Kd₂ := Kd2)
    (Kd₃ := Kd3) (Kd₄ := Kd4) (Kc := Kc) ha hB hcm hKf)
  refine ⟨max n1 (max n2 (max n3 (max n4 (max n5 (max n6 (max n7 n8)))))), fun n hn M s F P Z Kp
    hM _ hMk hS => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8⟩ := hn
  have hN := hbig n hn8
  have hn40 := hN.n40
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1' : 1 ≤ n := by omega
  have c : Ctx a B M F P Z s := ⟨hS, hM.1.2, hM.1.1⟩
  set L := ⌈Real.log n⌉₊ with hL
  have hL24 : 24 ≤ L := hN.L24
  have hLR : (24 : ℝ) ≤ L := by exact_mod_cast hL24
  have hLne : (L : ℝ) ≠ 0 := by linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1')
  have hLlog : (L : ℝ) ≤ Real.log n + 1 := (Nat.ceil_lt_add_one hlog0).le
  have hLK := hN.LK
  -- the steps
  have hstep : ∀ (q K : ℝ), 2 ≤ q → 1 ≤ K → K ≤ (L : ℝ) →
      0 < 1 / (q * L) ∧ 1 / (q * L) ≤ 1 / (2 * K) ∧ K * (1 / (q * L)) ≤ 1 / 2 := by
    intro q K hq hK hKL
    have h1 : (0 : ℝ) < q * L := mul_pos (by linarith) (by linarith)
    have h2 : 2 * K ≤ q * L := mul_le_mul hq hKL (by linarith) (by linarith)
    refine ⟨div_pos one_pos h1, one_div_le_one_div_of_le (by linarith) h2, ?_⟩
    rw [mul_one_div, div_le_iff₀ h1]; linarith
  have h16 : ∀ q : ℝ, 16 ≤ q → 1 / (q * L) ≤ 1 / 16 := fun q hq =>
    one_div_le_one_div_of_le (by norm_num) (le_trans (by linarith : (16 : ℝ) ≤ q * 1)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
  have h16' : ∀ q : ℝ, 1 ≤ q → 1 / (q * L) ≤ 1 / 16 := fun q hq =>
    one_div_le_one_div_of_le (by norm_num) (le_trans (by linarith : (16 : ℝ) ≤ 1 * L)
      (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)))
  -- the initial stage
  set C₀ : ℝ := B + 1 with hC₀
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; linarith
  have hpos : ∀ r : ℝ, 0 < (n : ℝ) ^ r := fun r => Real.rpow_pos_of_pos hnpos r
  set g0 : ℝ := (n : ℝ) ^ (-(2 * C₀ + 7)) / 4 with hg0
  have hg00 : 0 < g0 := div_pos (hpos _) (by norm_num)
  have hgapB : (n : ℝ) ^ (-Bg) ≤ g0 / 3 / 3 / 3 / 3 / 3 / 3 := by
    refine hN.gap.trans (le_of_eq ?_)
    rw [hg0, hC₀]; ring
  have hsmall0 : 4 * (n : ℝ) ^ (-a) ≤ 1 / 8 := by
    have h1 := hN.small
    have h2 : (32 : ℝ) * 4 * (n : ℝ) ^ (-a) * 1 ≤ 32 * 4 * (n : ℝ) ^ (-a) * (Real.log n + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) (hpos _).le)
    have := (hpos (-a)).le
    linarith
  have hC₀B : (n : ℝ) ^ (-C₀) ≤ (n : ℝ) ^ (-B) := by
    have := hN.C₀B
    have := (hpos (-B)).le
    linarith
  have St0 := c.init_stage (e := 90 / 100 * a) (gp := g0) hn40 hcm hMk hC₀0
    (hN.C₀n.trans (mul_le_mul_of_nonneg_right (by linarith) (hpos _).le)) hC₀B hsmall0
    (by have := hN.a0; rwa [one_mul] at this) le_rfl
  -- the grid
  have hK1 : Kg ≤ (L : ℝ) := by linarith
  have hK2 : Kd1 ≤ (L : ℝ) := by linarith
  have hK3 : Kd2 ≤ (L : ℝ) := by linarith
  have hK4 : Kd3 ≤ (L : ℝ) := by linarith
  have hK5 : Kd4 ≤ (L : ℝ) := by linarith
  have hK6 : Kc ≤ (L : ℝ) := by linarith
  have s1 := hstep 32 Kg (by norm_num) hKg hK1
  have hsm : 4 * (n : ℝ) ^ (-a) < 1 / (32 * L) := by
    rw [lt_div_iff₀ (mul_pos (by norm_num) (by linarith))]
    have h1 := hN.small
    have h2 := mul_le_mul_of_nonneg_left hLlog
      (show 0 ≤ 32 * 4 * (n : ℝ) ^ (-a) from mul_nonneg (by norm_num) (hpos _).le)
    linarith
  obtain ⟨m1, W1, St1, hm1, hs1, N, hN1⟩ := grid_call c (e' := 85 / 100 * a) hB.le call1 hn1
    (by omega) (h := 1 / (32 * L)) (q := 32 * L) (by push_cast; field_simp) (h16 32 (by norm_num))
    s1.2.1 s1.2.2 hsm St0 (hgapB.trans (by linarith)) hg00.le zero_le_one
    (by have := hN.a1; rwa [one_mul] at this)
  have hev : ∀ (m : V n → ℕ) (k : ℤ), scount s m = 2 * k → Even (scount s m) := fun m k h =>
    ⟨k, by rw [h]; ring⟩
  -- the first doubling
  have e32 : 2 * (1 / (32 * (L : ℝ))) = 1 / (16 * L) := by field_simp; ring
  have e16 : 2 * (1 / (16 * (L : ℝ))) = 1 / (8 * L) := by field_simp; ring
  have e8 : 2 * (1 / (8 * (L : ℝ))) = 1 / (4 * L) := by field_simp; ring
  have e4 : 2 * (1 / (4 * (L : ℝ))) = 1 / (2 * L) := by field_simp; ring
  have e2 : 2 * (1 / (2 * (L : ℝ))) = 1 / (L : ℝ) := by field_simp
  have s2 := hstep 32 Kd1 (by norm_num) hKd1 hK2
  obtain ⟨m2, W2, St2, hm2, hs2, -, -, hc2⟩ := double c (e' := 80 / 100 * a) call2 hn2 (by omega)
    s2.1 (h16 32 (by norm_num)) s2.2.1 s2.2.2 hm1 hs1 St1 (hgapB.trans (by linarith))
    (by linarith) (by norm_num) (by have := hN.a2; rwa [one_mul] at this)
    (fun _ _ => False) (fun _ _ h => h) (fun _ h => h) (fun _ _ _ _ _ _ h => h.elim)
    (hev m1 (16 * L * N) (by rw [hN1]; push_cast; ring))
  rw [e32] at St2
  have hN2 : scount s m2 = 16 * L * N := by
    rw [hN1] at hc2; push_cast at hc2; linarith
  -- the conflicts
  set S1 := ones s m2 with hS1
  set R : V n → V n → Prop := fun x y => x ≠ y ∧ ∃ z, Att P s z x ∧ Att P s z y with hR
  have hcand : ∀ x ∈ S1, vp Z s x ≠ 0 := fun x hx => by
    have h1 := (mem_ones.1 hx).2
    refine St2.cand x ?_
    unfold vw
    rw [h1, Nat.cast_one, mul_one]
    exact (div_pos one_pos (mul_pos (by norm_num) (by linarith : (0 : ℝ) < L))).ne'
  have hdeg : ∀ x ∈ S1, (S1.filter (R x)).card ≤ 2 := by
    intro x hx
    set E : V n → Finset (V n) := fun z => univ.filter fun w => w ≠ z ∧ deg P w ≤ 1 ∧ Reach P z w
      with hE
    have hE1 : ∀ z, deg P z ≤ 1 → (E z).card ≤ 1 := fun z hz =>
      card_le_one.2 fun w hw w' hw' => by
        obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hw
        obtain ⟨-, h4, h5, h6⟩ := mem_filter.1 hw'
        exact c.ends_unique c.hS.forest hz h2 h5 h3 h6 h1 h4
    have hact : ∀ y ∈ S1, ∀ y', y' = y ∨ y' = fl s y → deg P y' ≤ 1 := by
      intro y hy y' h'
      have h1 := hcand y hy
      rcases h' with rfl | rfl
      · exact c.deg_of_Z h1
      · exact c.deg_of_Z (show Z s(fl s y, fl s (fl s y)) ≠ 0 by
          have := vp_fl Z s y
          unfold vp at this h1
          rw [this]; exact h1)
    have hsub : S1.filter (R x) ⊆ (E x ∪ E (fl s x)).image (base s) := by
      intro y hy
      obtain ⟨hy, hne, z, hzx, hzy⟩ := mem_filter.1 hy
      obtain ⟨x', hx', hx''⟩ : ∃ x', (x' = x ∨ x' = fl s x) ∧ Reach P z x' := by
        rcases hzx with h | h
        · exact ⟨x, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr rfl, h⟩
      obtain ⟨y', hy', hy''⟩ : ∃ y', (y' = y ∨ y' = fl s y) ∧ Reach P z y' := by
        rcases hzy with h | h
        · exact ⟨y, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr rfl, h⟩
      have hx0 := (mem_ones.1 hx).1
      have hy0 := (mem_ones.1 hy).1
      have hby : base s y' = y := by
        rcases hy' with rfl | rfl
        · exact base_self hy0
        · rw [base_fl]; exact base_self hy0
      have hbx : base s x' = x := by
        rcases hx' with rfl | rfl
        · exact base_self hx0
        · rw [base_fl]; exact base_self hx0
      have hne' : y' ≠ x' := fun h => hne (by rw [← hbx, ← hby, h])
      have hm : y' ∈ E x' := mem_filter.2 ⟨mem_univ _, hne', hact y hy y' hy', hx''.symm'.trans' hy''⟩
      refine mem_image.2 ⟨y', ?_, hby⟩
      rcases hx' with rfl | rfl
      · exact mem_union_left _ hm
      · exact mem_union_right _ hm
    have h1 := hE1 x (hact x hx x (Or.inl rfl))
    have h2 := hE1 (fl s x) (hact x hx _ (Or.inr rfl))
    have h3 := (card_le_card hsub).trans (card_image_le.trans (card_union_le _ _))
    omega
  obtain ⟨col, hcol, hcol3⟩ := three_matchings S1 R
    (fun x y h => ⟨h.1.symm, by obtain ⟨z, h1, h2⟩ := h.2; exact ⟨z, h2, h1⟩⟩) (fun x h => h.1 rfl) hdeg
  set Ri : Fin 3 → V n → V n → Prop := fun i x y => x ∈ S1 ∧ y ∈ S1 ∧ R x y ∧ col x y = i with hRi
  have hRs : ∀ i x y, Ri i x y → Ri i y x := fun i x y h =>
    ⟨h.2.1, h.1, ⟨h.2.2.1.1.symm, by obtain ⟨z, h1, h2⟩ := h.2.2.1.2; exact ⟨z, h2, h1⟩⟩,
      by rw [hcol]; exact h.2.2.2⟩
  have hRirr : ∀ i x, ¬ Ri i x x := fun i x h => h.2.2.1.1 rfl
  have hRm : ∀ i x y z, Ri i x y → Ri i x z → y = z := fun i x y z h h' =>
    hcol3 x h.1 y h.2.1 z h'.2.1 h.2.2.1 h'.2.2.1 (h.2.2.2.trans h'.2.2.2.symm)
  -- three doublings, one for each matching
  have s3 := hstep 16 Kd2 (by norm_num) hKd2 hK3
  obtain ⟨m3, W3, St3, hm3, hs3, hsub3, hsep3, hc3⟩ := double c (e' := 75 / 100 * a) call3 hn3
    (by omega) s3.1 (h16 16 (by norm_num)) s3.2.1 s3.2.2 (fun x => (hm2 x).trans one_le_two) hs2 St2
    (hgapB.trans (by linarith)) (by linarith) (by norm_num)
    (by have := hN.a3; rwa [one_mul] at this) (Ri 0) (hRs 0) (hRirr 0)
    (fun x _ y _ z _ h h' => hRm 0 x y z h h') (hev m2 (8 * L * N) (by rw [hN2]; ring))
  rw [e16] at St3
  have hN3 : scount s m3 = 8 * L * N := by rw [hN2] at hc3; linarith
  have s4 := hstep 8 Kd3 (by norm_num) hKd3 hK4
  obtain ⟨m4, W4, St4, hm4, hs4, hsub4, hsep4, hc4⟩ := double c (e' := 70 / 100 * a) call4 hn4
    (by omega) s4.1 (h16' 8 (by norm_num) |>.trans le_rfl) s4.2.1 s4.2.2
    (fun x => (hm3 x).trans one_le_two) hs3 St3 (hgapB.trans (by linarith)) (by linarith)
    (by norm_num) (by have := hN.a4; rwa [one_mul] at this) (Ri 1) (hRs 1) (hRirr 1)
    (fun x _ y _ z _ h h' => hRm 1 x y z h h') (hev m3 (4 * L * N) (by rw [hN3]; ring))
  rw [e8] at St4
  have hN4 : scount s m4 = 4 * L * N := by rw [hN3] at hc4; linarith
  have s5 := hstep 4 Kd4 (by norm_num) hKd4 hK5
  obtain ⟨m5, W5, St5, hm5, hs5, hsub5, hsep5, hc5⟩ := double c (e' := 65 / 100 * a) call5 hn5
    (by omega) s5.1 (h16' 4 (by norm_num)) s5.2.1 s5.2.2
    (fun x => (hm4 x).trans one_le_two) hs4 St4 (hgapB.trans (by linarith)) (by linarith)
    (by norm_num) (by have := hN.a5; rwa [one_mul] at this) (Ri 2) (hRs 2) (hRirr 2)
    (fun x _ y _ z _ h h' => hRm 2 x y z h h') (hev m4 (2 * L * N) (by rw [hN4]; ring))
  rw [e4] at St5
  have hN5 : scount s m5 = 2 * L * N := by rw [hN4] at hc5; linarith
  -- no conflict remains
  have hadm : Ctx.Adm P Z s (univ.filter fun x => m5 x ≠ 0) := by
    have hmem : ∀ x, x ∈ univ.filter (fun x => m5 x ≠ 0) ↔ m5 x ≠ 0 := fun x => by simp
    refine ⟨fun x => by rw [hmem, hmem, hs5], fun x hx => ?_, fun x hx y hy z hzx hzy => ?_⟩
    · refine St5.cand x ?_
      unfold vw
      exact mul_ne_zero (div_pos one_pos (mul_pos (by norm_num) (by linarith : (0 : ℝ) < L))).ne'
        (Nat.cast_ne_zero.2 ((hmem x).1 hx))
    · by_contra hne
      set x0 := base s x with hx0
      set y0 := base s y with hy0
      have h5x : m5 x0 ≠ 0 := by rw [hx0, sym_base hs5]; exact (hmem x).1 hx
      have h5y : m5 y0 ≠ 0 := by rw [hy0, sym_base hs5]; exact (hmem y).1 hy
      have hin : ∀ w : V n, w s = false → m5 w ≠ 0 → w ∈ S1 ∧ w ∈ ones s m3 ∧ w ∈ ones s m4 := by
        intro w hw h
        have a4 := hsub5 w h
        have a3 := hsub4 w a4
        have a2 := hsub3 w a3
        have b2 := hm2 w
        have b3 := hm3 w
        have b4 := hm4 w
        exact ⟨mem_ones.2 ⟨hw, by omega⟩, mem_ones.2 ⟨hw, by omega⟩, mem_ones.2 ⟨hw, by omega⟩⟩
      obtain ⟨ix1, ix3, ix4⟩ := hin x0 (base_at s x) h5x
      obtain ⟨iy1, iy3, iy4⟩ := hin y0 (base_at s y) h5y
      have hatt : ∀ w, Att P s z w → Att P s z (base s w) := fun w h => by
        rcases base_or s w with e | e
        · rwa [e]
        · rw [e, att_fl]; exact h
      have hRxy : R x0 y0 := ⟨hne, z, hatt x hzx, hatt y hzy⟩
      have hR' : ∀ i, col x0 y0 = i → Ri i x0 y0 := fun i h => ⟨ix1, iy1, hRxy, h⟩
      have h5x4 := hsub5 x0 h5x
      have h5y4 := hsub5 y0 h5y
      have h5x3 := hsub4 x0 h5x4
      have h5y3 := hsub4 y0 h5y4
      have hcases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases hcases (col x0 y0) with h | h | h
      · exact hsep3 x0 ix1 y0 iy1 (hR' 0 h) ⟨h5x3, h5y3⟩
      · exact hsep4 x0 ix3 y0 iy3 (hR' 1 h) ⟨h5x4, h5y4⟩
      · exact hsep5 x0 ix4 y0 iy4 (hR' 2 h) ⟨h5x, h5y⟩
  -- the last doubling, with the chords
  have s6 := hstep 2 Kc (by norm_num) hKc hK6
  have hsm5 : 2 * (n : ℝ) ^ (-(65 / 100 * a)) ≤ 1 / (2 * L) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) (by linarith))]
    have h1 := hN.chordsmall
    have h2 := mul_le_mul_of_nonneg_left hLlog
      (show 0 ≤ 4 * (n : ℝ) ^ (-(65 / 100 * a)) from mul_nonneg (by norm_num) (hpos _).le)
    linarith
  have hθ5 : (0 : ℝ) ≤ 1 / 2 / 2 / 2 / 2 / 2 := by norm_num
  have hfl : (n : ℝ) ^ (-C₀) ≤ 1 / 2 / 2 / 2 / 2 / 2 * (n : ℝ) ^ (-B) := by
    have := hN.C₀B
    have := (hpos (-B)).le
    rw [hC₀]; linarith
  obtain ⟨m6, Y, hLast⟩ := chord_call c (e1 := 64 / 100 * a) (e2 := 60 / 100 * a) (C₀ := C₀)
    (cm := cm) call6 hn6 hn40 hcm hMk hC₀0
    (hN.C₀n.trans (mul_le_mul_of_nonneg_right (by linarith) (hpos _).le))
    (by have := hN.big; linarith) s6.1 (h16' 2 (by norm_num)) s6.2.1 s6.2.2 hm5 hs5 hadm St5 hθ5 hfl
    (hev m5 (L * N) (by rw [hN5]; ring)) (hN.gap.trans (by
      have := (hpos (-(2 * (B + 1) + 7))).le
      rw [hC₀]; linarith))
    hsm5 (by
      have h1 := h16' 2 (by norm_num)
      linarith)
    (by have := hN.a6; rwa [one_mul] at this)
    (by have h1 := hN.a7; have h2 := hN.a8; linarith)
  rw [e2] at hLast
  -- the last draw
  have hF : FNum a B cm C₀ (60 / 100 * a) (55 / 100 * a) Bg Kf (1 / 2 / 2 / 2 / 2 / 2 / 2) n L := by
    refine
      { tnum := hN.tnum, L24 := hL24, Ln := hN.Ln, Llog := hLlog, big := hN.big, C₀0 := hC₀0,
        C₀n := hN.C₀n, floor := ?_, quot := by have := hN.a9; rwa [one_mul] at this, rel := hN.rel,
        maxw := by have := hN.a10; rwa [one_mul] at this, minw := ?_, gap := ?_ }
    · have := hN.C₀B
      have := (hpos (-B)).le
      rw [hC₀]; linarith
    · have := hN.minw
      linarith
    · refine hN.gap.trans ?_
      have := (hpos (-(2 * (B + 1) + 7))).le
      rw [hC₀]; linarith
  exact final_draw c (cm := cm) choice hn7 hF (by norm_num) hMk hLast

end Combined
