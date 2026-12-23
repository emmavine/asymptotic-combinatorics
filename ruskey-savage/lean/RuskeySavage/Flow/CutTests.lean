module

public import RuskeySavage.Flow.OneSetTests
public import RuskeySavage.Flow.Representatives
public import RuskeySavage.Basic.Asymptotics

@[expose] public section

/-!
# The lemma on the cut tests
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Filter Topology

variable {n : ℕ} {B₀ c C D : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))} {μ : FinDist (DrawState n)}

/-- The inequalities used by the tests, for `n` large. -/
structure TLarge (B₀ c C : ℝ) (n : ℕ) : Prop where
  n100 : 100 ≤ n
  qsmall : qP n ≤ 1 / 10000
  bal : 4 * C ≤ n
  lines : 2 + (B₀ + 100) * Real.log n ≤ (qP n ^ 46)⁻¹ / 1024 - Real.log 2
  lists : 64 ≤ c * (n : ℝ) ^ (1 / 2 : ℝ)

lemma eventually_tlarge (B₀ c C : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, TLarge B₀ c C n := by
  have hlog : ∀ᶠ n : ℕ in atTop,
      2 + (B₀ + 100) * Real.log n ≤ (qP n ^ 46)⁻¹ / 1024 - Real.log 2 := by
    set a : ℝ := 46 / 100000 with ha
    have ha0 : 0 < a := by rw [ha]; norm_num
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ a) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop ha0).tendsto_div_nhds_zero
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
      (tendsto_rpow_atTop ha0).comp tendsto_natCast_atTop_atTop
    have hε : (0:ℝ) < 1 / (2048 * (|B₀| + 100)) := by positivity
    filter_upwards [h2.eventually_le_const hε, h3.eventually_ge_atTop (2048 * 3),
      eventually_ge_atTop 1] with n h4 h5 h6
    simp only [Function.comp_apply] at h4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h6
    have hna : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn0 _
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h6)
    rw [div_le_div_iff₀ hna (by positivity)] at h4
    have h7 : (n : ℝ) ^ a ≤ (qP n ^ 46)⁻¹ := by
      have h8 := pow_le_pow_left₀ (qP_pos n).le (qP_bounds h6).1 46
      have h9 : ((n : ℝ) ^ (-(1 / 100000 : ℝ))) ^ 46 = ((n : ℝ) ^ a)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le, ha]; norm_num
      rw [h9] at h8
      exact (le_inv_comm₀ (pow_pos (qP_pos n) 46) hna).1 h8 |>.trans_eq rfl
    have h10 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    have h11 : (B₀ + 100) * Real.log n ≤ (|B₀| + 100) * Real.log n :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self B₀]) hlog0
    have h13 : (|B₀| + 100) * Real.log n ≤ (n : ℝ) ^ a / 2048 := by
      rw [le_div_iff₀ (by norm_num)]
      calc (|B₀| + 100) * Real.log n * 2048 = Real.log n * (2048 * (|B₀| + 100)) := by ring
        _ ≤ 1 * (n : ℝ) ^ a := h4
        _ = (n : ℝ) ^ a := one_mul _
    have h14 : (n : ℝ) ^ a / 1024 ≤ (qP n ^ 46)⁻¹ / 1024 :=
      div_le_div_of_nonneg_right h7 (by norm_num)
    have h15 : (3 : ℝ) ≤ (n : ℝ) ^ a / 2048 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    have h16 : (n : ℝ) ^ a / 1024 = (n : ℝ) ^ a / 2048 + (n : ℝ) ^ a / 2048 := by ring
    calc 2 + (B₀ + 100) * Real.log n ≤ 2 + (n : ℝ) ^ a / 2048 :=
          add_le_add le_rfl (h11.trans h13)
      _ ≤ (n : ℝ) ^ a / 1024 - 1 := by rw [h16]; linarith
      _ ≤ (qP n ^ 46)⁻¹ / 1024 - Real.log 2 := sub_le_sub h14 h10
  have h12 : ∀ᶠ n : ℕ in atTop, 64 ≤ c * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [h3.eventually_ge_atTop (64 / c)] with n hn
    rw [div_le_iff₀ hc] at hn; linarith
  filter_upwards [eventually_ge_atTop 100, eventually_qP_le (ε := 1 / 10000) (by norm_num),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * C), hlog, h12] with n h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- `μ_r(A) = Y[A] - Y[Aᶜ]`. -/
lemma muOf_wdeg (hY : IsWeight (freeE M) Y) (A : Finset (V n)) :
    muOf (wdeg Y) A = massIn Y A - massIn Y Aᶜ := by
  have h1 := two_mul_massIn (Y := Y) (weight_diag hY) A
  have h2 := two_mul_massIn (Y := Y) (weight_diag hY) Aᶜ
  have h3 : ∀ u, wdeg Y u = ∑ v ∈ A, Y s(u, v) + ∑ v ∈ Aᶜ, Y s(u, v) := fun u =>
    (sum_add_sum_compl A _).symm
  have h4 : ∑ u ∈ Aᶜ, ∑ v ∈ A, Y s(u, v) = ∑ u ∈ A, ∑ v ∈ Aᶜ, Y s(u, v) := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [Sym2.eq_swap]
  unfold muOf
  rw [← sum_add_sum_compl A (wdeg Y)]
  simp only [h3, sum_add_distrib]
  linarith

/-- `E(A) ≤ n^8 D`, hence `B(A) ≤ n^{B₀+8} D`, for the predictable set. -/
lemma predA_bounds (hn : 100 ≤ n) (hq : qP n ≤ 1 / 10000) (hY : IsWeight (freeE M) Y)
    (hr : ∀ v, 0 < wdeg Y v) (hfl : ∀ g ∈ freeE M, (n : ℝ) ^ (-B₀) ≤ Y g) (hD : 0 < D)
    {ψ : Finset (V n)} {w : V n → ℝ} (hψ : cutE Y ψ ≤ 21 * D)
    (hw : ∑ v, wdeg Y v * w v ^ 2 ≤ (2 * (n : ℝ) ^ 2) ^ 2 * D) :
    cutE Y (predA Y ψ w) ≤ (n : ℝ) ^ 8 * D ∧
      (innerCount M (predA Y ψ w) : ℝ) ≤ (n : ℝ) ^ (B₀ + 8) * D ∧
      (innerCount M ψ : ℝ) ≤ (n : ℝ) ^ (B₀ + 8) * D := by
  classical
  have h1n : 1 ≤ n := by omega
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hq0 := qP_pos n
  set q := qP n with hqq
  set A := predA Y ψ w with hA
  set r := wdeg Y with hrr
  have hmemA : ∀ v, v ∈ A ↔ pw Y (indV ψ) v + w v ≤ q := fun v => by
    rw [hA]; unfold predA
    exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
  have hin : ∀ (S : Finset (V n)) v, r v * pw Y (indV S) v = ∑ u ∈ S, Y s(v, u) := by
    intro S v
    have h1 : ∀ u, r v * (walkOf Y v u * indV S u) = if u ∈ S then Y s(v, u) else 0 := by
      intro u
      unfold indV walkOf
      have : wdeg Y v ≠ 0 := by rw [← hrr]; exact (hr v).ne'
      rw [hrr]
      split_ifs
      · field_simp
      · rw [mul_zero, mul_zero]
    rw [pw_apply, mul_sum]
    simp only [h1]
    rw [sum_ite_mem, univ_inter]
  have hsumS : ∀ S : Finset (V n), ∑ v ∈ S, r v * pw Y (indV S) v = 2 * massIn Y S := by
    intro S
    rw [two_mul_massIn (weight_diag hY)]
    exact sum_congr rfl fun v _ => hin S v
  have hP0 : ∀ (S : Finset (V n)) v, 0 ≤ pw Y (indV S) v := fun S v => by
    rw [pw_apply]
    exact sum_nonneg fun u _ => mul_nonneg (walkOf_nn hY v u) (by unfold indV; split_ifs <;> norm_num)
  have hcompl : ∀ v, pw Y (indV ψ) v + pw Y (indV ψᶜ) v = 1 := by
    intro v
    rw [← pw_add]
    have : (fun u => indV ψ u + indV ψᶜ u) = fun _ => (1:ℝ) := by
      funext u
      unfold indV
      by_cases h : u ∈ ψ <;> simp [h]
    rw [this]; exact pw_one (hr v)
  have hpt : ∀ v, (if v ∈ symmDiff ψ A then r v else 0) ≤
      (if v ∈ ψ then 2 / q * (r v * pw Y (indV ψ) v) else 0) +
      (if v ∈ ψᶜ then 2 * (r v * pw Y (indV ψᶜ) v) else 0) + 20 / q ^ 2 * (r v * w v ^ 2) := by
    intro v
    have hr0 := (hr v).le
    have hrw : 0 ≤ r v * w v ^ 2 := mul_nonneg hr0 (sq_nonneg _)
    have h1 : 0 ≤ (if v ∈ ψ then 2 / q * (r v * pw Y (indV ψ) v) else 0) := by
      split_ifs
      exacts [mul_nonneg (by positivity) (mul_nonneg hr0 (hP0 _ _)), le_rfl]
    have h2 : 0 ≤ (if v ∈ ψᶜ then 2 * (r v * pw Y (indV ψᶜ) v) else 0) := by
      split_ifs
      exacts [mul_nonneg zero_le_two (mul_nonneg hr0 (hP0 _ _)), le_rfl]
    have hq2 : 4 / q ^ 2 ≤ 20 / q ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    have h16 : (16 : ℝ) ≤ 20 / q ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_one₀ (n := 2) hq0.le (show q ≤ 1 by linarith)
      linarith
    have h3 : 0 ≤ 20 / q ^ 2 * (r v * w v ^ 2) := mul_nonneg (by positivity) hrw
    by_cases hv : v ∈ symmDiff ψ A
    swap
    · rw [if_neg hv]; linarith
    rw [if_pos hv]
    by_cases hψv : v ∈ ψ
    · rw [if_pos hψv, if_neg (fun h => mem_compl.1 h hψv)]
      have hvA : v ∉ A := by
        rcases mem_symmDiff.1 hv with ⟨_, h⟩ | ⟨_, h⟩
        exacts [h, absurd hψv h]
      have h4 : q < pw Y (indV ψ) v + w v := not_le.1 fun h => hvA ((hmemA v).2 h)
      rw [add_zero]
      by_cases h5 : q / 2 ≤ pw Y (indV ψ) v
      · have h6 : r v ≤ 2 / q * (r v * pw Y (indV ψ) v) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hq0]
          have := mul_le_mul_of_nonneg_left h5 hr0
          linarith
        linarith
      · have h6 : q / 2 ≤ w v := by linarith [not_le.1 h5]
        have h7 : r v ≤ 4 / q ^ 2 * (r v * w v ^ 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h6 2) hr0
          linarith
        have h8 := mul_le_mul_of_nonneg_right hq2 hrw
        have h9 : 0 ≤ 2 / q * (r v * pw Y (indV ψ) v) :=
          mul_nonneg (by positivity) (mul_nonneg hr0 (hP0 _ _))
        linarith
    · rw [if_neg hψv, if_pos (mem_compl.2 hψv)]
      have hvA : v ∈ A := by
        rcases mem_symmDiff.1 hv with ⟨h, _⟩ | ⟨h, _⟩
        exacts [absurd h hψv, h]
      have h4 := (hmemA v).1 hvA
      rw [zero_add]
      by_cases h5 : 1 / 2 ≤ pw Y (indV ψ) v
      · have h6 : 1 / 4 ≤ -w v := by linarith
        have h7 : r v ≤ 16 * (r v * w v ^ 2) := by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h6 2) hr0
          rw [neg_sq] at this
          linarith
        have h8 := mul_le_mul_of_nonneg_right h16 hrw
        have h9 : 0 ≤ 2 * (r v * pw Y (indV ψᶜ) v) :=
          mul_nonneg zero_le_two (mul_nonneg hr0 (hP0 _ _))
        linarith
      · have h6 : 1 / 2 ≤ pw Y (indV ψᶜ) v := by linarith [hcompl v, not_le.1 h5]
        have h7 := mul_le_mul_of_nonneg_left h6 hr0
        linarith
  have hsymm : ∑ v ∈ symmDiff ψ A, r v ≤ 4 / q * cutE Y ψ + 20 / q ^ 2 * ∑ v, r v * w v ^ 2 := by
    have h1 := sum_le_sum (s := univ) fun v _ => hpt v
    rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, sum_ite_mem, univ_inter,
      univ_inter, univ_inter, ← mul_sum, ← mul_sum, ← mul_sum, hsumS, hsumS] at h1
    refine h1.trans (add_le_add ?_ le_rfl)
    rw [cutE_eq hY]
    have h2 := massIn_nonneg hY.nonneg ψ
    have h3 := massIn_nonneg hY.nonneg ψᶜ
    have h4 : (4:ℝ) ≤ 4 / q := by
      rw [le_div_iff₀ hq0]; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 h3
    have e : 2 / q * (2 * massIn Y ψ) = 4 / q * massIn Y ψ := by ring
    rw [e, mul_add]
    linarith
  have hqinv : q⁻¹ ≤ n := by
    have h1 : q⁻¹ ≤ 2 * (n : ℝ) ^ (1 / 100000 : ℝ) := by
      have := (KP_bounds h1n).2
      rw [hqq]; unfold qP; rw [one_div, inv_inv]; linarith
    have h2 : 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have h3 : (n : ℝ) ^ (1 / 100000 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = n := by
      rw [← Real.rpow_add hn0]; norm_num
    have h5 := mul_le_mul h2 h3 (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg hn0.le _)
    linarith
  have hsymm2 : ∑ v ∈ symmDiff ψ A, r v ≤ (n : ℝ) ^ 7 * D := by
    have hE0 : 0 ≤ cutE Y ψ := by
      rw [cutE_eq hY]; exact add_nonneg (massIn_nonneg hY.nonneg _) (massIn_nonneg hY.nonneg _)
    have h1 : 4 / q * cutE Y ψ ≤ 4 * n * (21 * D) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hqinv (by norm_num)) hψ hE0 (by positivity)
    have h2 : 20 / q ^ 2 * ∑ v, r v * w v ^ 2 ≤ 20 * (n : ℝ) ^ 2 * ((2 * (n : ℝ) ^ 2) ^ 2 * D) := by
      rw [div_eq_mul_inv, ← inv_pow]
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.2 hq0.le) hqinv 2) (by norm_num)) hw
        (sum_nonneg fun v _ => mul_nonneg (hr v).le (sq_nonneg _)) (by positivity)
    have h3 : 84 * (n : ℝ) + 80 * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 7 := by
      have h4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h5 : 84 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hn0.le
      have h6 := mul_le_mul_of_nonneg_right hnR (pow_nonneg hn0.le 6)
      have h7 := pow_nonneg hn0.le 6
      rw [pow_succ' (n : ℝ) 6]
      linarith
    have h8 := mul_le_mul_of_nonneg_right h3 hD.le
    have e : 4 * (n:ℝ) * (21 * D) + 20 * (n : ℝ) ^ 2 * ((2 * (n : ℝ) ^ 2) ^ 2 * D) =
        (84 * n + 80 * (n:ℝ) ^ 6) * D := by ring
    linarith
  have hEA : cutE Y A ≤ (n : ℝ) ^ 8 * D := by
    have h1 := cutE_change hY ψ A
    have h2 : (21 : ℝ) + (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 8 := by
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 7 := one_le_pow₀ (by linarith)
      have h4 := mul_le_mul_of_nonneg_right (show (22:ℝ) ≤ n by linarith) (pow_nonneg hn0.le 7)
      rw [pow_succ (n : ℝ) 7]
      linarith
    have h5 := mul_le_mul_of_nonneg_right h2 hD.le
    rw [← hrr] at h1
    linarith
  have hB : ∀ (S : Finset (V n)), cutE Y S ≤ (n : ℝ) ^ 8 * D →
      (innerCount M S : ℝ) ≤ (n : ℝ) ^ (B₀ + 8) * D := by
    intro S hS
    have h1 := (innerCount_le hY hfl S).trans hS
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le B₀)
    rw [mul_assoc, ← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero, mul_one] at h2
    refine h2.trans_eq ?_
    rw [Real.rpow_add hn0, show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
  refine ⟨hEA, hB A hEA, hB ψ (hψ.trans ?_)⟩
  refine mul_le_mul_of_nonneg_right ?_ hD.le
  exact le_trans (by linarith) (le_self_pow₀ (by linarith : (1:ℝ) ≤ n) (by norm_num))

/-- **All tests for one choice of `(D, ψ, w)`**. -/
lemma tests_one (hL : TLarge B₀ c C n) (hB : 0 ≤ B₀) (hc : 0 < c) (hC : 0 < C)
    (hμ : LawCore c C M k x Y BB μ) (hDat : DrawData B₀ M o k x Y BB) (hD : 0 < D)
    {ψ : Finset (V n)} {w : V n → ℝ} (hψ : cutE Y ψ ≤ 21 * D)
    (hw : ∑ v, wdeg Y v * w v ^ 2 ≤ (2 * (n : ℝ) ^ 2) ^ 2 * D) :
    μ.prob (fun ω => ¬ CutTests C D M Y BB ω.1 ω.2 ψ w) ≤
      (4 + n * C) * Real.exp (-(D * (n : ℝ) ^ (-(B₀ + 31)))) := by
  classical
  have hn100 := hL.n100
  have h1n : 1 ≤ n := by omega
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn100
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hq0 := qP_pos n
  have hδ := deltaP_pos h1n
  have hY := hDat.Y_weight
  have hr : ∀ v, 0 < wdeg Y v := fun v => lt_of_lt_of_le (by positivity) (hDat.Y_low v)
  obtain ⟨hEA, hBA, hBψ⟩ := predA_bounds hn100 hL.qsmall hY hr hDat.Y_floor hD hψ hw
  set A := predA Y ψ w with hA
  set X : ℝ := (n : ℝ) ^ (-(B₀ + 31)) with hX
  set N : ℝ := (n : ℝ) ^ (B₀ + 8) * D with hN
  have hN0 : 0 < N := mul_pos (Real.rpow_pos_of_pos hn0 _) hD
  set t : ℝ := (n : ℝ) ^ (-(10 : ℝ)) * D with ht
  have ht0 : 0 < t := mul_pos (Real.rpow_pos_of_pos hn0 _) hD
  set ex := Real.exp (-(D * X)) with hex
  -- (i) balance
  set Z : DrawState n → ℝ := fun ω => muOf (dOf M ω.1) A - (massIn Y A - massIn Y Aᶜ) with hZ
  have hbal : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → μ.prob (fun ω => t < σ * Z ω) ≤ ex := by
    intro σ hσ
    set l : ℝ := t / (2 * C * N) with hl
    have hl0 : 0 ≤ l := by positivity
    have h1 : expec μ (fun ω => Real.exp (l * (σ * Z ω))) ≤ Real.exp (C * l ^ 2 * N) := by
      have h2 := hμ.balance A (l * σ)
      have e : (fun ω => Real.exp (l * (σ * Z ω))) =
          fun ω : DrawState n => Real.exp (l * σ *
            (muOf (dOf M ω.1) A - (massIn Y A - massIn Y Aᶜ))) := by
        funext ω; rw [hZ, mul_assoc]
      rw [e]
      refine h2.trans (Real.exp_le_exp.2 ?_)
      have e2 : (l * σ) ^ 2 = l ^ 2 := by rcases hσ with h | h <;> rw [h] <;> ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left hBA (by positivity)
    refine (prob_tail μ _ hl0 h1).trans (Real.exp_le_exp.2 ?_)
    have e : C * l ^ 2 * N - l * t = -(t ^ 2 / (4 * C * N)) := by
      rw [hl]; field_simp; ring
    rw [e, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h3 : X * (n : ℝ) ^ (B₀ + 8) * (n : ℝ) ^ 3 = ((n : ℝ) ^ (-(10 : ℝ))) ^ 2 := by
      rw [hX, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le,
        ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      congr 1; push_cast; ring
    have h4 : 4 * C ≤ (n : ℝ) ^ 3 := hL.bal.trans (le_self_pow₀ hn1 (by norm_num))
    have h5 : 0 ≤ X * (n : ℝ) ^ (B₀ + 8) * D ^ 2 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg hn0.le _)) (sq_nonneg _)
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    calc D * X * (4 * C * N) = X * (n : ℝ) ^ (B₀ + 8) * D ^ 2 * (4 * C) := by rw [hN]; ring
      _ ≤ X * (n : ℝ) ^ (B₀ + 8) * D ^ 2 * (n : ℝ) ^ 3 := h6
      _ = t ^ 2 := by rw [ht, mul_pow, ← h3]; ring
  -- (ii) lines
  set K : Finset (V n) := univ.filter fun v =>
    ∃ u, s(u, v) ∈ freeE M ∧ (hatA A u ≠ hatA A v ∨ hatA ψ u ≠ hatA ψ v) with hK
  set badb : (V n → ℝ) → DrawState n → Finset (V n) := fun b ω =>
    univ.filter fun v => qP n / 8 < |pw Y (fun u => (ellOf M ω.1 Y u - 1) * b u) v| with hbadb
  have hKcard : (K.card : ℝ) ≤ 4 * N := by
    set F : Finset (V n) → Finset (Sym2 (V n)) := fun S =>
      (freeE M).filter fun e => (∀ v ∈ e, v ∈ S) ∨ (∀ v ∈ e, v ∉ S) with hF
    have hsub : K ⊆ (F A ∪ F ψ).biUnion fun e => univ.filter fun v => v ∈ e := by
      intro v hv
      obtain ⟨u, hu, h⟩ := (mem_filter.1 hv).2
      have key : ∀ S : Finset (V n), hatA S u ≠ hatA S v → s(u, v) ∈ F S := by
        intro S hne
        have hiff := (hatA_ne_iff hu S).1 hne
        refine mem_filter.2 ⟨hu, ?_⟩
        by_cases huS : u ∈ S
        · refine Or.inl fun z hz => ?_
          rcases Sym2.mem_iff.1 hz with e | e <;> rw [e]
          exacts [huS, hiff.1 huS]
        · refine Or.inr fun z hz => ?_
          rcases Sym2.mem_iff.1 hz with e | e <;> rw [e]
          exacts [huS, fun hvS => huS (hiff.2 hvS)]
      refine mem_biUnion.2 ⟨s(u, v), ?_, mem_filter.2 ⟨mem_univ _, Sym2.mem_mk_right _ _⟩⟩
      rcases h with h | h
      exacts [mem_union_left _ (key A h), mem_union_right _ (key ψ h)]
    have h2 : ∀ e ∈ F A ∪ F ψ, (univ.filter fun v => v ∈ e).card ≤ 2 := by
      intro e _
      induction e using Sym2.ind with
      | h a b =>
        have : (univ.filter fun v => v ∈ s(a, b)) ⊆ {a, b} := fun v hv => by
          simpa using Sym2.mem_iff.1 (mem_filter.1 hv).2
        exact (card_le_card this).trans (card_le_two)
    have h3 := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ h2)
    have h4 := h3.trans (Nat.mul_le_mul_right 2 (card_union_le _ _))
    have h5 : (K.card : ℝ) ≤ ((innerCount M A : ℝ) + innerCount M ψ) * 2 := by
      exact_mod_cast h4
    linarith
  have hlines : ∀ b : V n → ℝ, (∀ u, |b u| ≤ 1) →
      μ.prob (fun ω => t / 2 < ((badb b ω ∩ K).card : ℝ)) ≤ ex := by
    intro b hb
    have h1 := prob_many μ (badb b) K (M := t / 2)
      (lam := (qP n ^ 46)⁻¹ / 1024 - Real.log 2) (E := B₀ + 30) (half_pos ht0) h1n
      (fun I hI => by
        refine le_trans (prob_mono μ fun ω _ h v hv => (mem_filter.1 (h hv)).2)
          (line_estimate hL.qsmall h1n hμ hDat b hb I hI))
      (by
        have h2 : ((n : ℝ) + 1) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
        have h3 := mul_le_mul hKcard h2 (sq_nonneg _) (by positivity : (0:ℝ) ≤ 4 * N)
        refine h3.trans ?_
        have h4 : t / 2 * (n : ℝ) ^ (B₀ + 30) = D * (n : ℝ) ^ (B₀ + 8) * (n : ℝ) ^ 2 *
            ((n : ℝ) ^ 10 / 2) := by
          have e : (n : ℝ) ^ (-(10:ℝ)) * (n : ℝ) ^ (B₀ + 30) =
              (n : ℝ) ^ (B₀ + 8) * (n : ℝ) ^ 2 * (n : ℝ) ^ 10 := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_natCast (n : ℝ) 10,
              ← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
            congr 1; push_cast; ring
          rw [ht]
          linear_combination (D / 2) * e
        rw [h4, hN]
        have h5 : (16 : ℝ) ≤ (n : ℝ) ^ 10 :=
          le_trans (by linarith) (le_self_pow₀ hn1 (by norm_num))
        have h6 : 0 ≤ D * (n : ℝ) ^ (B₀ + 8) * (n : ℝ) ^ 2 :=
          mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg hn0.le _)) (sq_nonneg _)
        have h7 := mul_le_mul_of_nonneg_left h5 h6
        linarith)
      (by
        have h2 := hL.lines
        have h3 : 0 ≤ Real.log n := Real.log_nonneg hn1
        have h4 : (B₀ + 30) * Real.log n ≤ (B₀ + 100) * Real.log n :=
          mul_le_mul_of_nonneg_right (by linarith) h3
        linarith)
    refine h1.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [le_div_iff₀ (by positivity)]
    have h2 : X * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ (-(10:ℝ)) := by
      rw [hX, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
    have h3 : 2 * ((n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have h4 := mul_le_mul_of_nonneg_right hnR (sq_nonneg (n : ℝ))
      rw [pow_succ (n : ℝ) 2]
      nlinarith
    have hX0 : 0 ≤ X := Real.rpow_nonneg hn0.le _
    have h5 := mul_le_mul_of_nonneg_left h3 hX0
    have h6 := mul_le_mul_of_nonneg_right (h5.trans h2) hD.le
    rw [ht]; linarith
  -- (iii) lists
  set Li : Fin n → Finset (Sym2 (V n)) := fun i =>
    (freeE M).filter fun e => IsDir i e ∧ ∀ v ∈ e, v ∈ A with hLi
  set z : ℝ := t / (2 * n) with hz
  have hz0 : 0 < z := by positivity
  set bad3 : Fin n → DrawState n → Prop := fun i ω =>
    ∑ e ∈ Li i \ (chords M ω.1 ω.2 ∩ BB), (Y e / 2) * prodEnds (ellOf M ω.1 Y) e <
      (1 - C * zetaP n) * ∑ e ∈ Li i, Y e / 2 - z with hbad3
  have hlist : ∀ i, μ.prob (bad3 i) ≤ C * ex := by
    intro i
    rcases (Li i).eq_empty_or_nonempty with he | hne
    · have : μ.prob (bad3 i) = 0 := by
        refine le_antisymm ?_ (prob_nonneg μ _)
        have h1 : μ.prob (bad3 i) ≤ μ.prob (fun _ => False) := prob_mono μ fun ω _ h => by
          simp only [hbad3, he, empty_sdiff, sum_empty, mul_zero, zero_sub] at h
          linarith
        exact h1.trans (by simp [FinDist.prob])
      rw [this]
      exact mul_nonneg hC.le (Real.exp_nonneg _)
    have hsubf : Li i ⊆ freeE M := filter_subset _ _
    have hmatch : ∀ v, deg (Li i) v ≤ 1 := by
      intro v
      refine card_le_one.2 fun a ha b hb => ?_
      have key : ∀ e ∈ (Li i).filter (fun e => v ∈ e), e = s(v, fl i v) := by
        intro e he
        obtain ⟨h1, h2⟩ := mem_filter.1 he
        obtain ⟨u, hu⟩ := (mem_filter.1 h1).2.1
        rw [hu] at h2 ⊢
        rcases Sym2.mem_iff.1 h2 with h | h
        · rw [h]
        · rw [h, show fl i (RuskeySavage.flip i u) = u from RuskeySavage.flip_flip i u,
            Sym2.eq_swap]
      rw [key a ha, key b hb]
    have hy : ∀ e, 0 ≤ Y e / 2 ∧ Y e / 2 ≤ 1 := by
      intro e
      have h2 : Y e ≤ 2 := by
        induction e using Sym2.ind with
        | h u v => exact (hY.le_wdeg u v).trans (hDat.Y_high u)
      exact ⟨by linarith [hY.nonneg e], by linarith⟩
    have h1 := hμ.lists (Li i) hsubf hmatch hne (fun e => Y e / 2) hy z hz0
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
    rw [neg_mul, neg_mul, neg_div, neg_le_neg_iff]
    have hcard : ((Li i).card : ℝ) ≤ N := by
      refine le_trans ?_ hBA
      unfold innerCount
      exact_mod_cast card_le_card fun e he => mem_filter.2
        ⟨hsubf he, Or.inl (mem_filter.1 he).2.2⟩
    have hcard0 : (0 : ℝ) < (Li i).card := by exact_mod_cast card_pos.2 hne
    rw [le_div_iff₀ hcard0]
    have hq4 : (n : ℝ) ^ (-(4 / 100000) : ℝ) ≤ 16 * qP n ^ 4 := by
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) (qP_bounds h1n).2.le 4
      have e : ((n : ℝ) ^ (-(1 / 100000) : ℝ)) ^ 4 = (n : ℝ) ^ (-(4 / 100000) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      rw [e, mul_pow] at h2
      norm_num at h2 ⊢
      linarith
    have hXD : D * X * (Li i).card ≤ D * X * N :=
      mul_le_mul_of_nonneg_left hcard (mul_nonneg hD.le (Real.rpow_nonneg hn0.le _))
    refine hXD.trans ?_
    have h3 : 64 * (X * (n : ℝ) ^ (B₀ + 8)) ≤
        c * (n : ℝ) ^ (-(4 / 100000) : ℝ) * ((n : ℝ) ^ (-(10:ℝ)) / (2 * n)) ^ 2 * 4 := by
      have e1 : ((n : ℝ) ^ (-(10:ℝ)) / (2 * n)) ^ 2 * 4 = (n : ℝ) ^ (-(22:ℝ)) := by
        have e2 : (n : ℝ) ^ (-(10:ℝ)) / n = (n : ℝ) ^ (-(11:ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn0]; norm_num
        have e3 : ((n : ℝ) ^ (-(11:ℝ))) ^ 2 = (n : ℝ) ^ (-(22:ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
        rw [← e3, ← e2]; ring
      have e4 : c * (n : ℝ) ^ (-(4 / 100000) : ℝ) * ((n : ℝ) ^ (-(10:ℝ)) / (2 * n)) ^ 2 * 4 =
          c * ((n : ℝ) ^ (-(4 / 100000) : ℝ) * (n : ℝ) ^ (-(22:ℝ))) := by
        rw [← e1]; ring
      rw [e4, hX, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      have h4 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(B₀ + 31) + (B₀ + 8)) ≤
          (n : ℝ) ^ (-(4 / 100000) + -(22:ℝ)) := by
        rw [← Real.rpow_add hn0]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have h5 := mul_le_mul_of_nonneg_right hL.lists
        (Real.rpow_nonneg hn0.le (-(B₀ + 31) + (B₀ + 8)))
      have h6 := mul_le_mul_of_nonneg_left h4 hc.le
      linarith
    have h7 : c * (n : ℝ) ^ (-(4 / 100000) : ℝ) * ((n : ℝ) ^ (-(10:ℝ)) / (2 * n)) ^ 2 * 4 ≤
        c * (16 * qP n ^ 4) * ((n : ℝ) ^ (-(10:ℝ)) / (2 * n)) ^ 2 * 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq4 hc.le) (sq_nonneg _)) (by norm_num)
    have h8 := mul_le_mul_of_nonneg_right (h3.trans h7) (sq_nonneg D)
    have e5 : D * X * N = X * (n : ℝ) ^ (B₀ + 8) * D ^ 2 := by rw [hN]; ring
    have e6 : c * qP n ^ 4 * z ^ 2 =
        c * (16 * qP n ^ 4) * ((n : ℝ) ^ (-(10:ℝ)) / (2 * n)) ^ 2 * 4 * D ^ 2 / 64 := by
      rw [hz, ht]; ring
    rw [e5, e6]
    linarith
  -- conclusion
  have hgood : μ.prob (fun ω => ¬ CutTests C D M Y BB ω.1 ω.2 ψ w) ≤
      μ.prob (fun ω => ((t < 1 * Z ω ∨ t < -1 * Z ω) ∨
        (t / 2 < ((badb (indV ψ) ω ∩ K).card : ℝ) ∨
          t / 2 < ((badb (fun _ => 1) ω ∩ K).card : ℝ))) ∨ ∃ i ∈ univ, bad3 i ω) := by
    refine prob_mono μ fun ω _ h => ?_
    by_contra hcon
    simp only [not_or, not_lt, not_exists, not_and] at hcon
    obtain ⟨⟨⟨hz1, hz2⟩, hb1, hb2⟩, hb3⟩ := hcon
    refine h ⟨?_, ?_, ?_⟩
    · -- balance
      have h1 : muOf (fun v => dOf M ω.1 v - (n : ℝ) ^ (-20 : ℝ) * wdeg Y v) A =
          muOf (dOf M ω.1) A - (n : ℝ) ^ (-20 : ℝ) * (massIn Y A - massIn Y Aᶜ) := by
        rw [← muOf_wdeg hY]
        unfold muOf
        rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]; ring
      have h2 : |(n : ℝ) ^ (-20 : ℝ) * (massIn Y A - massIn Y Aᶜ)| ≤ t := by
        have hm1 := massIn_nonneg hY.nonneg A
        have hm2 := massIn_nonneg hY.nonneg Aᶜ
        have h3 : |massIn Y A - massIn Y Aᶜ| ≤ cutE Y A := by
          rw [cutE_eq hY, abs_le]; constructor <;> linarith
        have h4 : (0:ℝ) ≤ (n : ℝ) ^ (-20 : ℝ) := Real.rpow_nonneg hn0.le _
        rw [abs_mul, abs_of_nonneg h4]
        refine (mul_le_mul_of_nonneg_left (h3.trans hEA) h4).trans ?_
        rw [ht, ← mul_assoc, ← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_add hn0]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hD.le
      have h5 : |Z ω| ≤ t := abs_le.2 ⟨by linarith, by linarith⟩
      show |muOf (fun v => dOf M ω.1 v - (n : ℝ) ^ (-20 : ℝ) * wdeg Y v) A -
        (massIn Y A - massIn Y Aᶜ)| ≤ 2 * t
      rw [h1]
      have e : muOf (dOf M ω.1) A - (n : ℝ) ^ (-20 : ℝ) * (massIn Y A - massIn Y Aᶜ) -
          (massIn Y A - massIn Y Aᶜ) =
          Z ω - (n : ℝ) ^ (-20 : ℝ) * (massIn Y A - massIn Y Aᶜ) := by
        simp only [hZ]; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith
    · -- lines
      refine le_trans (Nat.cast_le.2 (card_le_card (t := (badb (indV ψ) ω ∩ K) ∪
        (badb (fun _ => 1) ω ∩ K)) fun v hv => ?_)) ?_
      · obtain ⟨⟨u, hu, hne⟩, hbig⟩ := (mem_filter.1 hv).2
        have hvK : v ∈ K := mem_filter.2 ⟨mem_univ _, u, hu, hne⟩
        rcases hbig with h1 | h1
        · refine mem_union_left _ (mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, hvK⟩)
          have e : (fun u => (ellOf M ω.1 Y u - 1) * indV ψ u) =
              fun u => if u ∈ ψ then ellOf M ω.1 Y u - 1 else 0 := by
            funext a; unfold indV; split_ifs <;> simp
          rw [e]; exact h1
        · refine mem_union_right _ (mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, hvK⟩)
          simp only [mul_one]; exact h1
      · have h1 : (((badb (indV ψ) ω ∩ K) ∪ (badb (fun _ => 1) ω ∩ K)).card : ℝ) ≤
            (badb (indV ψ) ω ∩ K).card + (badb (fun _ => 1) ω ∩ K).card := by
          exact_mod_cast card_union_le _ _
        show _ ≤ t
        linarith
    · -- lists
      set T : Sym2 (V n) → ℝ := fun e =>
        if e ∈ chords M ω.1 ω.2 ∩ BB then 0 else Y e * prodEnds (ellOf M ω.1 Y) e with hT
      have hsplit : ∀ f : Sym2 (V n) → ℝ, (∀ e, e ∉ freeE M → f e = 0) →
          massIn f A = ∑ i, ∑ e ∈ Li i, f e := by
        intro f hf
        have hdisj : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint Li := by
          intro i _ j _ hij
          refine Finset.disjoint_left.2 fun e he he' => hij ?_
          obtain ⟨u, hu⟩ := (mem_filter.1 he).2.1
          have h2 := (mem_filter.1 he').2.1
          rw [hu] at h2
          exact (isDir_mk_iff.1 h2).symm
        rw [← sum_biUnion hdisj, massIn_eq]
        symm
        have hsub : ∀ e ∈ univ.biUnion Li, f e = restrictTo f A e := by
          intro e he
          obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
          unfold restrictTo
          rw [if_pos (mem_filter.1 hi).2.2]
        rw [sum_congr rfl hsub]
        refine sum_subset (subset_univ _) fun e _ he => ?_
        unfold restrictTo
        split_ifs with h1
        swap
        · rfl
        by_contra h2
        have h3 : e ∈ freeE M := by
          by_contra h4; exact h2 (hf e h4)
        apply he
        induction e using Sym2.ind with
        | h a b =>
          obtain ⟨i, hi⟩ := adj_iff_flip.1 (adj_of_free h3)
          exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨h3, ⟨a, by rw [hi]⟩, h1⟩⟩
      have hTf : massIn T A = ∑ i, ∑ e ∈ Li i, T e := hsplit T fun e he => by
        simp only [hT, hY.off e he, zero_mul, ite_self]
      have hYf : massIn Y A = ∑ i, ∑ e ∈ Li i, Y e := hsplit Y fun e he => hY.off e he
      have h1 : ∀ i, (1 - C * zetaP n) * (∑ e ∈ Li i, Y e) - 2 * z ≤ ∑ e ∈ Li i, T e := by
        intro i
        have h2 := hb3 i (mem_univ _)
        simp only [hbad3, not_lt] at h2
        have h3 : ∑ e ∈ Li i \ (chords M ω.1 ω.2 ∩ BB),
            (Y e / 2) * prodEnds (ellOf M ω.1 Y) e = (∑ e ∈ Li i, T e) / 2 := by
          have e1 : Li i \ (chords M ω.1 ω.2 ∩ BB) =
              (Li i).filter (fun e => e ∉ chords M ω.1 ω.2 ∩ BB) := sdiff_eq_filter _ _
          rw [e1, sum_filter, sum_div]
          refine sum_congr rfl fun e _ => ?_
          simp only [hT]
          by_cases h : e ∈ chords M ω.1 ω.2 ∩ BB
          · rw [if_neg (not_not.2 h), if_pos h, zero_div]
          · rw [if_pos h, if_neg h]; ring
        rw [h3, ← sum_div] at h2
        linarith
      have h4 := sum_le_sum (s := univ) fun i _ => h1 i
      rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← hYf, ← hTf] at h4
      have e : (n : ℝ) * (2 * z) = t := by rw [hz]; field_simp
      rw [e] at h4
      exact h4
  have hZ1 := hbal 1 (Or.inl rfl)
  have hZ2 := hbal (-1) (Or.inr rfl)
  have hb1 := hlines (indV ψ) (fun u => by unfold indV; split_ifs <;> simp)
  have hb2 := hlines (fun _ => 1) (fun u => by simp)
  have hb3 : μ.prob (fun ω => ∃ i ∈ univ, bad3 i ω) ≤ n * (C * ex) := by
    refine (prob_exists_le μ univ bad3).trans ?_
    have := sum_le_card_nsmul univ (fun i => μ.prob (bad3 i)) (C * ex) fun i _ => hlist i
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  refine hgood.trans ((prob_or_le μ _ _).trans ?_)
  refine le_trans (add_le_add ((prob_or_le μ _ _).trans
    (add_le_add (prob_or_le μ _ _) (prob_or_le μ _ _))) le_rfl) ?_
  linarith

set_option maxHeartbeats 1000000 in
/-- **The lemma on the cut tests.** -/
theorem stepCutTests : StepCutTests := by
  classical
  intro B₀ c C hB hc hC L C₀ hLB hC₀B
  refine ⟨fun n => 2 * Real.exp (-n), ?_, ?_⟩
  · have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul (2:ℝ)
    simpa using h
  have hpoly : ∀ᶠ n : ℕ in atTop, 16 * (4 + n * C) * (n + 2) ≤ Real.exp n := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 one_pos).comp
      tendsto_natCast_atTop_atTop
    have hε : (0:ℝ) < 1 / (16 * (4 + C) * 3) := by positivity
    filter_upwards [h.eventually_le_const hε, eventually_ge_atTop 1] with n hn h1
    simp only [Function.comp_apply, Real.rpow_two, neg_one_mul] at hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity),
      one_mul] at hn
    refine le_trans ?_ hn
    have h2 : 4 + (n:ℝ) * C ≤ (4 + C) * n := by nlinarith
    have h3 : (n:ℝ) + 2 ≤ 3 * n := by linarith
    have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
    nlinarith
  obtain ⟨n₀, h₀⟩ := exists_forall_ge ((eventually_tlarge B₀ c C hc).and hpoly)
  refine ⟨n₀, fun n hn M o k x Y BB Pj FD WD μ hDat hNets hμ => ?_⟩
  obtain ⟨hL, hpol⟩ := h₀ n hn
  have hn100 := hL.n100
  have h1n : 1 ≤ n := by omega
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn100
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hY := hDat.Y_weight
  set H : ℕ := ⌈8 * ((4 : ℝ) + 2)⌉₊ + 2 with hH
  have hH50 : H = 50 := by
    rw [hH, show 8 * ((4 : ℝ) + 2) = ((48:ℕ):ℝ) by norm_num, Nat.ceil_natCast]
  set bad : DrawState n → Finset (V n) := fun ω =>
    univ.filter fun v => qP n / 8 < |iterP (walkOf Y) 1 (fun u => ellOf M ω.1 Y u - 1) v| with hbad
  -- the balls
  have hballs : ∀ z : V n, μ.prob (fun ω => (n : ℝ) ^ (4:ℕ) < ((bad ω ∩ RuskeySavage.ball z H).card : ℝ)) ≤
      Real.exp (-(2 * n)) := by
    intro z
    have h1 := prob_many μ bad (RuskeySavage.ball z H) (M := (n : ℝ) ^ (4:ℕ))
      (lam := (qP n ^ 46)⁻¹ / 1024 - Real.log 2) (E := 100) (by positivity) h1n
      (fun I hI => by
        have h2 := line_estimate hL.qsmall h1n hμ hDat (fun _ => 1) (fun _ => by simp) I hI
        refine le_trans (prob_mono μ fun ω _ h v hv => ?_) h2
        have h3 := (mem_filter.1 (h hv)).2
        simp only [mul_one]
        exact h3)
      (by
        have h2 : (RuskeySavage.ball z H).card ≤ (n + 1) ^ 50 := hH50 ▸ card_ball_le z H
        have h3 : ((RuskeySavage.ball z H).card : ℝ) ≤ ((n:ℝ) + 1) ^ 50 := by exact_mod_cast h2
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((n:ℝ) + 1))
        rw [← pow_add] at h4
        refine h4.trans ?_
        have h5 : (n:ℝ) + 1 ≤ (n:ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ n by linarith) hn0.le
          rw [sq]; linarith
        refine (pow_le_pow_left₀ (by positivity) h5 (50 + 2)).trans ?_
        rw [← pow_mul, show (100:ℝ) = ((100:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← pow_add])
      (by
        have h2 := hL.lines
        have h3 : 0 ≤ Real.log n := Real.log_nonneg hn1
        have h4 : (100:ℝ) * Real.log n ≤ (B₀ + 100) * Real.log n :=
          mul_le_mul_of_nonneg_right (by linarith) h3
        linarith)
    refine h1.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [le_div_iff₀ (by positivity)]
    have h2 : ((n:ℝ) + 1) ^ 2 ≤ 2 * (n:ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ n by linarith) hn0.le
      have e : ((n:ℝ) + 1) ^ 2 = n * n + 2 * n + 1 := by ring
      rw [e, sq]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2 * n by positivity)
    have h4 := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ n by linarith) (pow_nonneg hn0.le 3)
    have e1 : (n:ℝ) ^ (4:ℕ) = n * (n:ℝ) ^ 3 := by ring
    have e2 : 2 * (n:ℝ) * (2 * (n:ℝ) ^ 2) = 4 * (n:ℝ) ^ 3 := by ring
    linarith
  -- the tests
  set S : Finset ℕ := (range (n + 2)).filter fun i => (n : ℝ) ^ C₀ ≤ 2 ^ i ∧ (2:ℝ) ^ i ≤ 2 * 2 ^ n
    with hS
  set T : ℕ → DrawState n → Prop := fun i ω =>
    ∃ p ∈ FD i ×ˢ WD i, ¬ CutTests C (2 ^ i) M Y BB ω.1 ω.2 p.1 p.2 with hT
  have htests : ∀ i ∈ S, μ.prob (T i) ≤ 16 * (4 + n * C) * Real.exp (-(2 * n)) := by
    intro i hi
    obtain ⟨-, hiC, -⟩ := mem_filter.1 hi
    set D : ℝ := 2 ^ i with hD
    have hD0 : 0 < D := by positivity
    have hN := hNets i
    set X : ℝ := (n : ℝ) ^ (-(B₀ + 31)) with hX
    set E : ℝ := (n : ℝ) ^ (-L) * D with hE
    have hxE : 2 * E + 2 * n ≤ D * X := by
      have h1 : 4 * (n : ℝ) ^ (-L) ≤ X := by
        have h2 : (n : ℝ) ^ (-L) * n ≤ X := by
          have e : (n : ℝ) ^ (-L) * n = (n : ℝ) ^ (-L + 1) := by
            rw [Real.rpow_add hn0, Real.rpow_one]
          rw [e, hX]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have h3 := mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ n by linarith)
          (Real.rpow_nonneg hn0.le (-L))
        linarith
      have h4 : 4 * (n:ℝ) ≤ D * X := by
        have h5 : (n : ℝ) ^ (2:ℝ) ≤ D * X := by
          have h6 := mul_le_mul_of_nonneg_right hiC (Real.rpow_nonneg hn0.le (-(B₀ + 31)))
          rw [← Real.rpow_add hn0] at h6
          exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) h6
        rw [Real.rpow_two] at h5
        have h7 := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ n by linarith) hn0.le
        have e : (n:ℝ) ^ 2 = n * n := sq _
        linarith
      have h8 := mul_le_mul_of_nonneg_right h1 hD0.le
      have e : 4 * (n:ℝ) ^ (-L) * D = 4 * E := by rw [hE]; ring
      linarith
    have h1 : μ.prob (T i) ≤ ∑ p ∈ FD i ×ˢ WD i,
        μ.prob (fun ω => ¬ CutTests C D M Y BB ω.1 ω.2 p.1 p.2) :=
      prob_exists_le μ _ _
    have h2 : ∀ p ∈ FD i ×ˢ WD i, μ.prob (fun ω => ¬ CutTests C D M Y BB ω.1 ω.2 p.1 p.2) ≤
        (4 + n * C) * Real.exp (-(D * X)) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.1 hp
      exact tests_one hL hB.le hc hC hμ hDat hD0 (hN.F_cost _ hp1) (hN.W_size _ hp2)
    have h3 := h1.trans (sum_le_card_nsmul _ _ _ h2)
    rw [nsmul_eq_mul, card_product] at h3
    push_cast at h3
    refine h3.trans ?_
    have h4 := mul_le_mul hN.card_F hN.card_W (Nat.cast_nonneg _) (by positivity)
    rw [← hE] at h4
    have h5 := mul_le_mul_of_nonneg_right h4
      (show (0:ℝ) ≤ (4 + n * C) * Real.exp (-(D * X)) by positivity)
    refine h5.trans ?_
    have e : 4 * Real.exp E * (4 * Real.exp E) * ((4 + n * C) * Real.exp (-(D * X))) =
        16 * (4 + n * C) * Real.exp (2 * E - D * X) := by
      rw [show 2 * E - D * X = E + E + -(D * X) by ring, Real.exp_add, Real.exp_add]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have hmain : μ.prob (fun ω => ¬ ((∀ z, (((bad ω) ∩ RuskeySavage.ball z H).card : ℝ) ≤ (n : ℝ) ^ (4:ℕ)) ∧
      ∀ i : ℕ, (n : ℝ) ^ C₀ ≤ 2 ^ i → (2:ℝ) ^ i ≤ 2 * 2 ^ n → ∀ ψ ∈ FD i, ∀ w ∈ WD i,
        CutTests C (2 ^ i) M Y BB ω.1 ω.2 ψ w)) ≤ 2 * Real.exp (-n) := by
    have h1 : μ.prob (fun ω => ¬ ((∀ z, (((bad ω) ∩ RuskeySavage.ball z H).card : ℝ) ≤ (n : ℝ) ^ (4:ℕ)) ∧
        ∀ i : ℕ, (n : ℝ) ^ C₀ ≤ 2 ^ i → (2:ℝ) ^ i ≤ 2 * 2 ^ n → ∀ ψ ∈ FD i, ∀ w ∈ WD i,
          CutTests C (2 ^ i) M Y BB ω.1 ω.2 ψ w)) ≤
        μ.prob (fun ω => (∃ z ∈ univ, (n : ℝ) ^ (4:ℕ) <
          ((bad ω ∩ RuskeySavage.ball z H).card : ℝ)) ∨ ∃ i ∈ S, T i ω) := by
      refine prob_mono μ fun ω _ h => ?_
      by_contra hcon
      rw [not_or] at hcon
      refine h ⟨fun z => ?_, fun i hi1 hi2 ψ hψ w hw => ?_⟩
      · exact not_lt.1 fun hz => hcon.1 ⟨z, mem_univ _, hz⟩
      · by_contra hc'
        have hin : i ∈ S := by
          refine mem_filter.2 ⟨mem_range.2 ?_, hi1, hi2⟩
          have h2 : (2:ℝ) ^ i ≤ 2 ^ (n + 1) := by rw [pow_succ']; exact hi2
          have := (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).1 h2
          omega
        exact hcon.2 ⟨i, hin, (ψ, w), mem_product.2 ⟨hψ, hw⟩, hc'⟩
    refine h1.trans ((prob_or_le μ _ _).trans ?_)
    have h2 := (prob_exists_le μ univ fun z ω => (n : ℝ) ^ (4:ℕ) <
      ((bad ω ∩ RuskeySavage.ball z H).card : ℝ)).trans
      (sum_le_card_nsmul univ _ _ fun z _ => hballs z)
    have h3 := (prob_exists_le μ S T).trans (sum_le_card_nsmul S _ _ htests)
    rw [nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
    rw [nsmul_eq_mul] at h3
    have h4 : ((2 ^ n : ℕ) : ℝ) * Real.exp (-(2 * n)) ≤ Real.exp (-n) := by
      have h5 : ((2 ^ n : ℕ) : ℝ) ≤ Real.exp n := by
        have h6 : (2:ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp 1; linarith
        have h7 := pow_le_pow_left₀ zero_le_two h6 n
        rw [← Real.exp_nat_mul, mul_one] at h7
        exact_mod_cast h7
      refine (mul_le_mul_of_nonneg_right h5 (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add]; ring_nf
    have h8 : (S.card : ℝ) * (16 * (4 + n * C) * Real.exp (-(2 * n))) ≤ Real.exp (-n) := by
      have h9 : (S.card : ℝ) ≤ n + 2 := by
        exact_mod_cast (card_filter_le _ _).trans (card_range _).le
      refine (mul_le_mul_of_nonneg_right h9 (by positivity)).trans ?_
      have h10 := mul_le_mul_of_nonneg_right hpol (Real.exp_nonneg (-(2 * (n:ℝ))))
      have e : Real.exp n * Real.exp (-(2 * (n:ℝ))) = Real.exp (-n) := by
        rw [← Real.exp_add]; ring_nf
      rw [e] at h10
      refine le_trans (le_of_eq (by ring)) h10
    linarith
  exact hmain

end Combined.Flow
