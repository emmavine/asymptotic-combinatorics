module

public import DenseHost.Templates.Section13

@[expose] public section

/-!
# `Section13`: assembly
-/

namespace DenseHost.Templates

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential DenseHost.Reference
open scoped Classical Topology

noncomputable section

/-- A quadratic which is small at three separated points is small on a bounded set. -/
lemma quad_le {b0 b1 b2 y y1 y2 y3 Y η s : ℝ} (hs : 0 < s) (h12 : s ≤ |y1 - y2|) (h13 : s ≤ |y1 - y3|)
    (h23 : s ≤ |y2 - y3|) (hy : |y - y1| ≤ Y ∧ |y - y2| ≤ Y ∧ |y - y3| ≤ Y)
    (e1 : |b0 + b1 * y1 + b2 * y1 ^ 2| ≤ η) (e2 : |b0 + b1 * y2 + b2 * y2 ^ 2| ≤ η)
    (e3 : |b0 + b1 * y3 + b2 * y3 ^ 2| ≤ η) :
    |b0 + b1 * y + b2 * y ^ 2| ≤ 3 * (Y ^ 2 / s ^ 2) * η := by
  have hY : 0 ≤ Y := (abs_nonneg _).trans hy.1
  have hη : 0 ≤ η := (abs_nonneg _).trans e1
  have n12 : y1 - y2 ≠ 0 := abs_pos.1 (hs.trans_le h12)
  have n13 : y1 - y3 ≠ 0 := abs_pos.1 (hs.trans_le h13)
  have n23 : y2 - y3 ≠ 0 := abs_pos.1 (hs.trans_le h23)
  have n21 : y2 - y1 ≠ 0 := fun h => n12 (by linarith)
  have n31 : y3 - y1 ≠ 0 := fun h => n13 (by linarith)
  have n32 : y3 - y2 ≠ 0 := fun h => n23 (by linarith)
  have key : b0 + b1 * y + b2 * y ^ 2 =
      (b0 + b1 * y1 + b2 * y1 ^ 2) * ((y - y2) * (y - y3) / ((y1 - y2) * (y1 - y3))) +
      (b0 + b1 * y2 + b2 * y2 ^ 2) * ((y - y1) * (y - y3) / ((y2 - y1) * (y2 - y3))) +
      (b0 + b1 * y3 + b2 * y3 ^ 2) * ((y - y1) * (y - y2) / ((y3 - y1) * (y3 - y2))) := by
    field_simp
    ring
  have term : ∀ {v u w d f : ℝ}, |v| ≤ η → |u| ≤ Y → |w| ≤ Y → s ≤ |d| → s ≤ |f| →
      |v * (u * w / (d * f))| ≤ Y ^ 2 / s ^ 2 * η := by
    intro v u w d f hv hu hw hd hf
    rw [abs_mul, abs_div, abs_mul, abs_mul, mul_comm (Y ^ 2 / s ^ 2)]
    refine mul_le_mul hv ?_ (by positivity) hη
    refine div_le_div₀ (sq_nonneg _) ?_ (pow_pos hs 2) ?_
    · rw [sq]; exact mul_le_mul hu hw (abs_nonneg _) hY
    · rw [sq]; exact mul_le_mul hd hf hs.le (abs_nonneg _)
  have h21 : s ≤ |y2 - y1| := by rwa [abs_sub_comm]
  have h31 : s ≤ |y3 - y1| := by rwa [abs_sub_comm]
  have h32 : s ≤ |y3 - y2| := by rwa [abs_sub_comm]
  rw [key]
  have t1 := term e1 hy.2.1 hy.2.2 h12 h13
  have t2 := term e2 hy.1 hy.2.2 h21 h23
  have t3 := term e3 hy.1 hy.2.1 h31 h32
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith

/-- A monomial of total degree one. -/
lemma mdeg_one {μ : Type*} [Fintype μ] (s : Option μ →₀ ℕ) (h : mdeg s = 1) :
    ∃ F0 : μ, ∀ f : μ → ℝ, ∏ F, f F ^ s (some F) = f F0 := by
  have hc : Fintype.card (Σ F : μ, Fin (s (some F))) = 1 := by rw [← card_univ, card_sig, h]
  obtain ⟨p0, hp0⟩ := Fintype.card_eq_one_iff.1 hc
  refine ⟨p0.1, fun f => ?_⟩
  have h1 := mono_eq s 1 f
  unfold mono at h1
  rw [one_pow, one_mul, one_mul] at h1
  rw [h1]
  exact Fintype.prod_eq_single p0 fun x hx => absurd (hp0 x) hx

/-- Every term of `Λ` has a mean which is a quadratic in `y = (N-1)/j`, up to `o(1/N)`. -/
lemma term_quad {c1 : ℝ} (hc1 : 0 < c1) (hc11 : c1 ≤ 1) (L : ℕ) (a : ℕ → (Option (Motif L) →₀ ℕ) → ℝ)
    (Ca : ℝ) (ha : ∀ n s, |a n s| ≤ Ca) (s : Option (Motif L) →₀ ℕ) :
    ∃ q0 q1 q2 : ℕ → ℝ, ∀ η > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, c1 * ((2 * n : ℕ) : ℝ) ≤ j → j ≤ dg n →
      |((2 * n : ℕ) : ℝ) * a n s * Emu (2 * n) j (fun H => mono s (1 / (j : ℝ))
          fun F : Motif L => Tm F.1.2 j H / ((2 * n : ℕ) : ℝ)) -
        (q0 n + q1 n * ((dg n : ℝ) / j) + q2 n * ((dg n : ℝ) / j) ^ 2)| ≤ η / ((2 * n : ℕ) : ℝ) := by
  have hF : ∀ F : Motif L, F.1.2.Connected ∧ F.1.1.val ≤ F.1.2.edgeFinset.card := fun F =>
    ⟨F.2.1, Motifs.v_le_edges F.2.1 F.2.2.1⟩
  have hCa0 : 0 ≤ Ca := (abs_nonneg _).trans (ha 0 s)
  have hmono : ∀ (n j : ℕ) (H : SimpleGraph (Fin (2 * n))),
      mono s (1 / (j : ℝ)) (fun F : Motif L => Tm F.1.2 j H / ((2 * n : ℕ) : ℝ)) =
        (1 / (j : ℝ)) ^ s none * ((∏ F : Motif L, Tm F.1.2 j H ^ s (some F)) / ((2 * n : ℕ) : ℝ) ^ mdeg s) := by
    intro n j H
    rw [mono_div]
    unfold mono mdeg
    ring
  have basic : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, c1 * ((2 * n : ℕ) : ℝ) ≤ j → j ≤ dg n →
      0 < ((2 * n : ℕ) : ℝ) ∧ (0 : ℝ) < j ∧ 1 ≤ j ∧ (0 : ℝ) < (dg n : ℝ) ∧ 0 < n := by
    filter_upwards [eventually_ge_atTop 1] with n hn j hj hjd
    have N0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    have j0 : (0 : ℝ) < j := lt_of_lt_of_le (mul_pos hc1 N0) hj
    exact ⟨N0, j0, by exact_mod_cast j0, by exact_mod_cast (show 0 < dg n by unfold dg; omega), by omega⟩
  by_cases hbig : 3 ≤ s none + mdeg s
  · refine ⟨0, 0, 0, fun η hη => ?_⟩
    filter_upwards [basic, ev_div_le (Ca * c1⁻¹ ^ (s none + mdeg s)) hη,
      ev_le_N (max 1 c1⁻¹)] with n hn hdiv hlarge j hj hjd
    obtain ⟨N0, j0, j1, -, hn0⟩ := hn j hj hjd
    set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
    simp only [Pi.zero_apply, zero_mul, add_zero, sub_zero]
    set k := s none + mdeg s with hk
    have hne := regs_ne (n := n) (j := j) hn0 j1 hjd
    have hcN : 1 ≤ c1 * N := by
      have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hlarge) hc1.le
      rwa [mul_inv_cancel₀ hc1.ne'] at this
    have hb : ∀ H ∈ regs (2 * n) j, |mono s (1 / (j : ℝ)) (fun F : Motif L => Tm F.1.2 j H / N)| ≤
        (1 / (c1 * N)) ^ k := by
      intro H hH
      have hreg : IsRegular H j := by
        unfold regs at hH; exact (mem_filter.1 hH).2
      have hx : 1 / (j : ℝ) ≤ 1 / (c1 * N) := one_div_le_one_div_of_le (mul_pos hc1 N0) hj
      have hy : ∀ F : Motif L, |Tm F.1.2 j H / N| ≤ 1 / (c1 * N) := by
        intro F
        have h0 : 0 ≤ Tm F.1.2 j H := by
          unfold Tm inj; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg j0.le _)
        rw [abs_of_nonneg (div_nonneg h0 N0.le)]
        have h1 : Tm F.1.2 j H ≤ c1⁻¹ :=
          embs_div_le (hF F).1 (hF F).2 H hreg hc1 (by omega) hj
        rw [one_div, mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 N0.le)
      unfold mono
      rw [abs_mul, abs_pow, abs_prod, hk, pow_add]
      refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      · rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / j)]
        exact pow_le_pow_left₀ (by positivity) hx _
      · unfold mdeg
        rw [← prod_pow_eq_pow_sum]
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun F _ => ?_
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy F) _
    have hE : |Emu (2 * n) j (fun H => mono s (1 / (j : ℝ)) fun F : Motif L => Tm F.1.2 j H / N)| ≤
        (1 / (c1 * N)) ^ k := by
      refine (emu_abs _ _ _).trans ((emu_le hb).trans_eq (emu_const hne _))
    have h3 : (1 / (c1 * N)) ^ k ≤ (1 / (c1 * N)) ^ 3 * 1 := by
      rw [mul_one]
      exact pow_le_pow_of_le_one (by positivity) ((div_le_one (mul_pos hc1 N0)).2 hcN) hbig
    rw [abs_mul, abs_mul, abs_of_pos N0]
    have h4 : N * |a n s| * |Emu (2 * n) j (fun H => mono s (1 / (j : ℝ)) fun F : Motif L => Tm F.1.2 j H / N)| ≤
        N * Ca * (1 / (c1 * N)) ^ k :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ha n s) N0.le) hE (abs_nonneg _) (mul_nonneg N0.le hCa0)
    refine h4.trans ?_
    have h5 : (1 / (c1 * N)) ^ k = c1⁻¹ ^ k * (N⁻¹) ^ k := by rw [one_div, mul_inv, mul_pow]
    have h6 : (N⁻¹) ^ k ≤ (N⁻¹) ^ 3 :=
      pow_le_pow_of_le_one (inv_nonneg.2 N0.le) (inv_le_one_of_one_le₀ ((le_max_left _ _).trans hlarge)) hbig
    rw [h5]
    have h7 : N * Ca * (c1⁻¹ ^ k * (N⁻¹) ^ 3) = (Ca * c1⁻¹ ^ k / N) / N := by
      field_simp
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (pow_nonneg (inv_nonneg.2 hc1.le) _))
      (mul_nonneg N0.le hCa0)).trans ?_
    rw [h7]
    exact div_le_div_of_nonneg_right hdiv N0.le
  have hcases : (s none = 0 ∧ mdeg s = 0) ∨ (s none = 1 ∧ mdeg s = 0) ∨ (s none = 2 ∧ mdeg s = 0) ∨
      (s none = 0 ∧ mdeg s = 1) ∨ (s none = 1 ∧ mdeg s = 1) ∨ (s none = 0 ∧ mdeg s = 2) := by omega
  have hconst : mdeg s = 0 → ∀ (f : Motif L → ℝ), ∏ F, f F ^ s (some F) = 1 := by
    intro h f
    refine prod_eq_one fun F _ => ?_
    rw [(sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).1 h F (mem_univ _), pow_zero]
  have exact0 : mdeg s = 0 → ∀ (n j : ℕ), 0 < n → 1 ≤ j → j ≤ dg n →
      Emu (2 * n) j (fun H => mono s (1 / (j : ℝ)) fun F : Motif L => Tm F.1.2 j H / ((2 * n : ℕ) : ℝ)) =
        (1 / (j : ℝ)) ^ s none := by
    intro h n j hn0 j1 hjd
    have : (fun H : SimpleGraph (Fin (2 * n)) => mono s (1 / (j : ℝ))
        fun F : Motif L => Tm F.1.2 j H / ((2 * n : ℕ) : ℝ)) = fun _ => (1 / (j : ℝ)) ^ s none := by
      funext H
      unfold mono
      rw [hconst h, mul_one]
    rw [this, emu_const (regs_ne hn0 j1 hjd)]
  rcases hcases with ⟨h0, hm⟩ | ⟨h0, hm⟩ | ⟨h0, hm⟩ | ⟨h0, hm⟩ | ⟨h0, hm⟩ | ⟨h0, hm⟩
  · refine ⟨fun n => ((2 * n : ℕ) : ℝ) * a n s, 0, 0, fun η hη => ?_⟩
    filter_upwards [basic] with n hn j hj hjd
    obtain ⟨N0, j0, j1, d0, hn0⟩ := hn j hj hjd
    rw [exact0 hm n j hn0 j1 hjd, h0]
    simp only [pow_zero, mul_one, Pi.zero_apply, zero_mul, add_zero, sub_self, abs_zero]
    positivity
  · refine ⟨0, fun n => ((2 * n : ℕ) : ℝ) * a n s / (dg n : ℝ), 0, fun η hη => ?_⟩
    filter_upwards [basic] with n hn j hj hjd
    obtain ⟨N0, j0, j1, d0, hn0⟩ := hn j hj hjd
    rw [exact0 hm n j hn0 j1 hjd, h0]
    have e : ((2 * n : ℕ) : ℝ) * a n s * (1 / (j : ℝ)) ^ 1 =
        ((2 * n : ℕ) : ℝ) * a n s / (dg n : ℝ) * ((dg n : ℝ) / j) := by field_simp
    simp only [Pi.zero_apply, zero_mul, add_zero, zero_add, e, sub_self, abs_zero]
    positivity
  · refine ⟨0, 0, fun n => ((2 * n : ℕ) : ℝ) * a n s / (dg n : ℝ) ^ 2, fun η hη => ?_⟩
    filter_upwards [basic] with n hn j hj hjd
    obtain ⟨N0, j0, j1, d0, hn0⟩ := hn j hj hjd
    rw [exact0 hm n j hn0 j1 hjd, h0]
    have e : ((2 * n : ℕ) : ℝ) * a n s * (1 / (j : ℝ)) ^ 2 =
        ((2 * n : ℕ) : ℝ) * a n s / (dg n : ℝ) ^ 2 * ((dg n : ℝ) / j) ^ 2 := by field_simp
    simp only [Pi.zero_apply, zero_mul, add_zero, zero_add, e, sub_self, abs_zero]
    positivity
  · obtain ⟨F0, hF0⟩ := mdeg_one s hm
    refine ⟨fun n => a n s * tval n F0.1.2 * (1 + iota F0.1.2 / (dg n : ℝ)),
      fun n => -(a n s * tval n F0.1.2 * iota F0.1.2 / (dg n : ℝ)), 0, fun η hη => ?_⟩
    obtain ⟨η1, hη1def⟩ : ∃ x : ℝ, x = η / (Ca + 1) := ⟨_, rfl⟩
    have hη1 : 0 < η1 := by rw [hη1def]; positivity
    filter_upwards [basic, mean_one hc1 F0.1.2 (hF F0).2 hη1] with n hn h1 j hj hjd
    obtain ⟨N0, j0, j1, d0, hn0⟩ := hn j hj hjd
    set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
    have e0 : (fun H : SimpleGraph (Fin (2 * n)) => mono s (1 / (j : ℝ)) fun F : Motif L => Tm F.1.2 j H / N) =
        fun H => N⁻¹ * Tm F0.1.2 j H := by
      funext H
      rw [hN, hmono, h0, hm, hF0 fun F => Tm F.1.2 j H, pow_zero, one_mul, pow_one, ← hN, div_eq_inv_mul]
    rw [e0, emu_mul]
    have e1 : N * a n s * (N⁻¹ * Emu (2 * n) j (fun H => Tm F0.1.2 j H)) =
        a n s * Emu (2 * n) j (fun H => Tm F0.1.2 j H) := by field_simp
    have e2 : a n s * tval n F0.1.2 * (1 + iota F0.1.2 / (dg n : ℝ)) +
          -(a n s * tval n F0.1.2 * iota F0.1.2 / (dg n : ℝ)) * ((dg n : ℝ) / j) + 0 * ((dg n : ℝ) / j) ^ 2 =
        a n s * (tval n F0.1.2 * (1 - iota F0.1.2 * (1 / j - 1 / (dg n : ℝ)))) := by
      field_simp
      ring
    simp only [Pi.zero_apply]
    rw [e1, e2, ← mul_sub, abs_mul]
    have h2 := h1 j hj hjd
    refine (mul_le_mul (ha n s) h2 (abs_nonneg _) hCa0).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ N0.le
    rw [hη1def, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨F0, hF0⟩ := mdeg_one s hm
    refine ⟨0, fun n => a n s * tval n F0.1.2 / (dg n : ℝ), 0, fun η hη => ?_⟩
    obtain ⟨η1, hη1def⟩ : ∃ x : ℝ, x = c1 * η / (Ca + 1) := ⟨_, rfl⟩
    have hη1 : 0 < η1 := by rw [hη1def]; positivity
    filter_upwards [basic, mean_prod hc1 hc11 (fun _ : Unit => F0.1.1.val) (fun _ => F0.1.2)
      (fun _ => (hF F0).1) (fun _ => (hF F0).2) hη1] with n hn h1 j hj hjd
    obtain ⟨N0, j0, j1, d0, hn0⟩ := hn j hj hjd
    set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
    have e0 : (fun H : SimpleGraph (Fin (2 * n)) => mono s (1 / (j : ℝ)) fun F : Motif L => Tm F.1.2 j H / N) =
        fun H => ((1 / (j : ℝ)) * N⁻¹) * Tm F0.1.2 j H := by
      funext H
      rw [hN, hmono, h0, hm, hF0 fun F => Tm F.1.2 j H, pow_one, pow_one, ← hN]
      ring
    rw [e0, emu_mul]
    have h2 := h1 j hj hjd
    simp only [univ_unique, prod_singleton] at h2
    have e1 : N * a n s * (1 / (j : ℝ) * N⁻¹ * Emu (2 * n) j (fun H => Tm F0.1.2 j H)) -
          (0 + a n s * tval n F0.1.2 / (dg n : ℝ) * ((dg n : ℝ) / j) + 0 * ((dg n : ℝ) / j) ^ 2) =
        a n s * (Emu (2 * n) j (fun H => Tm F0.1.2 j H) - tval n F0.1.2) * (1 / j) := by
      field_simp
      ring
    simp only [Pi.zero_apply]
    rw [e1, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / j)]
    have h3 : 1 / (j : ℝ) ≤ 1 / (c1 * N) := one_div_le_one_div_of_le (mul_pos hc1 N0) hj
    refine (mul_le_mul (mul_le_mul (ha n s) h2 (abs_nonneg _) hCa0) h3 (by positivity)
      (mul_nonneg hCa0 hη1.le)).trans ?_
    have e2 : Ca * η1 * (1 / (c1 * N)) = (Ca / (Ca + 1) * η) / N := by
      rw [hη1def]; field_simp
    rw [e2]
    refine div_le_div_of_nonneg_right ?_ N0.le
    exact mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).2 (by linarith))
  · have hc : Fintype.card (Σ F : Motif L, Fin (s (some F))) = 2 := by rw [← card_univ, card_sig, hm]
    refine ⟨fun n => a n s * (∏ p : Σ F : Motif L, Fin (s (some F)), tval n p.1.1.2) / ((2 * n : ℕ) : ℝ), 0, 0,
      fun η hη => ?_⟩
    obtain ⟨η1, hη1def⟩ : ∃ x : ℝ, x = η / (Ca + 1) := ⟨_, rfl⟩
    have hη1 : 0 < η1 := by rw [hη1def]; positivity
    filter_upwards [basic, mean_prod hc1 hc11 (fun p : Σ F : Motif L, Fin (s (some F)) => p.1.1.1.val)
      (fun p => p.1.1.2) (fun p => (hF p.1).1) (fun p => (hF p.1).2) hη1] with n hn h1 j hj hjd
    obtain ⟨N0, j0, j1, d0, hn0⟩ := hn j hj hjd
    set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
    have e0 : (fun H : SimpleGraph (Fin (2 * n)) => mono s (1 / (j : ℝ)) fun F : Motif L => Tm F.1.2 j H / N) =
        fun H => (N ^ 2)⁻¹ * ∏ p : Σ F : Motif L, Fin (s (some F)), Tm p.1.1.2 j H := by
      funext H
      have h4 := mono_eq s 1 fun F : Motif L => Tm F.1.2 j H
      unfold mono at h4
      rw [one_pow, one_mul, one_mul] at h4
      rw [hN, hmono, h0, hm, pow_zero, one_mul, h4, ← hN, div_eq_inv_mul]
    rw [e0, emu_mul]
    have h2 := h1 j hj hjd
    set t := ∏ p : Σ F : Motif L, Fin (s (some F)), tval n p.1.1.2 with ht
    set E := Emu (2 * n) j (fun H => ∏ p : Σ F : Motif L, Fin (s (some F)), Tm p.1.1.2 j H) with hE
    have e1 : N * a n s * ((N ^ 2)⁻¹ * E) - (a n s * t / N + 0 * ((dg n : ℝ) / j) + 0 * ((dg n : ℝ) / j) ^ 2) =
        a n s * (E - t) / N := by
      field_simp
      ring
    simp only [Pi.zero_apply]
    rw [e1, abs_div, abs_mul, abs_of_pos N0]
    refine div_le_div_of_nonneg_right ?_ N0.le
    refine (mul_le_mul (ha n s) h2 (abs_nonneg _) hCa0).trans ?_
    rw [hη1def, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

set_option maxHeartbeats 2000000 in
/-- **Lemma 13.2**: the expansion of `log z_j` at every degree of order `N`. -/
theorem section13 : DenseHost.Section13 := by
  intro c₀ hc₀ ε hε
  obtain ⟨c1, hc1def⟩ : ∃ c1 : ℝ, c1 = min c₀ (1 / 2) := ⟨_, rfl⟩
  have hc1 : 0 < c1 := by rw [hc1def]; exact lt_min hc₀ (by norm_num)
  have hc11 : c1 ≤ 1 := by rw [hc1def]; exact (min_le_right _ _).trans (by norm_num)
  have hc1c : c1 ≤ c₀ := hc1def ▸ min_le_left _ _
  obtain ⟨Lm, hmean⟩ := MeanExpansion.taylorMean
  obtain ⟨Lc, hLc⟩ := prop93 section4b DenseHost.Blocks.section5 (1 / 3) (by norm_num) le_rfl
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = max Lm Lc := ⟨_, rfl⟩
  obtain ⟨ω, hω, C9, hC9⟩ := hLc L (by omega)
  obtain ⟨S, Ca, a, ha, h4b⟩ := section4b L
  choose q0 q1 q2 hq using term_quad hc1 hc11 L a Ca ha
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = c1⁻¹ + 2 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 3 * (Y ^ 2 / (1 / 10) ^ 2) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ε / (4 * (K + 2)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  obtain ⟨η1, hη1def⟩ : ∃ x : ℝ, x = η / (S.card + 1) := ⟨_, rfl⟩
  have hη1 : 0 < η1 := by rw [hη1def]; positivity
  have hsum : ∀ᶠ n : ℕ in atTop, ∀ s ∈ S, ∀ j : ℕ, c1 * ((2 * n : ℕ) : ℝ) ≤ j → j ≤ dg n →
      |((2 * n : ℕ) : ℝ) * a n s * Emu (2 * n) j (fun H => mono s (1 / (j : ℝ))
          fun F : Motif L => Tm F.1.2 j H / ((2 * n : ℕ) : ℝ)) -
        (q0 s n + q1 s n * ((dg n : ℝ) / j) + q2 s n * ((dg n : ℝ) / j) ^ 2)| ≤ η1 / ((2 * n : ℕ) : ℝ) :=
    (eventually_all_finset S).2 fun s _ => hq s η1 hη1
  have herr : ∀ᶠ n : ℕ in atTop, |C9| * c1⁻¹ ^ (1 + ω) * ((2 * n : ℕ) : ℝ) ^ (-ω) ≤ η / 2 :=
    ev_rpow_le hω _ (half_pos hη)
  have hpw : ∀ᶠ n : ℕ in atTop, c1⁻¹ ≤ ((2 * n : ℕ) : ℝ) ^ (1 - 1 / 3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 1 / 3)).comp tN).eventually_ge_atTop _
  filter_upwards [hpw, h4b, hsum, hC9, herr, ev_div_le |C9| (half_pos hη), hmean L (by omega) η hη,
    ev_le_N (max (20 : ℝ) c1⁻¹), eventually_ge_atTop 2] with n hpow h4n hsn h9n herrn hdivn hmn hlarge hn
  intro j hj hjd
  have N20 : (20 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := (le_max_left _ _).trans hlarge
  have N0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by linarith
  have hdg : (dg n : ℝ) = ((2 * n : ℕ) : ℝ) - 1 := by
    unfold dg; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have d0 : (0 : ℝ) < (dg n : ℝ) := by rw [hdg]; linarith
  set Q0 := ∑ s ∈ S, q0 s n with hQ0
  set Q1 := ∑ s ∈ S, q1 s n with hQ1
  set Q2 := ∑ s ∈ S, q2 s n with hQ2
  -- the mean of the Taylor polynomial is close to a quadratic
  have hquad : ∀ j : ℕ, c1 * ((2 * n : ℕ) : ℝ) ≤ j → j ≤ dg n →
      |Emu (2 * n) j (Ptaylor L n j) - (Q0 + Q1 * ((dg n : ℝ) / j) + Q2 * ((dg n : ℝ) / j) ^ 2)| ≤
        η / ((2 * n : ℕ) : ℝ) := by
    intro j hj hjd
    have j0 : (0 : ℝ) < j := lt_of_lt_of_le (mul_pos hc1 N0) hj
    have j1 : 1 ≤ j := by exact_mod_cast j0
    have e1 : Emu (2 * n) j (Ptaylor L n j) = ∑ s ∈ S, ((2 * n : ℕ) : ℝ) * a n s *
        Emu (2 * n) j (fun H => mono s (1 / (j : ℝ)) fun F : Motif L => Tm F.1.2 j H / ((2 * n : ℕ) : ℝ)) := by
      have e2 : Emu (2 * n) j (Ptaylor L n j) = Emu (2 * n) j (fun H => ∑ s ∈ S, (((2 * n : ℕ) : ℝ) * a n s) *
          mono s (1 / (j : ℝ)) fun F : Motif L => Tm F.1.2 j H / ((2 * n : ℕ) : ℝ)) := by
        refine emu_congr fun H hH => ?_
        rw [h4n j j1 hjd H hH, mul_sum]
        exact sum_congr rfl fun s _ => by unfold mono; ring
      rw [e2, emu_sum]
      exact sum_congr rfl fun s _ => emu_mul _ _ _ _
    have e3 : Q0 + Q1 * ((dg n : ℝ) / j) + Q2 * ((dg n : ℝ) / j) ^ 2 =
        ∑ s ∈ S, (q0 s n + q1 s n * ((dg n : ℝ) / j) + q2 s n * ((dg n : ℝ) / j) ^ 2) := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
    rw [e1, e3, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s hs => hsn s hs j hj hjd).trans ?_)
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ N0.le
    rw [hη1def, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  -- the target is a quadratic too
  set M : ℝ := ((2 * n : ℕ) : ℝ) with hM
  set b0 := Q0 - (-1 / 4 - 4 / (12 * M)) with hb0
  set b1 := Q1 - (1 / 4 + 3 / (12 * M)) with hb1
  set b2 := Q2 - 1 / (12 * M) with hb2
  have htarget : ∀ j : ℕ, (0 : ℝ) < j →
      Q0 + Q1 * ((dg n : ℝ) / j) + Q2 * ((dg n : ℝ) / j) ^ 2 -
          ((1 - pdens n j) / pdens n j / 4 +
            (5 * ((1 - pdens n j) / pdens n j) + ((1 - pdens n j) / pdens n j) ^ 2) / (12 * M)) =
        b0 + b1 * ((dg n : ℝ) / j) + b2 * ((dg n : ℝ) / j) ^ 2 := by
    intro j j0
    have e : (1 - pdens n j) / pdens n j = (dg n : ℝ) / j - 1 := by
      rw [pdens]; field_simp
    rw [e, hb0, hb1, hb2]
    ring
  have hnode : ∀ j : ℕ, n ≤ j → j ≤ dg n →
      |b0 + b1 * ((dg n : ℝ) / j) + b2 * ((dg n : ℝ) / j) ^ 2| ≤ 2 * η / M := by
    intro j hj hjd
    have j0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hjc : c1 * M ≤ j := by
      have h1 : c1 ≤ 1 / 2 := hc1def ▸ min_le_right _ _
      have h2 : M = 2 * (n : ℝ) := by rw [hM]; push_cast; ring
      have h3 : (n : ℝ) ≤ j := by exact_mod_cast hj
      have := mul_le_mul_of_nonneg_right h1 N0.le
      linarith
    have h1 := hquad j hjc hjd
    have h2 := hmn j hj hjd
    simp only at h2
    rw [← htarget j j0]
    rw [abs_le] at h1 h2 ⊢
    have e4 : 2 * η / M = η / M + η / M := by ring
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- three nodes
  have hdn : 2 ≤ dg n := by unfold dg; omega
  have hn3 : 3 ≤ dg n := by
    have : (20 : ℝ) ≤ 2 * (n : ℝ) := by rw [hM] at N20; exact_mod_cast N20
    have : 10 ≤ n := by exact_mod_cast (show (10 : ℝ) ≤ n by linarith)
    unfold dg; omega
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (4 * dg n + 4) / 5 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = (2 * dg n + 2) / 3 := ⟨_, rfl⟩
  have hd19 : 19 ≤ dg n := by
    have : (20 : ℝ) ≤ 2 * (n : ℝ) := by rw [hM] at N20; exact_mod_cast N20
    have : 10 ≤ n := by exact_mod_cast (show (10 : ℝ) ≤ n by linarith)
    unfold dg; omega
  have hdn2 : dg n = 2 * n - 1 := rfl
  have hu1 : n ≤ u ∧ u ≤ dg n ∧ 4 * dg n ≤ 5 * u ∧ 5 * u ≤ 4 * dg n + 4 := by omega
  have hw1 : n ≤ w ∧ w ≤ dg n ∧ 2 * dg n ≤ 3 * w ∧ 3 * w ≤ 2 * dg n + 2 := by omega
  have u0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have w0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have d19 : (19 : ℝ) ≤ dg n := by exact_mod_cast hd19
  have yd : (dg n : ℝ) / (dg n : ℝ) = 1 := div_self d0.ne'
  have yu : 6 / 5 - 1 / 50 ≤ (dg n : ℝ) / u ∧ (dg n : ℝ) / u ≤ 5 / 4 := by
    have h1 : 4 * (dg n : ℝ) ≤ 5 * u := by exact_mod_cast hu1.2.2.1
    have h2 : 5 * (u : ℝ) ≤ 4 * dg n + 4 := by exact_mod_cast hu1.2.2.2
    constructor
    · rw [le_div_iff₀ u0]; linarith
    · rw [div_le_iff₀ u0]; linarith
  have yw : 7 / 5 ≤ (dg n : ℝ) / w ∧ (dg n : ℝ) / w ≤ 3 / 2 := by
    have h1 : 2 * (dg n : ℝ) ≤ 3 * w := by exact_mod_cast hw1.2.2.1
    have h2 : 3 * (w : ℝ) ≤ 2 * dg n + 2 := by exact_mod_cast hw1.2.2.2
    constructor
    · rw [le_div_iff₀ w0]; linarith
    · rw [div_le_iff₀ w0]; linarith
  have j0 : (0 : ℝ) < j := lt_of_lt_of_le (mul_pos hc₀ N0) hj
  have hjc : c1 * M ≤ j := (mul_le_mul_of_nonneg_right hc1c N0.le).trans hj
  have y1 : 1 ≤ (dg n : ℝ) / j := by
    rw [one_le_div j0]; exact_mod_cast hjd
  have y2 : (dg n : ℝ) / j ≤ c1⁻¹ := by
    rw [div_le_iff₀ j0]
    have h1 := mul_le_mul_of_nonneg_left hjc (inv_nonneg.2 hc1.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc1.ne', one_mul] at h1
    exact le_trans (by rw [hdg]; linarith) h1
  have hys : ∀ z : ℝ, 1 ≤ z → z ≤ 3 / 2 → |(dg n : ℝ) / j - z| ≤ Y := by
    intro z hz1 hz2
    have : 0 ≤ c1⁻¹ := inv_nonneg.2 hc1.le
    rw [abs_le, hYdef]
    constructor <;> linarith
  have hq3 := quad_le (b0 := b0) (b1 := b1) (b2 := b2) (y := (dg n : ℝ) / j)
    (y1 := (dg n : ℝ) / (dg n : ℝ)) (y2 := (dg n : ℝ) / u) (y3 := (dg n : ℝ) / w) (Y := Y) (η := 2 * η / M)
    (s := 1 / 10) (by norm_num)
    (by rw [yd, abs_sub_comm, abs_of_nonneg] <;> linarith [yu.1])
    (by rw [yd, abs_sub_comm, abs_of_nonneg] <;> linarith [yw.1])
    (by rw [abs_sub_comm, abs_of_nonneg] <;> linarith [yu.1, yu.2, yw.1])
    ⟨hys _ yd.ge (by rw [yd]; norm_num), hys _ (by linarith [yu.1]) (by linarith [yu.2]),
      hys _ (by linarith [yw.1]) yw.2⟩
    (hnode (dg n) (by omega) le_rfl) (hnode u hu1.1 hu1.2.1) (hnode w hw1.1 hw1.2.1)
  rw [← hKdef, ← htarget j j0] at hq3
  -- conclusion
  have hA := hquad j hjc hjd
  have hj13 : M ^ (1 / 3 : ℝ) ≤ j := by
    have h1 : c1⁻¹ ≤ M ^ (1 - 1 / 3 : ℝ) := hpow
    have h7 : M ^ (1 - 1 / 3 : ℝ) * M ^ (1 / 3 : ℝ) = M := by
      rw [← Real.rpow_add N0]; norm_num
    have h8 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg N0.le (1 / 3))
    rw [h7] at h8
    have h9 := mul_le_mul_of_nonneg_left h8 hc1.le
    rw [← mul_assoc, mul_inv_cancel₀ hc1.ne', one_mul] at h9
    exact h9.trans hjc
  have hB := h9n j hj13 hjd
  have hC : C9 * ((j : ℝ) ^ (-(1 + ω)) + (M ^ 2)⁻¹) ≤ η / M := by
    have h1 : (j : ℝ) ^ (-(1 + ω)) ≤ c1⁻¹ ^ (1 + ω) * M ^ (-ω) / M := by
      have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos hc1 N0) hjc (show -(1 + ω) ≤ 0 by linarith)
      refine h2.trans_eq ?_
      rw [Real.mul_rpow hc1.le N0.le, Real.inv_rpow hc1.le, ← Real.rpow_neg hc1.le,
        show -(1 + ω) = -ω + -1 by ring, Real.rpow_add N0, Real.rpow_neg_one, div_eq_mul_inv]
      ring
    refine (mul_le_mul_of_nonneg_right (le_abs_self C9) (add_nonneg (Real.rpow_nonneg j0.le _)
      (by positivity))).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add_left h1 _) (abs_nonneg _)).trans ?_
    have e : |C9| * (c1⁻¹ ^ (1 + ω) * M ^ (-ω) / M + (M ^ 2)⁻¹) =
        (|C9| * c1⁻¹ ^ (1 + ω) * M ^ (-ω) + |C9| / M) / M := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) N0.le
  have hfin : η / M + η / M + K * (2 * η / M) ≤ ε / M := by
    have h1 : η / M + η / M + K * (2 * η / M) = (2 * (K + 1) * η) / M := by ring
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ N0.le
    rw [hηdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hB' := hB.trans hC
  simp only
  rw [abs_le] at hA hB' hq3 ⊢
  constructor <;> linarith [hA.1, hA.2, hB'.1, hB'.2, hq3.1, hq3.2]

end

end DenseHost.Templates
