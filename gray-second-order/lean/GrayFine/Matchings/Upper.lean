module

public import GrayFine.Matchings.Tree
public import GrayFine.Matchings.Pressure

/-!
# Proposition 3.1: `F_d ≤ β_d + O(log d / d^2)`
-/

@[expose] public section

open Finset Filter Real
open RuskeySavage (V)

noncomputable section

namespace GrayFine

/-- The weight of the lags: it is one for the vertices older than `h₀`. -/
def lagW (h₀ h : ℕ) : ℝ := (1 / 2) ^ (h₀ - h)

lemma lagW_step (h₀ h : ℕ) : lagW h₀ (h + 1) ≤ 4 * (1 / 2) * lagW h₀ h := by
  unfold lagW
  rcases lt_or_ge h h₀ with hh | hh
  · rw [show h₀ - h = h₀ - (h + 1) + 1 by omega, pow_succ]
    linarith
  · rw [show h₀ - h = 0 by omega, show h₀ - (h + 1) = 0 by omega]
    norm_num

/-- The numerical conditions, for large `d`. -/
lemma numeric : ∀ᶠ d : ℕ in atTop, 10 ^ 13 ≤ d ∧ 2 * (d : ℝ) ^ 9 * lagW ((d - 1) / 200) 2 ≤ 1 ∧
    2 * (d : ℝ) ^ 6 * exp (-d) ≤ 1 := by
  refine (eventually_ge_atTop _).and (Eventually.and ?_ ?_)
  · have h1 : Tendsto (fun k : ℕ => 8 * 400 ^ 9 * ((k : ℝ) ^ 9 * (1 / 2) ^ k)) atTop (nhds 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one 9
        (by rw [abs_of_pos] <;> norm_num : |(1 / 2 : ℝ)| < 1)).const_mul (8 * 400 ^ 9)
    have h2 : Tendsto (fun d : ℕ => (d - 1) / 200) atTop atTop :=
      (Nat.tendsto_div_const_atTop (by norm_num)).comp (tendsto_sub_atTop_nat 1)
    filter_upwards [h2.eventually (h1.eventually (ge_mem_nhds one_pos)), eventually_ge_atTop 1000] with d hd hd'
    refine le_trans ?_ hd
    set k := (d - 1) / 200 with hk
    have hk2 : 2 ≤ k := by omega
    have hdk : (d : ℝ) ≤ 400 * k := by exact_mod_cast (by omega : d ≤ 400 * k)
    have e : lagW k 2 = 4 * (1 / 2) ^ k := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk2
      rw [lagW, hj, Nat.add_sub_cancel_left, pow_add]
      ring
    rw [e]
    calc 2 * (d : ℝ) ^ 9 * (4 * (1 / 2) ^ k) ≤ 2 * (400 * k : ℝ) ^ 9 * (4 * (1 / 2) ^ k) := by gcongr
      _ = _ := by ring
  · have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h' := h.const_mul 2
    rw [mul_zero] at h'
    filter_upwards [h'.eventually (ge_mem_nhds one_pos)] with d hd
    simpa [mul_assoc] using hd

lemma params {d : ℕ} (hd : 10 ^ 13 ≤ d) (hlag : 2 * (d : ℝ) ^ 9 * lagW ((d - 1) / 200) 2 ≤ 1) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ (d : ℝ) ^ 4) (hφ : 24000 / ((d : ℝ) - 1) ^ 2 ≤ phi d s) :
    Params d s (phi d s) (100 / ((d : ℝ) - 1)) (3000 / ((d : ℝ) - 1) ^ 2) 5 20 ((d - 1) / 200) (d ^ 3)
      (lagW ((d - 1) / 200)) := by
  have hD : (10 : ℝ) ^ 13 ≤ d := by exact_mod_cast hd
  have hd2 : 2 ≤ d := le_trans (by norm_num) hd
  set N := (d : ℝ) - 1 with hN
  have hN1 : (10 : ℝ) ^ 12 ≤ N := by rw [hN]; linarith
  have hN0 : 0 < N := by linarith
  have hdN : (d : ℝ) ≤ 2 * N := by rw [hN]; linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have h0 : ∀ h, 0 ≤ lagW ((d - 1) / 200) h := fun h => by unfold lagW; positivity
  have key : (100 / N) ^ 6 * (d : ℝ) ^ 3 ≤ 8 / N ^ 2 := by
    calc (100 / N) ^ 6 * (d : ℝ) ^ 3 ≤ (100 / N) ^ 6 * (2 * N) ^ 3 := by gcongr
      _ = 8 / N ^ 2 * (10 ^ 12 / N) := by field_simp; norm_num
      _ ≤ 8 / N ^ 2 * 1 := by gcongr; exact (div_le_one hN0).mpr hN1
      _ = _ := mul_one _
  refine
    { three := le_trans (by norm_num) hd
      s_pos := hs
      φ_pos := phi_pos
      φ_lt := phi_lt_one hd2 hs
      fixed := phi_fixed hd2 hs.le
      low := phi_low hd2 hs.le
      x_pos := by positivity
      x_le := by rw [div_le_iff₀ hN0]; linarith
      Nx := by rw [← hN, mul_div_cancel₀ _ hN0.ne']
      K_one := by norm_num
      K_le := by norm_num
      KK := by norm_num
      K'_two := by norm_num
      K'_le := by norm_num
      ψ_nonneg := h0
      ψ_le := fun h => pow_le_one₀ (by norm_num) (by norm_num)
      ψ_step := lagW_step _
      ψ_one := fun h hh => by rw [lagW, Nat.sub_eq_zero_of_le hh, pow_zero]
      h₀_le := ?_
      L_le := ?_
      η_le := ?_
      η_ge := ?_ }
  · have h1 : (((d - 1) / 200 : ℕ) : ℝ) ≤ N / 200 := by
      refine Nat.cast_div_le.trans ?_
      rw [Nat.cast_sub (by omega : 1 ≤ d), hN]
      norm_num
    calc (((d - 1) / 200 : ℕ) : ℝ) * (100 / N) ≤ N / 200 * (100 / N) := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
  · push_cast
    rw [mul_comm]
    refine key.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 3000 / N ^ 2 = 24000 / N ^ 2 / 8 := by ring
      _ ≤ _ := by gcongr
  · push_cast
    have a1 : 24 / 100 * ((100 / N) ^ 2 + 3 * (100 / N) ^ (5 + 1) * (d : ℝ) ^ 3) ≤ 2406 / N ^ 2 := by
      have e : (100 / N) ^ 2 = 10000 / N ^ 2 := by rw [div_pow]; norm_num
      have k2 : 3 * (100 / N) ^ (5 + 1) * (d : ℝ) ^ 3 ≤ 3 * (8 / N ^ 2) := by
        rw [mul_assoc]; gcongr
      rw [e]
      calc 24 / 100 * (10000 / N ^ 2 + 3 * (100 / N) ^ (5 + 1) * (d : ℝ) ^ 3)
          ≤ 24 / 100 * (10000 / N ^ 2 + 3 * (8 / N ^ 2)) := by gcongr
        _ = 2405.76 / N ^ 2 := by ring
        _ ≤ _ := by gcongr; norm_num
    have a2 : 2 * s * (lagW ((d - 1) / 200) 2 * (100 / N) ^ 2 / (100 / N) ^ 5) ≤ 1 / N ^ 2 := by
      have e : lagW ((d - 1) / 200) 2 * (100 / N) ^ 2 / (100 / N) ^ 5 = lagW ((d - 1) / 200) 2 * N ^ 3 / 10 ^ 6 := by
        field_simp
        norm_num
      have hNd : N ≤ d := by rw [hN]; linarith
      have hl := h0 2
      rw [e, le_div_iff₀ (by positivity)]
      calc 2 * s * (lagW ((d - 1) / 200) 2 * N ^ 3 / 10 ^ 6) * N ^ 2
          ≤ 2 * (d : ℝ) ^ 4 * (lagW ((d - 1) / 200) 2 * (d : ℝ) ^ 3 / 1) * (d : ℝ) ^ 2 := by gcongr; norm_num
        _ = 2 * (d : ℝ) ^ 9 * lagW ((d - 1) / 200) 2 := by ring
        _ ≤ 1 := hlag
    have a3 : 2 * s * (3 * (100 / N) ^ 20 * (d : ℝ) ^ 3 / (100 / N) ^ 5) ≤ 1 / N ^ 2 := by
      have e : 3 * (100 / N) ^ 20 * (d : ℝ) ^ 3 / (100 / N) ^ 5 = 3 * 10 ^ 30 * (d : ℝ) ^ 3 / N ^ 15 := by
        field_simp
        norm_num
      rw [e]
      calc 2 * s * (3 * 10 ^ 30 * (d : ℝ) ^ 3 / N ^ 15)
          ≤ 2 * (2 * N) ^ 4 * (3 * 10 ^ 30 * (2 * N) ^ 3 / N ^ 15) := by
            gcongr
            exact hs1.trans (by gcongr)
        _ = 1 / N ^ 2 * (768 * 10 ^ 30 / N ^ 6) := by field_simp; norm_num
        _ ≤ 1 / N ^ 2 * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            calc (768 * 10 ^ 30 : ℝ) ≤ (10 ^ 12) ^ 6 := by norm_num
              _ ≤ N ^ 6 := by gcongr
        _ = _ := mul_one _
    have e4 : (lagW ((d - 1) / 200) 2 * (100 / N) ^ 2 + 3 * (100 / N) ^ 20 * (d : ℝ) ^ 3) / (100 / N) ^ 5 =
        lagW ((d - 1) / 200) 2 * (100 / N) ^ 2 / (100 / N) ^ 5 + 3 * (100 / N) ^ 20 * (d : ℝ) ^ 3 / (100 / N) ^ 5 := add_div _ _ _
    rw [e4, mul_add (2 * s)]
    refine (add_le_add a1 (add_le_add a2 a3)).trans ?_
    calc 2406 / N ^ 2 + (1 / N ^ 2 + 1 / N ^ 2) = 2408 / N ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num

/-- (3.6) with explicit constants. -/
lemma root_close {d : ℕ} (hd : 10 ^ 13 ≤ d) (hlag : 2 * (d : ℝ) ^ 9 * lagW ((d - 1) / 200) 2 ≤ 1)
    (hexp : 2 * (d : ℝ) ^ 6 * exp (-d) ≤ 1) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ (d : ℝ) ^ 4) (hφ : 24000 / ((d : ℝ) - 1) ^ 2 ≤ phi d s) (v : V d) :
    |msg s [] v - rootT d s| ≤ 100000 / (d : ℝ) ^ 2 := by
  have H := params hd hlag hs hs1 hφ
  have h := H.root_near v
  have hD : (10 : ℝ) ^ 13 ≤ d := by exact_mod_cast hd
  set N := (d : ℝ) - 1 with hN
  have hN1 : (10 : ℝ) ^ 12 ≤ N := by rw [hN]; linarith
  have hN0 : 0 < N := by linarith
  have hNd : N ≤ d := by rw [hN]; linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hφ1 := H.φ_lt
  have hφ0 := H.φ_pos
  have h1 : (1 - phi d s / 4) ^ (d ^ 3) * (2 * s) ≤ 1 / N ^ 2 := by
    have e1 : (1 - phi d s / 4) ^ (d ^ 3) ≤ exp (-d) := by
      have e2 : 1 - phi d s / 4 ≤ exp (-(phi d s / 4)) := by linarith [add_one_le_exp (-(phi d s / 4))]
      calc (1 - phi d s / 4) ^ (d ^ 3) ≤ exp (-(phi d s / 4)) ^ (d ^ 3) := by
            gcongr
            linarith
        _ = exp (-(phi d s / 4 * d ^ 3)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ exp (-d) := by
            apply exp_le_exp.mpr
            have : (d : ℝ) ≤ 24000 / N ^ 2 / 4 * d ^ 3 := by
              rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
              have : N ^ 2 ≤ (d : ℝ) ^ 2 := by gcongr
              nlinarith
            have : 24000 / N ^ 2 / 4 * (d : ℝ) ^ 3 ≤ phi d s / 4 * d ^ 3 := by gcongr
            linarith
    rw [le_div_iff₀ (by positivity)]
    calc (1 - phi d s / 4) ^ (d ^ 3) * (2 * s) * N ^ 2 ≤ exp (-d) * (2 * (d : ℝ) ^ 4) * (d : ℝ) ^ 2 := by gcongr
      _ = 2 * (d : ℝ) ^ 6 * exp (-d) := by ring
      _ ≤ 1 := hexp
  have h2 : 1 / N ^ 2 ≤ 4 / (d : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (d : ℝ) ≤ 2 * N := by rw [hN]; linarith
    nlinarith
  have h3 : Params.root s (phi d s) = rootT d s := rfl
  rw [h3] at h
  refine h.trans ?_
  calc 8 * (3000 / N ^ 2) + (1 - phi d s / 4) ^ (d ^ 3) * (2 * s) ≤ 8 * (3000 / N ^ 2) + 1 / N ^ 2 := by gcongr
    _ = 24001 * (1 / N ^ 2) := by ring
    _ ≤ 24001 * (4 / (d : ℝ) ^ 2) := by gcongr
    _ = 96004 / (d : ℝ) ^ 2 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- **Proposition 3.1.** -/
theorem perfectMatchingUpper : PerfectMatchingUpper := by
  obtain ⟨d₀, h₀⟩ := eventually_atTop.mp numeric
  refine ⟨1000000, d₀, fun d hd => ?_⟩
  obtain ⟨hD', hlag, hexp⟩ := h₀ d hd
  have hD : (10 : ℝ) ^ 13 ≤ d := by exact_mod_cast hD'
  have hd2 : 2 ≤ d := le_trans (by norm_num) hD'
  have hd1 : 0 < d := by omega
  have hd0 : (0 : ℝ) < d := by linarith
  let v : V d := fun _ => false
  set N := (d : ℝ) - 1 with hN
  have hN1 : (10 : ℝ) ^ 12 ≤ N := by rw [hN]; linarith
  have hN0 : 0 < N := by linarith
  have hdN : (d : ℝ) ≤ 2 * N := by rw [hN]; linarith
  have hNd : N ≤ d := by rw [hN]; linarith
  -- the end point
  set f := 24000 / N ^ 2 with hf
  have hf0 : 0 < f := by positivity
  have hf1 : f ≤ 1 / 2 := by
    rw [hf, div_le_iff₀ (by positivity)]
    nlinarith
  have ha := aa_pos hd2
  have ha2 : 1 / 2 ≤ aa d := by rw [aa, le_div_iff₀ hd0]; linarith
  set s₁ := (1 - f) / (aa d * f ^ 2) with hs₁
  have hs₁0 : 0 < s₁ := div_pos (by linarith) (by positivity)
  have hφ₁ : phi d s₁ = f := phi_eq hd2 hf0 (by linarith) (by rw [hs₁]; field_simp)
  have hs₁4 : s₁ ≤ (d : ℝ) ^ 4 := by
    rw [hs₁, div_le_iff₀ (by positivity)]
    have e : f ^ 2 = 24000 ^ 2 / N ^ 4 := by rw [hf, div_pow]; ring
    have e2 : 24000 ^ 2 ≤ (d : ℝ) ^ 4 * f ^ 2 := by
      rw [e, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have : N ^ 4 ≤ (d : ℝ) ^ 4 := by gcongr
      nlinarith
    nlinarith
  set δ := 1 / (d : ℝ) ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδs : δ ≤ s₁ := by
    have h1 : 1 ≤ s₁ := by
      rw [hs₁, le_div_iff₀ (by positivity)]
      have := aa_lt hd2
      nlinarith
    have h2 : δ ≤ 1 := by
      rw [hδ, div_le_one (by positivity)]
      nlinarith
    linarith
  set c := 100000 / (2 * (d : ℝ) ^ 2) with hc
  -- the derivative of the difference
  have hE : ∀ s, 0 < s → HasDerivAt (fun s => press d s - tree d s) ((rootT d s - msg s [] v) / (2 * s)) s := by
    intro s hs
    refine ((press_hasDeriv hd1 hs v).sub (tree_hasDeriv hd2 hs)).congr_deriv ?_
    ring
  have hcont : ∀ s, 0 ≤ s → ContinuousAt (fun s => press d s - tree d s) s := fun s hs =>
    (press_continuousAt hd1 hs).sub (tree_continuousAt hd2 hs)
  -- small `s`
  have hsmall : press d δ - tree d δ - δ / 2 ≤ 0 := by
    have hanti : AntitoneOn (fun s => press d s - tree d s - s / 2) (Set.Icc 0 δ) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 δ)
        (f' := fun s => (rootT d s - msg s [] v) / (2 * s) - 1 / 2) ?_ ?_ ?_
      · exact fun s hs => ((hcont s hs.1).sub (continuousAt_id.div_const 2)).continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact ((hE s hs.1).sub ((hasDerivAt_id s).div_const 2)).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs0 := hs.1
        have hp := phi_pos (d := d) (s := s)
        have h1 : rootT d s ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have h2 := msg_ge hs0.le (show v ∉ ([] : List (V d)) by simp)
        have h3 := msg_pos hs0.le [] v
        have h4 : 1 - s ≤ msg s [] v := by
          rw [inv_le_iff_one_le_mul₀ h3] at h2
          have := msg_le_one hs0.le [] v
          nlinarith
        have : (rootT d s - msg s [] v) / (2 * s) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        linarith
    have h := hanti (Set.left_mem_Icc.mpr hδ0.le) (Set.right_mem_Icc.mpr hδ0.le) hδ0.le
    simpa [press_zero hd1, tree_zero] using h
  -- larger `s`
  have hlarge : press d s₁ - tree d s₁ - c * log s₁ ≤ press d δ - tree d δ - c * log δ := by
    have hanti : AntitoneOn (fun s => press d s - tree d s - c * log s) (Set.Icc δ s₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc δ s₁)
        (f' := fun s => (rootT d s - msg s [] v) / (2 * s) - c * s⁻¹) ?_ ?_ ?_
      · intro s hs
        have hs0 : 0 < s := hδ0.trans_le hs.1
        exact ((hcont s hs0.le).sub (continuousAt_const.mul (continuousAt_log hs0.ne'))).continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs0 : 0 < s := hδ0.trans hs.1
        exact ((hE s hs0).sub ((hasDerivAt_log hs0.ne').const_mul c)).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs0 : 0 < s := hδ0.trans hs.1
        have hφs : f ≤ phi d s := hφ₁ ▸ phi_anti hd2 hs0.le hs.2.le
        have h1 := root_close hD' hlag hexp hs0 (hs.2.le.trans hs₁4) hφs v
        have h2 := (abs_le.mp h1).1
        have : (rootT d s - msg s [] v) / (2 * s) ≤ c * s⁻¹ := by
          rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 : (rootT d s - msg s [] v) * (d : ℝ) ^ 2 ≤ 100000 := by
            have : rootT d s - msg s [] v ≤ 100000 / (d : ℝ) ^ 2 := by linarith
            rwa [le_div_iff₀ (by positivity)] at this
          have h4 : 100000 * s⁻¹ * (2 * s) = 200000 := by field_simp; norm_num
          rw [h4]
          linarith
        linarith
    exact hanti (Set.left_mem_Icc.mpr hδs) (Set.right_mem_Icc.mpr hδs) hδs
  -- conclusion
  have hend := tree_end hd2 hs₁0 (hφ₁ ▸ hf1)
  rw [hφ₁] at hend
  have hfree := free_le_press hd1 hs₁0
  have hlogδ : log δ = -(2 * log d) := by rw [hδ, one_div, log_inv, log_pow]; norm_num
  have hlogs : log s₁ ≤ 4 * log d := by
    have := log_le_log hs₁0 hs₁4
    rwa [log_pow] at this
  have hlog1 : 1 ≤ log d := by
    rw [le_log_iff_exp_le hd0]
    linarith [exp_one_lt_d9]
  have hc0 : 0 < c := by positivity
  have h1 : c * log s₁ - c * log δ ≤ c * (6 * log d) := by
    rw [hlogδ, ← mul_sub]
    gcongr
    linarith
  have h2 : f ≤ 96000 / (d : ℝ) ^ 2 := by
    rw [hf, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : freeEnergy d ≤ beta d + (2 * (96000 / (d : ℝ) ^ 2) + δ / 2 + c * (6 * log d)) := by linarith
  refine h3.trans (add_le_add le_rfl ?_)
  have h4 : 2 * (96000 / (d : ℝ) ^ 2) + δ / 2 + c * (6 * log d) = (192000.5 + 300000 * log d) / (d : ℝ) ^ 2 := by
    rw [hδ, hc]; ring
  rw [h4]
  gcongr
  linarith

end GrayFine
