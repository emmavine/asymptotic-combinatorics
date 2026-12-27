module

public import HamRows.Pois.Gen

/-! # Theorem B (b) -/

@[expose] public section

namespace HamRows.Pois

open Finset Equiv Intercalates HamRows.Squares HamRows.First Filter
open Intercalates.Assembly (EU rounds norm_EU_sub_le)
open Schedules (Kern)
open scoped Topology

noncomputable section

theorem stepRowsPoisson : StepRowsPoisson := by
  intro PN DS TT m hm lam hl hμ k
  obtain ⟨K, K1, n₁, HY⟩ := hyps (δ := 1 / 100) (κ := 1 / 5000) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) PN TT
  obtain ⟨c, hc, C, C0, n₂, TV⟩ := dist_small
  have e0 := Real.exp_pos 1
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- `m² ≤ Y n`
  set Y := lam + 1 with hY
  have Y0 : 0 < Y := by linarith
  have mY : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ^ 2 ≤ Y * n := by
    filter_upwards [(tendsto_order.1 hμ).2 Y (by linarith), eventually_ge_atTop 1] with n h1 h2
    have n0 : (0 : ℝ) < n := by exact_mod_cast h2
    unfold muRows at h1
    rw [div_lt_iff₀ (by positivity)] at h1
    have e2 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have := mul_le_mul_of_nonneg_right e2 (sq_nonneg (m n : ℝ))
    linarith
  have mpos : ∀ᶠ n : ℕ in atTop, 0 < m n := by
    filter_upwards [(tendsto_order.1 hμ).1 0 hl] with n h1
    refine Nat.pos_of_ne_zero fun z => ?_
    unfold muRows at h1
    rw [z] at h1; simp at h1
  have mκ : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ 1 / 5000 * n := by
    filter_upwards [mY, cast.eventually_ge_atTop (Y * 5000 ^ 2)] with n h1 h2
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
    linarith
  have msq : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ (Y + 1) * √(n : ℝ) := by
    filter_upwards [mY] with n h1
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))
    nlinarith
  -- the generating functions
  have gen : ∀ x : ℝ, 0 < x → x < 1 → Tendsto (fun n => EU n fun F => x ^ numHamFirst (m n) F) atTop (𝓝 (Real.exp (-((1 - x) * lam)))) := by
    intro x x0 x1
    have main : Tendsto (fun n => Real.exp (-((1 - x) * (Real.exp 1 / n * (m n * (m n - 1) / 2))))) atTop (𝓝 (Real.exp (-((1 - x) * lam)))) := by
      have z : Tendsto (fun n : ℕ => Real.exp 1 * m n / (2 * n)) atTop (𝓝 0) := by
        have t : Tendsto (fun n : ℕ => Real.exp 1 * (Y + 1) / 2 / √(n : ℝ)) atTop (𝓝 0) :=
          (Real.tendsto_sqrt_atTop.comp cast).const_div_atTop _
        refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ t
        filter_upwards [msq, eventually_ge_atTop 1] with n h1 h2
        have n0 : (0 : ℝ) < n := by exact_mod_cast h2
        have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
        have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
        rw [div_le_div_iff₀ (by positivity) s0]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp 1 * √(n : ℝ))
        have e : Real.exp 1 * √(n : ℝ) * ((Y + 1) * √n) = Real.exp 1 * (Y + 1) * n := by linear_combination Real.exp 1 * (Y + 1) * s2
        linarith
      have t := ((hμ.sub z).const_mul (1 - x)).neg
      rw [sub_zero] at t
      refine ((Real.continuous_exp.tendsto _).comp t).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n h2
      have n0 : (0 : ℝ) < n := by exact_mod_cast h2
      simp only [Function.comp]
      congr 3
      unfold muRows
      field_simp
    suffices diff : Tendsto (fun n => (EU n fun F => x ^ numHamFirst (m n) F) - Real.exp (-((1 - x) * (Real.exp 1 / n * (m n * (m n - 1) / 2)))))
        atTop (𝓝 0) by simpa using diff.add main
    -- the errors
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₃, D⟩ := DS (ε / (8 * Y)) (by positivity)
    have r1 : Tendsto (fun n : ℕ => 2 * (C * (n : ℝ) ^ (-c))) atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_atTop hc).comp cast).const_mul C).const_mul 2
    have r2 : Tendsto (fun n : ℕ => (Y * (Y + 1)) * (n : ℝ) ^ (-(44 / 100) : ℝ) + 9 * (Y * (Y + 1)) / √(n : ℝ)) atTop (𝓝 0) := by
      have a := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 44 / 100 by norm_num)).comp cast).const_mul (Y * (Y + 1))
      have b := (Real.tendsto_sqrt_atTop.comp cast).const_div_atTop (9 * (Y * (Y + 1)))
      simpa using a.add b
    obtain ⟨n₄, EV⟩ := eventually_atTop.1 (((tendsto_order.1 r1).2 (ε / 4) (by positivity)).and (((tendsto_order.1 r2).2 (ε / 4) (by positivity)).and
      (mY.and (mκ.and (msq.and mpos)))))
    refine ⟨max (max n₁ n₂) (max n₃ (max n₄ 1)), fun n hn => ?_⟩
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := EV n (by omega)
    have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
    have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0.le
    have m1000 : 1000 * m n ≤ n := by
      have : (1000 * m n : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have H := (HY n (by omega) (m n) q4).1
    have g := NX_gen H x0.le x1.le m1000 q6
    have d := (D n (by omega) (m n) m1000).2.2
    have t := norm_EU_sub_le (hm n) (fun h : List (Perm (Fin n)) => x ^ NX h) fun h => by
      rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ x0.le x1.le
    rw [Real.norm_eq_abs] at t
    have t' : |EU n (fun F => x ^ NX (rounds (m n) F)) - (qKern n).E (m n) (fun h => x ^ NX h) []| < ε / 4 :=
      lt_of_le_of_lt (t.trans (mul_le_mul_of_nonneg_left (TV n (by omega) (m n) m1000) two_pos.le)) q1
    have d' : (qKern n).E (m n) DeltaL [] ≤ ε / 8 := by
      refine d.trans ?_
      have : (m n : ℝ) ^ 2 / n ≤ Y := by rw [div_le_iff₀ n0]; exact q3
      calc ε / (8 * Y) * ((m n : ℝ) ^ 2 / n) ≤ ε / (8 * Y) * Y := by gcongr
        _ = ε / 8 := by field_simp
    have r : (m n : ℝ) * ((m n : ℝ) ^ 2 * (n : ℝ) ^ (-2 + 6 * (1 / 100 : ℝ)) + (3 * m n / n) ^ 2) ≤
        (Y * (Y + 1)) * (n : ℝ) ^ (-(44 / 100) : ℝ) + 9 * (Y * (Y + 1)) / √(n : ℝ) := by
      have cub : (m n : ℝ) * (m n : ℝ) ^ 2 ≤ (Y + 1) * √(n : ℝ) * (Y * n) := mul_le_mul q5 q3 (sq_nonneg _) (by positivity)
      have a1 : (m n : ℝ) * ((m n : ℝ) ^ 2 * (n : ℝ) ^ (-2 + 6 * (1 / 100 : ℝ))) ≤ (Y * (Y + 1)) * (n : ℝ) ^ (-(44 / 100) : ℝ) := by
        have p : √(n : ℝ) * n * (n : ℝ) ^ (-2 + 6 * (1 / 100 : ℝ)) = (n : ℝ) ^ (-(44 / 100) : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add n0, ← Real.rpow_add n0]; norm_num
        have := mul_le_mul_of_nonneg_right cub (Real.rpow_nonneg n0.le (-2 + 6 * (1 / 100 : ℝ)))
        have e : (Y + 1) * √(n : ℝ) * (Y * n) * (n : ℝ) ^ (-2 + 6 * (1 / 100 : ℝ)) =
            Y * (Y + 1) * (√(n : ℝ) * n * (n : ℝ) ^ (-2 + 6 * (1 / 100 : ℝ))) := by ring
        rw [e, p] at this
        linarith
      have a2 : (m n : ℝ) * (3 * m n / n) ^ 2 ≤ 9 * (Y * (Y + 1)) / √(n : ℝ) := by
        have e : (m n : ℝ) * (3 * m n / n) ^ 2 = 9 / (n : ℝ) ^ 2 * ((m n : ℝ) * (m n : ℝ) ^ 2) := by field_simp; ring
        rw [e]
        refine (mul_le_mul_of_nonneg_left cub (by positivity)).trans (le_of_eq ?_)
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) s0.ne']
        linear_combination 9 * (Y + 1) * Y * n * s2
      rw [mul_add]; linarith
    rw [dist_zero_right, Real.norm_eq_abs]
    have e : EU n (fun F => x ^ numHamFirst (m n) F) = EU n fun F => x ^ NX (rounds (m n) F) := by simp only [numHamFirst_eq (hm n)]
    rw [e]
    have tri := abs_sub_le (EU n fun F => x ^ NX (rounds (m n) F)) ((qKern n).E (m n) (fun h => x ^ NX h) [])
      (Real.exp (-((1 - x) * (Real.exp 1 / n * (m n * (m n - 1) / 2)))))
    linarith
  -- the probabilities
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, H⟩ := pmf_of_gen (I := fun _ => Unit) (fun n _ F => numHamFirst (m n) F) hl.le (fun x x0 x1 ε hε => by
    obtain ⟨N, HN⟩ := (Metric.tendsto_atTop.1 (gen x x0 x1)) ε hε
    exact ⟨N, fun n hn _ => by have := HN n hn; rw [Real.dist_eq] at this; exact this.le⟩) k (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (H n hn ()) (by linarith)

end

end HamRows.Pois
