module

public import BoundedDegree.Local.Plan
public import BoundedDegree.Local.Crude

@[expose] public section

/-!
# The local estimate from its steps (§ 9.3 of the article)
-/

namespace BoundedDegree.Local

open Finset Filter BoundedDegree
open scoped Classical Topology

noncomputable section

lemma avg_le_avg {α : Type*} {s : Finset α} {f g : α → ℝ} (h : ∀ x ∈ s, f x ≤ g x) : avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

lemma avg_add {α : Type*} (s : Finset α) (f g : α → ℝ) : avg s (fun x => f x + g x) = avg s f + avg s g := by
  unfold avg; rw [sum_add_distrib, add_div]

lemma avg_mul {α : Type*} (s : Finset α) (c : ℝ) (f : α → ℝ) : avg s (fun x => c * f x) = c * avg s f := by
  unfold avg; rw [← mul_sum, mul_div_assoc]

lemma avg_const_le {α : Type*} (s : Finset α) {c : ℝ} (hc : 0 ≤ c) : avg s (fun _ => c) ≤ c := by
  unfold avg
  rw [sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simpa [h] using hc
  rw [mul_div_cancel_left₀]
  exact_mod_cast h.ne'

/-- `b = ⌊N^(1/200)⌋` tends to infinity. -/
lemma bN_large (B : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j : ℕ, bN N ≤ j → B ≤ j := by
  have h : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 200)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 (h.eventually_ge_atTop (B + 1))
  refine ⟨N₀, fun N hN' j hj => ?_⟩
  have h1 := hN N hN'
  have h2 : (N : ℝ) ^ ((1 : ℝ) / 200) < bN N + 1 := Nat.lt_floor_add_one _
  have h3 : ((bN N : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
  linarith

/-- The facts about large `j` used in the assembly. -/
lemma ev_j (Δ : ℕ) {ρ ω e : ℝ} (he : 0 < e) (heω : e < ω) (hρ : 7 * ρ < 1) (h70 : e + 70 * ρ < 1) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 2 * (Δ : ℝ) ≤ x ∧ 2 ≤ x ^ (ω - e) ∧ 2 * Real.log x ≤ x ^ (1 - 7 * ρ) / 2 ∧
      (4 * (Δ : ℝ) ^ 2 + 2 + Real.log Δ) + Real.log x ≤ x ^ (1 - 70 * ρ - e) := by
  have p7 : 0 < 1 - 7 * ρ := by linarith
  have p70 : 0 < 1 - 70 * ρ - e := by linarith
  have l1 := ((isLittleO_log_rpow_atTop p7).bound (show (0 : ℝ) < 1 / 4 by norm_num))
  have l2 := ((isLittleO_log_rpow_atTop p70).bound (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * (Δ : ℝ)),
    (tendsto_rpow_atTop (sub_pos.2 heω)).eventually_ge_atTop 2, l1, l2,
    (tendsto_rpow_atTop p70).eventually_ge_atTop (2 * (4 * (Δ : ℝ) ^ 2 + 2 + Real.log Δ))] with x h1 h2 h3 h4 h5 h6
  have lx : 0 ≤ Real.log x := Real.log_nonneg h1
  have x0 : 0 ≤ x := by linarith
  rw [Real.norm_of_nonneg lx, Real.norm_of_nonneg (Real.rpow_nonneg x0 _)] at h4 h5
  exact ⟨h1, h2, h3, by linarith, by linarith⟩

set_option maxHeartbeats 2000000 in
/-- **The local estimate follows from its steps.** -/
theorem localEstimate_of_steps (h : LocalSteps) : LocalEstimate := by
  intro Δ
  obtain ⟨D, ρ, ω, e, CY, hρ, he, heω, hω, h70, h7, hCY, hP, ⟨N1, hC⟩, ⟨N2, hZ⟩, ⟨N3, hB⟩⟩ := h Δ
  obtain ⟨C0, N4, hC0, hP'⟩ := hP (2 * CY) (by linarith)
  set CE := C0 * Real.exp (2 * CY) with hCE
  have CE0 : 0 < CE := mul_pos hC0 (Real.exp_pos _)
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 (ev_j Δ he heω h7 h70)
  obtain ⟨N5, hN5⟩ := bN_large x0
  set C := 4 * CE + 12 with hCdef
  refine ⟨C, ω, e, max (max (max N1 N2) (max N3 N4)) (max N5 1), by positivity, he, heω, fun N hN j a hbj hjN ha haΔ
    hNj hNa => ?_⟩
  have n1 : N1 ≤ N := by omega
  have n2 : N2 ≤ N := by omega
  have n3 : N3 ≤ N := by omega
  have n4 : N4 ≤ N := by omega
  have n5 : N5 ≤ N := by omega
  have N0 : 1 ≤ N := by omega
  have hr : Range Δ N j a := ⟨hbj, hjN, ha, haΔ, hNj, hNa⟩
  obtain ⟨j1, jΔ, jω, jlog, jlog'⟩ := hx0 _ (hN5 N n5 j hbj)
  have j0 : (0 : ℝ) < j := lt_of_lt_of_le one_pos j1
  have jN : (j : ℝ) ≤ N := by exact_mod_cast le_trans hjN (Nat.sub_le N 1)
  obtain ⟨Dev0, hpat⟩ := hP' N n4 j a hr
  obtain ⟨L0, -, hfail, hmid⟩ := hC N n1 j hbj hjN hNj
  set l := lam e j with hl
  have l1 : 1 ≤ l := Real.one_le_rpow j1 (by linarith)
  have l0 : 0 < l := lt_of_lt_of_le one_pos l1
  set J := (j : ℝ) ^ (1 + ω) with hJ
  have J1 : 1 ≤ J := Real.one_le_rpow j1 (by linarith)
  have J0 : 0 < J := lt_of_lt_of_le one_pos J1
  set w := (j : ℝ) ^ (-(1 + ω)) with hw
  have w0 : 0 < w := Real.rpow_pos_of_pos j0 _
  have wJ : J * w = 1 := by
    rw [hJ, hw, ← Real.rpow_add j0, add_neg_cancel, Real.rpow_zero]
  have two_l : 2 * l ≤ J := by
    have e1 : J = l * (j : ℝ) ^ (ω - e) := by
      rw [hJ, hl, lam, ← Real.rpow_add j0]; congr 1; ring
    rw [e1, mul_comm 2]
    exact mul_le_mul_of_nonneg_left jω l0.le
  set t := Real.exp (-((j : ℝ) ^ (1 - 7 * ρ) / 2)) with ht
  have t0 : 0 < t := Real.exp_pos _
  have tw : t ≤ w := by
    rw [ht, hw, Real.rpow_def_of_pos j0 (-(1 + ω))]
    refine Real.exp_le_exp.2 ?_
    have lj : 0 ≤ Real.log j := Real.log_nonneg j1
    have := mul_le_mul_of_nonneg_left (show 1 + ω ≤ 2 by linarith) lj
    linarith
  have t1 : t ≤ 1 := by
    rw [ht, Real.exp_le_one_iff, neg_nonpos]
    positivity
  set Y := fun G => Yv D CY N j a G with hY
  set E := fun G : SimpleGraph (Fin N) => Real.exp (2 * J * Y G) with hE
  set X := fun G : SimpleGraph (Fin N) => Xv j a G with hX
  set cr := Real.exp ((N : ℝ) * (j : ℝ) ^ (1 - 70 * ρ) / 2) with hcr
  have cr1 : 1 ≤ cr := Real.one_le_exp (by positivity)
  have Y0 : ∀ G ∈ regs N j, 0 ≤ Y G := fun G hG =>
    mul_nonneg hCY.le (add_nonneg (Dev0 G hG) (Real.rpow_nonneg j0.le _))
  have X0 : ∀ G : SimpleGraph (Fin N), 0 ≤ X G := fun G => Xv_nonneg j a G
  have avgE : avg (regs N j) E ≤ CE := by
    have pt : ∀ G ∈ regs N j, E G ≤ Real.exp (2 * CY) * Real.exp (2 * CY * J * D.Dev N j a G) := by
      intro G hG
      rw [hE, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have s1 : J * (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
        rw [hJ, ← Real.rpow_add j0]
        exact Real.rpow_le_one_of_one_le_of_nonpos j1 (by linarith)
      have := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 2 * CY by linarith)
      simp only [hY, Yv]
      nlinarith
    refine (avg_le_avg pt).trans ?_
    rw [avg_mul, hCE, mul_comm C0]
    exact mul_le_mul_of_nonneg_left hpat (Real.exp_pos _).le
  -- `exp(l' Y) ≤ 1 + l' w E`
  have expY : ∀ G ∈ regs N j, ∀ l' : ℝ, 0 ≤ l' → l' ≤ J → Real.exp (l' * Y G) ≤ 1 + l' * w * E G := by
    intro G hG l' h0 h1
    have y0 := Y0 G hG
    have a1 : Real.exp (l' * Y G) - 1 ≤ l' * Y G * Real.exp (l' * Y G) := by
      have := Real.add_one_le_exp (-(l' * Y G))
      have h2 := mul_le_mul_of_nonneg_right this (Real.exp_pos (l' * Y G)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      nlinarith
    have a2 : Y G ≤ w * Real.exp (J * Y G) := by
      have h2 : J * Y G ≤ Real.exp (J * Y G) := le_trans (by linarith) (Real.add_one_le_exp _)
      have h3 := mul_le_mul_of_nonneg_left h2 w0.le
      rwa [← mul_assoc, mul_comm w J, wJ, one_mul] at h3
    have a3 : Real.exp (l' * Y G) ≤ Real.exp (J * Y G) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 y0)
    have a4 : l' * Y G * Real.exp (l' * Y G) ≤ l' * (w * Real.exp (J * Y G)) * Real.exp (J * Y G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a2 h0) a3 (Real.exp_pos _).le
        (mul_nonneg h0 (mul_nonneg w0.le (Real.exp_pos _).le))
    have a5 : E G = Real.exp (J * Y G) * Real.exp (J * Y G) := by
      show Real.exp (2 * J * Y G) = _
      rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
    rw [a5]
    have e2 : l' * (w * Real.exp (J * Y G)) * Real.exp (J * Y G) =
        l' * w * (Real.exp (J * Y G) * Real.exp (J * Y G)) := by ring
    linarith
  -- the terms of the two bad events
  set M := fun G => if ¬D.fail N j G ∧ D.removed N j G then
    (t * Real.exp (2 * l * Y G) + Real.exp (D.L N j G) / t) / 2 else 0 with hM
  set Ex := fun G => if ¬D.fail N j G ∧ D.removed N j G then Real.exp (D.L N j G) else 0 with hEx
  set F := fun G : SimpleGraph (Fin N) => if D.fail N j G then (1 : ℝ) else 0 with hF
  have M0 : ∀ G, 0 ≤ M G := fun G => by
    simp only [hM]; split_ifs
    · positivity
    · exact le_rfl
  have F0 : ∀ G, 0 ≤ F G := fun G => by simp only [hF]; split_ifs <;> norm_num
  have Ex0 : ∀ G, 0 ≤ Ex G := fun G => by
    simp only [hEx]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  -- pointwise
  have pt : ∀ G ∈ regs N j, X G ^ l ≤ 1 + l * w * E G + M G + cr * F G ∧
      |X G - 1| ≤ w * E G + (2 * Ex G + M G) + (2 + cr) * F G := by
    intro G hG
    have y0 := Y0 G hG
    have x0' := X0 G
    have E0 : 0 ≤ E G := (Real.exp_pos _).le
    have low : X G ≤ 1 + X G ^ l := by
      rcases le_or_gt (X G) 1 with h1 | h1
      · exact h1.trans (le_add_of_nonneg_right (Real.rpow_nonneg x0' _))
      · have := Real.self_le_rpow_of_one_le h1.le l1
        linarith
    have abs1 : |X G - 1| ≤ 2 + X G ^ l := by
      have := Real.rpow_nonneg x0' l
      rw [abs_le]; constructor <;> linarith
    have pw : ∀ b : ℝ, 0 < X G → Real.log (X G) ≤ b → X G ^ l ≤ Real.exp (l * b) := by
      intro b h1 h2
      rw [Real.rpow_def_of_pos h1, mul_comm]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 l0.le)
    by_cases hf : D.fail N j G
    · have cb : X G ^ l ≤ cr := by
        rcases eq_or_lt_of_le x0' with h1 | h1
        · rw [← h1, Real.zero_rpow l0.ne']; exact le_trans zero_le_one cr1
        have h2 := log_Xv_le G (mem_regs.1 hG) ha (by
          have h3 : (2 : ℝ) * a ≤ j := le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast haΔ) zero_le_two) jΔ
          exact_mod_cast h3) hNa h1
        refine (pw _ h1 h2).trans (Real.exp_le_exp.2 ?_)
        have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
        have aΔ : (a : ℝ) ≤ Δ := by exact_mod_cast haΔ
        have Δ0 : (0 : ℝ) < Δ := by linarith
        have lg : Real.log (a * j) ≤ Real.log Δ + Real.log j := by
          rw [← Real.log_mul Δ0.ne' j0.ne']
          exact Real.log_le_log (mul_pos (by linarith) j0) (mul_le_mul_of_nonneg_right aΔ j0.le)
        have sq : (a : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) aΔ 2
        have le' : l = j * (j : ℝ) ^ e := by rw [hl, lam, Real.rpow_add j0, Real.rpow_one]
        have je : 0 ≤ (j : ℝ) ^ e := Real.rpow_nonneg j0.le _
        have step : l * ((N : ℝ) * (4 * (a : ℝ) ^ 2 + 1 + Real.log (a * j)) / (2 * j) + 1 / 4) ≤
            (N : ℝ) * (j : ℝ) ^ e * (4 * (Δ : ℝ) ^ 2 + 2 + Real.log Δ + Real.log j) / 2 := by
          have e1 : l * ((N : ℝ) * (4 * (a : ℝ) ^ 2 + 1 + Real.log (a * j)) / (2 * j) + 1 / 4) =
              (N : ℝ) * (j : ℝ) ^ e * (4 * (a : ℝ) ^ 2 + 1 + Real.log (a * j)) / 2 +
                (j : ℝ) * (j : ℝ) ^ e / 4 := by
            rw [le']; field_simp
          rw [e1]
          have b1 : (N : ℝ) * (j : ℝ) ^ e * (4 * (a : ℝ) ^ 2 + 1 + Real.log (a * j)) ≤
              (N : ℝ) * (j : ℝ) ^ e * (4 * (Δ : ℝ) ^ 2 + 1 + (Real.log Δ + Real.log j)) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg _) je)
          have b2 : (j : ℝ) * (j : ℝ) ^ e ≤ (N : ℝ) * (j : ℝ) ^ e := mul_le_mul_of_nonneg_right jN je
          have b3 : 0 ≤ (N : ℝ) * (j : ℝ) ^ e := mul_nonneg (Nat.cast_nonneg _) je
          nlinarith
        refine step.trans ?_
        refine div_le_div_of_nonneg_right ?_ zero_le_two
        refine (mul_le_mul_of_nonneg_left jlog' (mul_nonneg (Nat.cast_nonneg _) je)).trans_eq ?_
        rw [mul_assoc, ← Real.rpow_add j0]; congr 2; ring
      have F1 : F G = 1 := by simp [hF, hf]
      have nm : M G = 0 := by simp [hM, hf]
      have nx : Ex G = 0 := by simp [hEx, hf]
      rw [F1, nm, nx]
      constructor
      · have : 0 ≤ l * w * E G := mul_nonneg (mul_nonneg l0.le w0.le) E0
        linarith
      · have : 0 ≤ w * E G := mul_nonneg w0.le E0
        linarith
    · have F1 : F G = 0 := by simp [hF, hf]
      by_cases hm : D.removed N j G
      · have m1 : M G = (t * Real.exp (2 * l * Y G) + Real.exp (D.L N j G) / t) / 2 := by
          simp only [hM]; rw [if_pos ⟨hf, hm⟩]
        have x1 : Ex G = Real.exp (D.L N j G) := by simp only [hEx]; rw [if_pos ⟨hf, hm⟩]
        have xm : X G ^ l ≤ M G := by
          have h1 := hB N n3 j a hr G hG hf hm
          rw [← hl] at h1
          have h2 := Real.rpow_le_rpow x0' h1 l0.le
          rw [← Real.exp_mul] at h2
          refine h2.trans ?_
          rw [m1]
          have e1 : (Yv D CY N j a G + D.L N j G / (2 * l)) * l = l * Y G + D.L N j G / 2 := by
            simp only [hY]; field_simp
          rw [e1, Real.exp_add]
          set u := Real.exp (l * Y G) with hu
          set v := Real.exp (D.L N j G / 2) with hv
          have eu : Real.exp (2 * l * Y G) = u ^ 2 := by
            rw [hu, sq, ← Real.exp_add]; congr 1; ring
          have ev : Real.exp (D.L N j G) = v ^ 2 := by
            rw [hv, sq, ← Real.exp_add]; congr 1; ring
          rw [eu, ev, le_div_iff₀ two_pos]
          have e2 : t * u ^ 2 + v ^ 2 / t - u * v * 2 = (t * u - v) ^ 2 / t := by
            field_simp; ring
          have : 0 ≤ (t * u - v) ^ 2 / t := div_nonneg (sq_nonneg _) t0.le
          linarith
        have Ex1 : 1 ≤ Ex G := by rw [x1]; exact Real.one_le_exp (L0 G hG)
        have a1 : 0 ≤ l * w * E G := mul_nonneg (mul_nonneg l0.le w0.le) E0
        have a2 : 0 ≤ w * E G := mul_nonneg w0.le E0
        rw [F1]
        constructor
        · linarith
        · linarith
      · have nm : M G = 0 := by simp [hM, hm]
        have nx : Ex G = 0 := by simp [hEx, hm]
        obtain ⟨xp, hlog⟩ := hZ N n2 j a hr G hG hf hm
        have xl : X G ^ l ≤ 1 + l * w * E G :=
          (pw _ xp ((le_abs_self _).trans hlog)).trans (expY G hG l l0.le (by linarith))
        have xa : |X G - 1| ≤ w * E G := by
          have h1 : |X G - 1| ≤ Y G * Real.exp (Y G) := by
            have ex : X G = Real.exp (Real.log (X G)) := (Real.exp_log xp).symm
            set z := Real.log (X G) with hz
            rw [ex]
            have h2 : |Real.exp z - 1| ≤ Real.exp |z| - 1 := by
              rcases le_total 0 z with h | h
              · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]
              · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
                have h3 := Real.exp_pos z
                have h4 : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
                nlinarith [sq_nonneg (Real.exp z - 1), Real.exp_pos (-z)]
            have h5 : Real.exp |z| - 1 ≤ |z| * Real.exp |z| := by
              have := Real.add_one_le_exp (-|z|)
              have h6 := mul_le_mul_of_nonneg_right this (Real.exp_pos |z|).le
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h6
              nlinarith
            exact h2.trans (h5.trans (mul_le_mul hlog (Real.exp_le_exp.2 hlog) (Real.exp_pos _).le y0))
          have h7 : Y G ≤ w * Real.exp (J * Y G) := by
            have h2 : J * Y G ≤ Real.exp (J * Y G) := le_trans (by linarith) (Real.add_one_le_exp _)
            have h3 := mul_le_mul_of_nonneg_left h2 w0.le
            rwa [← mul_assoc, mul_comm w J, wJ, one_mul] at h3
          have h8 : Real.exp (Y G) ≤ Real.exp (J * Y G) :=
            Real.exp_le_exp.2 (le_mul_of_one_le_left y0 J1)
          have h9 : E G = Real.exp (J * Y G) * Real.exp (J * Y G) := by
            show Real.exp (2 * J * Y G) = _
            rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
          rw [h9, ← mul_assoc]
          exact h1.trans (mul_le_mul h7 h8 (Real.exp_pos _).le (mul_nonneg w0.le (Real.exp_pos _).le))
        rw [F1, nm, nx]
        constructor
        · linarith
        · linarith
  -- averages
  have avgEx : avg (regs N j) Ex ≤ t ^ 2 := by
    refine hmid.trans (le_of_eq ?_)
    rw [ht, sq, ← Real.exp_add]; congr 1; ring
  have avgM : avg (regs N j) M ≤ t * (CE + 2) / 2 := by
    have pm : ∀ G ∈ regs N j, M G ≤ (t / 2) * (1 + 2 * l * w * E G) + (1 / (2 * t)) * Ex G := by
      intro G hG
      have y0 := Y0 G hG
      have a0 : 0 ≤ (t / 2) * (1 + 2 * l * w * E G) := by
        have : 0 ≤ 2 * l * w * E G := mul_nonneg (mul_nonneg (by linarith) w0.le) (Real.exp_pos _).le
        exact mul_nonneg (by linarith) (by linarith)
      by_cases hc : ¬D.fail N j G ∧ D.removed N j G
      · simp only [hM, hEx]; rw [if_pos hc, if_pos hc]
        have h1 := expY G hG (2 * l) (by linarith) two_l
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t / 2 by linarith)
        have e1 : (t * Real.exp (2 * l * Y G) + Real.exp (D.L N j G) / t) / 2 =
            t / 2 * Real.exp (2 * l * Y G) + 1 / (2 * t) * Real.exp (D.L N j G) := by field_simp
        rw [e1]
        exact add_le_add h2 le_rfl
      · simp only [hM, hEx]; rw [if_neg hc, if_neg hc, mul_zero, add_zero]
        exact a0
    refine (avg_le_avg pm).trans ?_
    rw [avg_add, avg_mul, avg_mul]
    have h1 : avg (regs N j) (fun G => 1 + 2 * l * w * E G) ≤ 1 + CE := by
      rw [avg_add, avg_mul]
      refine add_le_add (avg_const_le _ zero_le_one) ?_
      have h2 : 2 * l * w ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right two_l w0.le).trans_eq wJ
      have h3 : 0 ≤ avg (regs N j) E :=
        div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)
      exact (mul_le_mul h2 avgE h3 zero_le_one).trans_eq (one_mul _)
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t / 2 by linarith)
    have h5 := mul_le_mul_of_nonneg_left avgEx (show 0 ≤ 1 / (2 * t) by positivity)
    have e2 : 1 / (2 * t) * t ^ 2 = t / 2 := by field_simp
    rw [e2] at h5
    linarith
  have avgF : cr * avg (regs N j) F ≤ t := by
    have h1 := mul_le_mul_of_nonneg_left hfail (le_trans zero_le_one cr1)
    refine h1.trans ?_
    rw [hcr, ← Real.exp_add, ht]
    refine Real.exp_le_exp.2 ?_
    have h2 : (j : ℝ) ^ (1 - 7 * ρ) ≤ (N : ℝ) * (j : ℝ) ^ (1 - 70 * ρ) := by
      have h3 : (j : ℝ) ^ (1 - 7 * ρ) ≤ (j : ℝ) * (j : ℝ) ^ (1 - 70 * ρ) := by
        have e1 : (j : ℝ) * (j : ℝ) ^ (1 - 70 * ρ) = (j : ℝ) ^ (2 - 70 * ρ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (j : ℝ)]
          rw [← Real.rpow_add j0]; congr 1; ring
        rw [e1]
        exact Real.rpow_le_rpow_of_exponent_le j1 (by linarith)
      exact h3.trans (mul_le_mul_of_nonneg_right jN (Real.rpow_nonneg j0.le _))
    linarith
  have avgF' : avg (regs N j) F ≤ t := by
    have h0 : 0 ≤ avg (regs N j) F := div_nonneg (sum_nonneg fun _ _ => F0 _) (Nat.cast_nonneg _)
    exact (le_mul_of_one_le_left h0 cr1).trans avgF
  have avgM' : avg (regs N j) M ≤ (CE + 2) * w := by
    refine avgM.trans ?_
    have h1 := mul_le_mul_of_nonneg_right tw (show (0 : ℝ) ≤ CE + 2 by linarith)
    have h2 : 0 ≤ t * (CE + 2) := mul_nonneg t0.le (by linarith)
    linarith
  have CEw : 0 ≤ CE * w := mul_nonneg CE0.le w0.le
  constructor
  · refine (avg_le_avg fun G hG => (pt G hG).2).trans ?_
    rw [avg_add, avg_add, avg_add, avg_mul, avg_mul, avg_mul]
    have h1 := mul_le_mul_of_nonneg_left avgE w0.le
    have h2 : avg (regs N j) Ex ≤ w := avgEx.trans (le_trans (by rw [sq]; exact mul_le_of_le_one_left t0.le t1) tw)
    have h3 : (2 + cr) * avg (regs N j) F ≤ 3 * w := by
      rw [add_mul]
      linarith
    rw [hCdef]
    linarith
  · refine (avg_le_avg fun G hG => (pt G hG).1).trans ?_
    rw [avg_add, avg_add, avg_add, avg_mul, avg_mul]
    have h0 := avg_const_le (regs N j) (show (0 : ℝ) ≤ 1 from zero_le_one)
    have h1 := mul_le_mul_of_nonneg_left avgE (mul_nonneg l0.le w0.le)
    have h2 : (CE + 2) * w ≤ (CE + 2) * (l * w) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left w0.le l1) (by linarith)
    have h3 : cr * avg (regs N j) F ≤ l * w :=
      avgF.trans (tw.trans (le_mul_of_one_le_left w0.le l1))
    have lw : 0 ≤ l * w := mul_nonneg l0.le w0.le
    have e1 : C * l * w = (4 * CE + 12) * (l * w) := by rw [hCdef]; ring
    rw [e1]
    have := mul_nonneg CE0.le lw
    linarith

end

end BoundedDegree.Local
