module

public import LatinSeq.MeanUpper.Exceptional

@[expose] public section

/-!
# The upper bound on the mean number of perfect matchings, at the degrees `4 j < n`

`stepMeanUpper`. The graphs which are not exceptional give the bound (`mean_split`); the exceptional part of `E Z` is
transferred to the degree `j - 1` (`nu_bound`, `exc_prob`).
-/

namespace LatinSeq.MeanUpper

open Finset Equiv Filter LatinSeq.Moments
open scoped Classical Topology

noncomputable section

variable {n j m : ℕ} {v w : Fin m → ℕ}

/-- The exceptional part of the mean. -/
def nuE (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (n j : ℕ) : ℝ :=
  EL n j (fun G => (Z G : ℝ) * if Exc H c j G then 1 else 0) / zbar n j

lemma nuE_nonneg (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 ≤ nuE H c n j := by
  refine div_nonneg ?_ (zbar_pos hj1 hjn).le
  have := EL_mono (n := n) (j := j) (f := fun _ => 0) (g := fun G => (Z G : ℝ) * if Exc H c j G then 1 else 0)
    fun G _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)
  rwa [P_zero] at this

/-- The mean, up to its exceptional part. `ε` is the error of the Taylor polynomial. -/
lemma mean_split (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (hj1 : 1 ≤ j) (hjn : j ≤ n) {L : ℕ} {ε : ℝ}
    (hlin : ∀ G ∈ regs n j, Ptaylor L n j G - EL n j (Ptaylor L n j) = lin H c j G)
    (zf : ∀ G ∈ regs n j, NormBound 2 n j G → |Real.log ((Wpoly G (pdens n j)).eval 1) - Ptaylor L n j G| ≤ ε) :
    zbar n j ≤ (n.factorial : ℝ) * pdens n j ^ n * Real.exp (EL n j (Ptaylor L n j) + ε) *
      (1 + EL n j fun G => (Ptaylor L n j G - EL n j (Ptaylor L n j)) ^ 2) + nuE H c n j * zbar n j := by
  have hp := pdens_pos hj1 hjn
  have hz := zbar_pos hj1 hjn
  set A : ℝ := n.factorial * pdens n j ^ n with hA
  have A0 : 0 < A := mul_pos (by exact_mod_cast n.factorial_pos) (pow_pos hp _)
  set Λ := Ptaylor L n j with hΛ
  set Λb := EL n j Λ with hΛb
  have pt : ∀ G ∈ regs n j, (Z G : ℝ) ≤ A * Real.exp (Λb + ε) * (1 + ((Λ G - Λb) + (Λ G - Λb) ^ 2)) +
      (Z G : ℝ) * if Exc H c j G then 1 else 0 := by
    intro G hG
    have hl := hlin G hG
    set x := Λ G - Λb with hx
    have pos : 0 ≤ 1 + (x + x ^ 2) := by nlinarith [sq_nonneg (x + 1)]
    by_cases he : Exc H c j G
    · rw [if_pos he, mul_one]
      exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg A0.le (Real.exp_pos _).le) pos)
    · rw [if_neg he, mul_zero, add_zero]
      have he' : NormBound 2 n j G ∧ |x| ≤ 1 := by
        rw [hl]; unfold Exc at he; push Not at he; exact he
      have z1 := zf G hG he'.1
      have zq := Z_eq hj1 hjn G
      rw [← hA] at zq
      have Zp : (0 : ℝ) < Z G := by exact_mod_cast Z_pos_of_regs hG hj1
      have Wp : 0 < (Wpoly G (pdens n j)).eval 1 := by
        rw [zq] at Zp; exact (mul_pos_iff_of_pos_left A0).1 Zp
      have z2 := (abs_le.1 z1).2
      have z3 : (Wpoly G (pdens n j)).eval 1 ≤ Real.exp (Λb + ε) * Real.exp x := by
        rw [← Real.exp_add, ← Real.log_le_iff_le_exp Wp, hx]; linarith
      have z4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le he'.2)).2
      rw [zq, mul_assoc A]
      refine mul_le_mul_of_nonneg_left (z3.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)) A0.le
      linarith
  have h1 := EL_mono pt
  rw [P_add _ fun G => A * Real.exp (Λb + ε) * (1 + ((Λ G - Λb) + (Λ G - Λb) ^ 2)),
    P_mul _ _ fun G => 1 + ((Λ G - Λb) + (Λ G - Λb) ^ 2), P_add _ (fun _ => 1), EL_const hjn,
    P_add _ (fun G => Λ G - Λb), P_sub _ Λ fun _ => Λb, EL_const hjn, ← hΛb, sub_self, zero_add] at h1
  have h2 : EL n j (fun G => (Z G : ℝ) * if Exc H c j G then 1 else 0) = nuE H c n j * zbar n j := by
    rw [nuE, div_mul_cancel₀ _ hz.ne']
  rw [h2] at h1
  exact h1

/-- The exceptional part is small. -/
lemma nuE_le (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (hj1 : 1 ≤ j) (hjn : j ≤ n) {C1 : ℝ} (hC1 : 0 ≤ C1)
    (hrel : relVar n (n + 1 - j) ≤ 1)
    (prob : (EL n (n + 1 - j) fun K => PA K fun σ => if Exc H c j (G' K σ) then (1 : ℝ) else 0) ≤
      C1 * (((n : ℝ) ^ 4)⁻¹ + ((j : ℝ)⁻¹) ^ 3)) :
    nuE H c n j ≤ Real.sqrt (2 * C1) * (((n : ℝ) ^ 2)⁻¹ + sj j) := by
  have h1 := nu_bound hj1 hjn (Exc H c j)
  change nuE H c n j ^ 2 ≤ _ at h1
  have sj0 := sj_nonneg j
  have n20 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
  have p0 : 0 ≤ EL n (n + 1 - j) fun K => PA K fun σ => if Exc H c j (G' K σ) then (1 : ℝ) else 0 := by
    have := EL_mono (n := n) (j := n + 1 - j) (f := fun _ => 0)
      (g := fun K => PA K fun σ => if Exc H c j (G' K σ) then (1 : ℝ) else 0)
      fun K _ => PA_nonneg fun σ => by split_ifs <;> norm_num
    rwa [P_zero] at this
  refine le_of_sq_le_sq (h1.trans ((mul_le_mul (by linarith : _ ≤ (2 : ℝ)) prob p0 zero_le_two).trans ?_))
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg n20 sj0))
  rw [mul_pow, Real.sq_sqrt (by positivity), ← sj_sq hj1]
  have e : ((n : ℝ) ^ 4)⁻¹ = (((n : ℝ) ^ 2)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  have : ((n : ℝ) ^ 4)⁻¹ + sj j ^ 2 ≤ (((n : ℝ) ^ 2)⁻¹ + sj j) ^ 2 := by
    rw [e]; nlinarith [mul_nonneg n20 sj0]
  calc 2 * (C1 * (((n : ℝ) ^ 4)⁻¹ + sj j ^ 2)) = 2 * C1 * (((n : ℝ) ^ 4)⁻¹ + sj j ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- The combination of the counts is the centred Taylor polynomial. -/
lemma taylor_lin (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (hjn : j ≤ n) {L : ℕ} {κ : ℝ}
    (hP : ∀ G ∈ regs n j, Ptaylor L n j G = κ + ∑ a, c a * inj (H a) G) :
    ∀ G ∈ regs n j, Ptaylor L n j G - EL n j (Ptaylor L n j) = lin H c j G := by
  intro G hG
  have mean : EL n j (Ptaylor L n j) = κ + ∑ a, c a * EL n j (inj (H a)) := by
    rw [EL_congr hP, P_add _ (fun _ => κ), EL_const hjn, P_sum _ _ fun a G => c a * inj (H a) G]
    congr 1
    exact sum_congr rfl fun a _ => P_mul _ _ _
  rw [hP G hG, mean, add_sub_add_left_eq_sub, ← sum_sub_distrib, lin]
  exact sum_congr rfl fun a _ => by ring

/-- The shift of the means is small for large `j`. -/
lemma shift_le (H : ∀ a, Pat (v a) (w a)) (c : Fin m → ℝ) (hj1 : 1 ≤ j) {CT : ℝ}
    (hcT : ∀ a, |c a| * sz n j (H a) ≤ CT) {Cs : Fin m → ℝ} (hCs0 : ∀ a, 0 ≤ Cs a)
    (hCs : ∀ a, |EL n (j - 1) (inj (H a)) - EL n j (inj (H a))| ≤ Cs a * (sz n j (H a) / j))
    (big : 3 * ∑ a, CT * Cs a ≤ j) :
    ∑ a, |c a| * |EL n (j - 1) (inj (H a)) - EL n j (inj (H a))| ≤ 1 / 3 := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have h1 : ∀ a, |c a| * |EL n (j - 1) (inj (H a)) - EL n j (inj (H a))| ≤ CT * Cs a / j := by
    intro a
    refine (mul_le_mul_of_nonneg_left (hCs a) (abs_nonneg _)).trans ?_
    have := mul_le_mul_of_nonneg_right (hcT a) (div_nonneg (hCs0 a) hj0.le)
    calc |c a| * (Cs a * (sz n j (H a) / j)) = |c a| * sz n j (H a) * (Cs a / j) := by ring
      _ ≤ CT * (Cs a / j) := this
      _ = _ := by ring
  refine (sum_le_sum fun a _ => h1 a).trans ?_
  rw [← sum_div, div_le_iff₀ hj0]
  linarith

theorem stepMeanUpper : StepMeanUpper := by
  intro ie nt cv zf tpl tv dm
  obtain ⟨η, hη, L₀, CZ, zf⟩ := zf
  obtain ⟨Ld, dm⟩ := dm
  obtain ⟨CD, dm⟩ := dm Ld le_rfl
  refine ⟨L₀, fun L hL => ?_⟩
  have zfL := zf L hL
  obtain ⟨m, v, w, H, hcyc, hex, CT, tp⟩ := tpl L
  have e1 : ∀ a, 1 ≤ (H a).card := by
    intro a
    obtain ⟨q, hq, x, y, h⟩ := hcyc a
    exact card_pos.2 ⟨_, (h ⟨0, by omega⟩).1⟩
  choose Dv hDv0 hDv using fun a => cv (v a) (w a) (H a) (hex a)
  choose Cs hCs0 hCs using fun a => mean_shift ie (hex a)
  obtain ⟨CN, nt⟩ := nt (1 / 2) (by norm_num) 4
  obtain ⟨CV, hCV0, tv⟩ := tv L
  have X20 : 0 ≤ ∑ a, |CT| ^ 2 * Dv a := sum_nonneg fun a _ => mul_nonneg (by positivity) (hDv0 a)
  have X40 : 0 ≤ ∑ a, |CT| ^ 4 * Cw (H a) := sum_nonneg fun a _ => mul_nonneg (by positivity) (Cw_nonneg _)
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = |CN| + 72 * (m * ∑ a, |CT| ^ 2 * Dv a) +
    81 * ((m : ℝ) ^ 3 * ∑ a, |CT| ^ 4 * Cw (H a)) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = Real.sqrt (2 * C1) := ⟨_, rfl⟩
  have c'0 : 0 ≤ c' := hc' ▸ Real.sqrt_nonneg _
  refine ⟨fun n j => (|CZ| + CV + 2 * c') * (((n : ℝ) ^ 2)⁻¹ + sj j), fun n j => mul_nonneg (by positivity)
    (add_nonneg (by positivity) (sj_nonneg j)), tendsto_delta _, ?_⟩
  obtain ⟨N1, hN1⟩ := exists_nat_ge (max |CD| (max (3 * ∑ a, |CT| * Cs a) (4 * c')))
  filter_upwards [zfL, tp, eventually_all.2 hDv, eventually_all.2 hCs, nt, tv, dm,
    tendsto_bsize.eventually_ge_atTop (max 3 N1), eventually_ge_atTop (max N1 (32 * ∑ a, (H a).card))]
    with n zfL tp hDv hCs nt tv dm hb hn j hbj hjn4
  have hj3 : 3 ≤ j := (le_max_left _ _).trans (hb.trans hbj)
  have hjN1 : (N1 : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans (hb.trans hbj)
  have hnN1 : (N1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hjn : j ≤ n := by omega
  have hj1 : 1 ≤ j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨κ, c, hc, hP⟩ := tp j hbj hjn
  have hcT : ∀ a, |c a| * sz n j (H a) ≤ |CT| := by
    intro a
    rw [sz, ← mul_div_assoc, div_le_iff₀ hn0, ← mul_assoc]
    exact (hc a).trans (mul_le_mul_of_nonneg_right (le_abs_self CT) hn0.le)
  have hlin := taylor_lin H c hjn hP
  have shift := shift_le H c hj1 hcT hCs0 (fun a => hCs a j hbj hjn)
    ((le_max_left _ (4 * c')).trans ((le_max_right _ _).trans (hN1.trans hjN1)))
  have hn32 : ∀ a, 32 * (H a).card ≤ n := by
    intro a
    have h1 : (H a).card ≤ ∑ a, (H a).card := single_le_sum (f := fun a => (H a).card) (fun _ _ => Nat.zero_le _)
      (mem_univ a)
    have h2 := (le_max_right N1 _).trans hn
    omega
  have prob := exc_prob H c (by omega : 2 ≤ j) (by omega : 4 * j ≤ n) hcT hex e1 hn32 shift hDv0
    (fun a => hDv a (j - 1) (by omega) (by omega)) (abs_nonneg CN)
    ((nt (j - 1) (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  rw [← hC1] at prob
  have hrel : relVar n (n + 1 - j) ≤ 1 := by
    refine (dm (n + 1 - j) (by omega) (by omega)).1.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have : CD ≤ n := (le_abs_self CD).trans ((le_max_left _ _).trans (hN1.trans hnN1))
    exact this.trans (le_self_pow₀ hn1 (by norm_num))
  have νs := nuE_le H c hj1 hjn C10 hrel prob
  rw [← hc'] at νs
  have ν0 := nuE_nonneg H c hj1 hjn
  have key := mean_split H c hj1 hjn hlin fun G hG hN => (zfL j hbj hjn G hG hN).2
  set s : ℝ := ((n : ℝ) ^ 2)⁻¹ + sj j with hs
  have sj0 := sj_nonneg j
  have n20 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
  have νh : nuE H c n j ≤ 1 / 2 := by
    refine νs.trans ?_
    have h1 : s ≤ 2 * (j : ℝ)⁻¹ := by
      have a1 : ((n : ℝ) ^ 2)⁻¹ ≤ (j : ℝ)⁻¹ := by
        refine inv_anti₀ hj0 ?_
        have : (j : ℝ) ≤ n := by exact_mod_cast hjn
        nlinarith
      have := sj_le hj1
      rw [hs]; linarith
    have h2 : 4 * c' ≤ j :=
      (le_max_right (3 * ∑ a, |CT| * Cs a) (4 * c')).trans ((le_max_right _ _).trans (hN1.trans hjN1))
    refine (mul_le_mul_of_nonneg_left h1 c'0).trans ?_
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hj0]
    linarith
  have fin := log_bound (zbar_pos hj1 hjn)
    (mul_pos (by exact_mod_cast n.factorial_pos) (pow_pos (pdens_pos hj1 hjn) _)) key ν0 νh
  refine fin.trans ?_
  have f1 : CZ * ((n : ℝ) ^ 4)⁻¹ ≤ |CZ| * s := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self CZ) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have : ((n : ℝ) ^ 4)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num))
    linarith
  have f2 : (EL n j fun G => (Ptaylor L n j G - EL n j (Ptaylor L n j)) ^ 2) ≤ CV * s := by
    have VV : (EL n j fun G => (Ptaylor L n j G - EL n j (Ptaylor L n j)) ^ 2) ≤ CV * ((j : ℝ)⁻¹) ^ 3 := tv j hbj hjn
    refine VV.trans (mul_le_mul_of_nonneg_left ?_ hCV0)
    rw [← sj_sq hj1]
    have : sj j ≤ 1 := (sj_le hj1).trans (inv_le_one_of_one_le₀ hj1r)
    nlinarith
  have e : EL n j (Ptaylor L n j) = Emu n j (Ptaylor L n j) := rfl
  rw [← e]
  linarith

end

end LatinSeq.MeanUpper
