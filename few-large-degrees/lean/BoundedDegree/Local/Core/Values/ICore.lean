module

public import BoundedDegree.Local.Core.Values.Window

@[expose] public section

/-!
# `ICore`: the lower bound of the central integral
-/

namespace BoundedDegree.Local.Core

open Finset Complex MeasureTheory BoundedDegree BoundedDegree.Cum BoundedDegree.Local
  BoundedDegree.Local.Boundary
open scoped Real Classical

noncomputable section

/-- Jensen: a small perturbation changes the integral by at most `exp` of its mean. -/
lemma jensen_le {μ : Measure ℝ} (φ g : ℝ → ℝ) (m : ℝ)
    (h0 : Integrable (fun x => Real.exp (φ x)) μ)
    (h1 : Integrable (fun x => Real.exp (φ x + g x)) μ)
    (h2 : Integrable (fun x => g x * Real.exp (φ x + g x)) μ)
    (hm : ∫ x, g x * Real.exp (φ x + g x) ∂μ ≤ m * ∫ x, Real.exp (φ x + g x) ∂μ) :
    ∫ x, Real.exp (φ x + g x) ∂μ ≤ Real.exp m * ∫ x, Real.exp (φ x) ∂μ := by
  set Z1 := ∫ x, Real.exp (φ x + g x) ∂μ with hZ1
  have key : Real.exp (-m) * ((1 + m) * Z1 - ∫ x, g x * Real.exp (φ x + g x) ∂μ)
      ≤ ∫ x, Real.exp (φ x) ∂μ := by
    have hi : Integrable (fun x => (1 + m) * Real.exp (φ x + g x) - g x * Real.exp (φ x + g x)) μ :=
      (h1.const_mul _).sub h2
    rw [hZ1, ← integral_const_mul, ← integral_sub (h1.const_mul _) h2, ← integral_const_mul]
    refine integral_mono (hi.const_mul _) h0 fun x => ?_
    have e : Real.exp (φ x) = Real.exp (-m) * (Real.exp (m - g x) * Real.exp (φ x + g x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (m - g x)) (Real.exp_pos (φ x + g x)).le
    refine le_trans (le_of_eq (by ring)) this
  have h3 : Real.exp (-m) * Z1 ≤ ∫ x, Real.exp (φ x) ∂μ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) key
    linarith only [hm]
  have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos m).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this

/-- The elementary inequality which makes the tails negligible. -/
lemma tail_num (N : ℝ) (hN : (28311552 : ℝ) ^ 2 ≤ N) :
    18 * N * Real.sqrt N ≤ Real.exp (Real.sqrt N / 16) := by
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  set s := Real.sqrt N with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = N := Real.sq_sqrt hN0
  have hsb : (28311552 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le hN
  have h := Real.pow_div_factorial_le_exp (x := s / 16) (by positivity) 4
  refine le_trans ?_ h
  rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial], div_pow, div_div,
    le_div_iff₀ (by positivity), ← hss]
  have := mul_le_mul_of_nonneg_right (show (18 * 16 ^ 4 * 24 : ℝ) ≤ s by
    norm_num; exact hsb) (pow_nonneg hs0 3)
  nlinarith only [this]

set_option maxHeartbeats 2000000 in
theorem iCore (L Δ : ℕ) (hL : 4 ≤ L) : ICore L Δ := by
  obtain ⟨cw, hcw, hcw1, E, hE, Nw, win⟩ := window L Δ hL
  obtain ⟨cs, hcs, hstep⟩ := cStep (L := L) (Δ := Δ) hL
  obtain ⟨Cd, hCd, hdev⟩ := dev_le L
  obtain ⟨N2, hN2, lr⟩ : ∃ N2 : ℝ → ℝ, (∀ c, 0 < c → 1 ≤ N2 c) ∧ ∀ c0, 0 < c0 → ∀ N : ℝ, N2 c0 ≤ N →
      ∀ (φ : ℝ → ℝ) (A s1 : ℝ), ContinuousOn φ (Set.Icc (-c0) c0) →
      (∀ x : ℝ, |x| ≤ c0 → A + s1 * x - 3 / 2 * N * x ^ 2 ≤ φ x) →
      (∀ x : ℝ, |x| ≤ c0 → φ x ≤ A + s1 * x - N * x ^ 2 / 2) →
      0 < Real.sqrt (N / (2 * π)) * ∫ x in Set.Icc (-c0) c0, Real.exp (φ x) ∧
        |Real.log (Real.sqrt (N / (2 * π)) * ∫ x in Set.Icc (-c0) c0, Real.exp (φ x)) - A|
          ≤ 2 + s1 ^ 2 / (2 * N) := by
    have h : ∀ c : ℝ, ∃ n : ℝ, 0 < c → 1 ≤ n ∧ ∀ N : ℝ, n ≤ N → ∀ (φ : ℝ → ℝ) (A s1 : ℝ),
        ContinuousOn φ (Set.Icc (-c) c) →
        (∀ x : ℝ, |x| ≤ c → A + s1 * x - 3 / 2 * N * x ^ 2 ≤ φ x) →
        (∀ x : ℝ, |x| ≤ c → φ x ≤ A + s1 * x - N * x ^ 2 / 2) →
        0 < Real.sqrt (N / (2 * π)) * ∫ x in Set.Icc (-c) c, Real.exp (φ x) ∧
          |Real.log (Real.sqrt (N / (2 * π)) * ∫ x in Set.Icc (-c) c, Real.exp (φ x)) - A|
            ≤ 2 + s1 ^ 2 / (2 * N) := by
      intro c
      by_cases hc : 0 < c
      · obtain ⟨n, h1, h2⟩ := Lap.lap_rough c hc
        exact ⟨n, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hc⟩
    choose f hf using h
    exact ⟨f, fun c hc => (hf c hc).1, fun c hc => (hf c hc).2⟩
  refine ⟨min cw cs, lt_min hcw hcs, fun c0 hc0 hcmax C hC => ?_⟩
  have hcW : c0 ≤ cw := hcmax.trans (min_le_left _ _)
  have hc1 : c0 ≤ 1 := hcW.trans hcw1
  obtain ⟨K, hK⟩ := hstep c0 hc0 (hcmax.trans (min_le_right _ _))
  obtain ⟨Ns, hs⟩ := hK 1 one_pos
  set C' : ℝ := max (4 * C) (|K| * (Cd + 1) + 2) with hC'
  have hC'0 : 0 ≤ C' := le_trans (by linarith) (le_max_left _ _)
  obtain ⟨Nb, hbN⟩ := bN_large (4 * (Δ : ℝ) + 4 + 32 * E ^ 2 + (128 * C ^ 2 + 1) ^ (10 : ℕ))
  refine ⟨C', hC'0, max (max Nw Ns) (max Nb ⌈max (N2 c0) ((28311552 : ℝ) ^ 2)⌉₊),
    fun N hN j a hr G hG => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨hNw, hNs⟩, hNb, hNc⟩ := hN
  have hNr : max (N2 c0) ((28311552 : ℝ) ^ 2) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNc)
  rw [max_le_iff] at hNr
  obtain ⟨hNN2, hNbig⟩ := hNr
  have hr' := hr
  obtain ⟨hbj, hjN, ha1, haΔ, -, -⟩ := hr'
  have hBj := hbN N hNb j hbj
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hE2 : (0 : ℝ) ≤ E ^ 2 := sq_nonneg _
  have hC10 : (0 : ℝ) ≤ (128 * C ^ 2 + 1) ^ (10 : ℕ) := by positivity
  have j4 : (4 : ℝ) ≤ j := by linarith
  have j0 : (0 : ℝ) < j := by linarith
  have j1 : (1 : ℝ) ≤ j := by linarith
  have hG' : IsRegular G j := (mem_filter.1 hG).2
  have jN : (j : ℝ) ≤ N := by exact_mod_cast (show j ≤ N by omega)
  have N0 : (0 : ℝ) < N := lt_of_lt_of_le j0 jN
  have N1 : (1 : ℝ) ≤ N := le_trans j1 jN
  obtain ⟨d0, d1, hd1, hcont, hlo, hup⟩ := win c0 hc0 hcW N hNw j a hr G hG
  set φ : ℝ → ℝ := fun x => -(N * x ^ 2 / 2) + (Strunc L G j a x).re with hφ
  constructor
  · obtain ⟨p1, p2, -⟩ := hs N hNs j a hr G hG
    have hD := hdev N j G hG' (by exact_mod_cast j4) hjN
    have D0 : 0 ≤ devL L N j G := devL_nonneg _ _ _ _
    have r0 : 0 ≤ (j : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg j0.le _
    have r1 : (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos j1 (by norm_num)
    have h1 := (abs_le.1 p2).1
    have h2 : K * (devL L N j G + (j : ℝ) ^ (-(3 / 2 : ℝ))) ≤ |K| * (Cd * (N / j) + 1) :=
      mul_le_mul (le_abs_self _) (add_le_add hD r1) (by linarith) (abs_nonneg _)
    have huu : -(1 / 4 : ℝ) ≤ uu a / N := by
      have hu : -(1 / 4 : ℝ) ≤ uu a := by
        unfold uu
        have : (0 : ℝ) ≤ 1 / (12 * (a : ℝ)) := by positivity
        linarith
      rw [le_div_iff₀ N0]
      linarith
    have hcc : Real.log (2 * I0 L G j a c0 / cc)
        = Real.log (I0 L G j a c0) + Real.log 2 / 2 - 1 / 4 := by
      unfold cc
      rw [Real.log_div (mul_ne_zero two_ne_zero p1.ne') (by positivity),
        Real.log_mul two_ne_zero p1.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_sqrt (by norm_num), Real.log_exp]
      ring
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    rw [← Real.le_log_iff_exp_le p1]
    have hNj : 0 ≤ (N : ℝ) / j := by positivity
    have h3 : |K| * (Cd * (N / j) + 1) + 2 ≤ C' * (N / j + 1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (4 * C) _)
        (add_nonneg hNj zero_le_one))
      have e : (|K| * (Cd + 1) + 2) * ((N : ℝ) / j + 1) - (|K| * (Cd * (N / j) + 1) + 2)
          = |K| * (N / j) + |K| * Cd + 2 * (N / j) := by ring
      have : 0 ≤ |K| * ((N : ℝ) / j) + |K| * Cd + 2 * (N / j) :=
        add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hNj) (mul_nonneg (abs_nonneg _) hCd))
          (by linarith)
      linarith only [e, this]
    linarith only [h1, h2, h3, hcc, huu, hl2]
  intro S hS
  set n : ℝ := (S.card : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set r : ℝ := (j : ℝ) ^ (-(10 * rho0)) with hr1
  have r0 : 0 < r := Real.rpow_pos_of_pos j0 _
  set g : ℝ → ℝ := fun x => C * (n * (x ^ 2 + |x|)) with hg
  have eI0 : I0 L G j a c0 = Real.sqrt (N / (2 * π)) * ∫ x in Set.Icc (-c0) c0, Real.exp (φ x) := rfl
  have eg : ∀ x : ℝ, -(N * x ^ 2 / 2) + (Strunc L G j a x).re + C * (n * (x ^ 2 + |x|)) = φ x + g x :=
    fun x => rfl
  simp only [eg]
  rw [eI0]
  -- facts on `r`
  have hexp : (10 * rho0 : ℝ) = 1 / 100 := by unfold rho0; norm_num
  have r1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos j1 (by rw [hexp]; norm_num)
  have hrN : (N : ℝ) ^ (-(1 / 100 : ℝ)) ≤ r := by
    rw [hr1, hexp]
    exact Real.rpow_le_rpow_of_nonpos j0 jN (by norm_num)
  have hNr2 : Real.sqrt N ≤ N * r ^ 2 := by
    have h1 : ((N : ℝ) ^ (-(1 / 100 : ℝ))) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg N0.le _) hrN 2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 N0.le)
    have e : (N : ℝ) * ((N : ℝ) ^ (-(1 / 100 : ℝ))) ^ 2 = (N : ℝ) ^ (49 / 50 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul N0.le,
        show (49 / 50 : ℝ) = 1 + -(1 / 100) * ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add N0,
        Real.rpow_one]
    rw [e, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le N1 (by norm_num)
  have htail : 2 * Real.exp 2 * Real.sqrt (N / (2 * π)) ≤ r * Real.exp (N * r ^ 2 / 16) := by
    have h1 := tail_num N hNbig
    have h2 : Real.exp (Real.sqrt N / 16) ≤ Real.exp (N * r ^ 2 / 16) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : (N : ℝ)⁻¹ ≤ r := by
      refine le_trans ?_ hrN
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le N1 (by norm_num)
    have h5 : Real.exp 2 ≤ 9 := by
      have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h7 := Real.exp_one_lt_d9
      have h8 := (Real.exp_pos 1).le
      rw [h6]
      nlinarith only [h7, h8]
    have h9 : Real.sqrt (N / (2 * π)) ≤ Real.sqrt N := by
      refine Real.sqrt_le_sqrt (div_le_self N0.le ?_)
      have := Real.pi_gt_three
      linarith
    have h10 : Real.sqrt N ≤ r * Real.exp (N * r ^ 2 / 16) / 18 := by
      have h11 := mul_le_mul h3 (h1.trans h2) (by positivity) r0.le
      have e : (N : ℝ)⁻¹ * (18 * N * Real.sqrt N) = 18 * Real.sqrt N := by field_simp
      rw [e] at h11
      linarith only [h11]
    have := mul_le_mul h5 (h9.trans h10) (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 9)
    linarith only [this]
  -- sizes
  have hd1s : d1 ^ 2 ≤ E ^ 2 * (N / j) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hd1 2
    rwa [sq_abs, mul_pow] at this
  have hA64 : d1 ^ 2 / (2 * N) ≤ N * r ^ 2 / 64 := by
    have h1 : 1 ≤ (j : ℝ) * r ^ 2 := by
      have e : (j : ℝ) * r ^ 2 = (j : ℝ) ^ (49 / 50 : ℝ) := by
        rw [hr1, hexp, ← Real.rpow_natCast, ← Real.rpow_mul j0.le,
          show (49 / 50 : ℝ) = 1 + -(1 / 100) * ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add j0,
          Real.rpow_one]
      rw [e]
      exact Real.one_le_rpow j1 (by norm_num)
    have h2 : 32 * E ^ 2 ≤ (j : ℝ) ^ 2 * r ^ 2 := by
      have h3 : 32 * E ^ 2 ≤ j := by linarith only [hBj, hE2, hC10, hΔ0]
      have h4 := mul_le_mul_of_nonneg_left h1 j0.le
      nlinarith only [h3, h4]
    rw [div_le_iff₀ (by positivity)]
    refine hd1s.trans ?_
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (N : ℝ))
    nlinarith only [this]
  have hA : d1 ^ 2 / (2 * N) ≤ N * r ^ 2 / 16 := by
    have : 0 ≤ (N : ℝ) * r ^ 2 := by positivity
    linarith only [hA64, this]
  have hnb : n ^ 2 ≤ N ^ 2 * (j : ℝ) ^ (-(3 / 25 : ℝ)) := by
    have h1 := pow_le_pow_left₀ n0 hS 2
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast ((j : ℝ) ^ _), ← Real.rpow_mul j0.le]
    congr 2
    unfold rho0
    norm_num
  have hB : 8 * C ^ 2 * n ^ 2 / N ≤ N * r ^ 2 / 16 := by
    have h1 : 128 * C ^ 2 ≤ (j : ℝ) ^ (1 / 10 : ℝ) := by
      have h2 : (128 * C ^ 2 + 1) ^ (10 : ℕ) ≤ (j : ℝ) := by linarith only [hBj, hE2, hΔ0]
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
      norm_num at h3
      linarith only [h3]
    have e : r ^ 2 = (j : ℝ) ^ (1 / 10 : ℝ) * (j : ℝ) ^ (-(3 / 25 : ℝ)) := by
      rw [hr1, hexp, ← Real.rpow_natCast, ← Real.rpow_mul j0.le, ← Real.rpow_add j0]
      norm_num
    have h4 : 0 ≤ (j : ℝ) ^ (-(3 / 25 : ℝ)) := Real.rpow_nonneg j0.le _
    rw [div_le_iff₀ N0, e]
    have h5 := mul_le_mul_of_nonneg_left hnb (show 0 ≤ 8 * C ^ 2 by positivity)
    have h6 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg (N : ℝ)) h4)
    nlinarith only [h5, h6]
  -- integrability
  have hgc : Continuous g := by
    simp only [hg]; fun_prop
  have i0 : IntegrableOn (fun x => Real.exp (φ x)) (Set.Icc (-c0) c0) :=
    (Real.continuous_exp.comp_continuousOn hcont).integrableOn_Icc
  have i1 : IntegrableOn (fun x => Real.exp (φ x + g x)) (Set.Icc (-c0) c0) :=
    (Real.continuous_exp.comp_continuousOn (hcont.add hgc.continuousOn)).integrableOn_Icc
  have i2 : IntegrableOn (fun x => g x * Real.exp (φ x + g x)) (Set.Icc (-c0) c0) :=
    (hgc.continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hcont.add hgc.continuousOn))).integrableOn_Icc
  have i3 : IntegrableOn (fun x => |x| * Real.exp (φ x + g x)) (Set.Icc (-c0) c0) :=
    (continuous_abs.continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hcont.add hgc.continuousOn))).integrableOn_Icc
  set Z0 := ∫ x in Set.Icc (-c0) c0, Real.exp (φ x) with hZ0
  set Z1 := ∫ x in Set.Icc (-c0) c0, Real.exp (φ x + g x) with hZ1
  have g0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg hC (mul_nonneg n0 (add_nonneg (sq_nonneg _) (abs_nonneg _)))
  have hZ01 : Z0 ≤ Z1 :=
    integral_mono i0 i1 fun x => Real.exp_le_exp.2 (le_add_of_nonneg_right (g0 x))
  have hxc : ∀ x ∈ Set.Icc (-c0) c0, |x| ≤ c0 := fun x hx => abs_le.2 hx
  have hgx : ∀ x ∈ Set.Icc (-c0) c0, g x ≤ 2 * C * n * |x| := by
    intro x hx
    have x1 : |x| ≤ 1 := (hxc x hx).trans hc1
    have h1 : x ^ 2 ≤ |x| := by
      rw [← sq_abs, pow_two]
      exact mul_le_of_le_one_left (abs_nonneg _) x1
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC n0)
    simp only [hg]
    linarith only [this]
  -- lower bound of `Z0`
  have hlow : Real.exp (d0 - 2 - N * r ^ 2 / 16) ≤ Real.sqrt (N / (2 * π)) * Z0 := by
    obtain ⟨p1, p2⟩ := lr c0 hc0 N hNN2 φ d0 d1 hcont hlo hup
    rw [← Real.le_log_iff_exp_le p1]
    have := (abs_le.1 p2).1
    linarith only [this, hA]
  have hsq0 : 0 < Real.sqrt (N / (2 * π)) := Real.sqrt_pos.2 (by positivity)
  have Z00 : 0 < Z0 := pos_of_mul_pos_right (lt_of_lt_of_le (Real.exp_pos _) hlow) hsq0.le
  -- pointwise bound
  have hpt : ∀ x ∈ Set.Icc (-c0) c0, |x| * Real.exp (φ x + g x)
      ≤ r * Real.exp (φ x + g x) + Real.exp (d0 - N * r ^ 2 / 8) := by
    intro x hx
    rcases le_or_gt |x| r with h | h
    · exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have x1 : |x| ≤ 1 := (hxc x hx).trans hc1
      have h1 : φ x + g x ≤ d0 - N * r ^ 2 / 8 := by
        have h2 : φ x ≤ d0 + d1 * x - N * x ^ 2 / 2 := hup x (hxc x hx)
        have h3 := hgx x hx
        have h4 : d1 * x ≤ |d1| * |x| := by rw [← abs_mul]; exact le_abs_self _
        set t : ℝ := |d1| + 2 * C * n with ht
        have h5 : t * |x| - N * x ^ 2 / 4 ≤ t ^ 2 / N := by
          rw [le_div_iff₀ N0, ← sq_abs x]
          nlinarith only [sq_nonneg (t - N * |x| / 2)]
        have h6 : t ^ 2 / N ≤ N * r ^ 2 / 8 := by
          have h7 : t ^ 2 ≤ 2 * d1 ^ 2 + 8 * C ^ 2 * n ^ 2 := by
            rw [ht, ← sq_abs d1]
            nlinarith only [sq_nonneg (|d1| - 2 * C * n)]
          refine (div_le_div_of_nonneg_right h7 N0.le).trans ?_
          have e : (2 * d1 ^ 2 + 8 * C ^ 2 * n ^ 2) / N
              = 4 * (d1 ^ 2 / (2 * N)) + 8 * C ^ 2 * n ^ 2 / N := by field_simp; ring
          rw [e]
          -- the first term is much smaller than needed
          linarith only [hA64, hB]
        have h8 : r ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs x]
          exact pow_le_pow_left₀ r0.le h.le 2
        have h9 := mul_le_mul_of_nonneg_left h8 N0.le
        have e : t * |x| = |d1| * |x| + 2 * C * n * |x| := by rw [ht]; ring
        linarith only [h2, h3, h4, h5, h6, h9, e]
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg r0.le (Real.exp_pos _).le))
      exact (mul_le_of_le_one_left (Real.exp_pos _).le x1).trans (Real.exp_le_exp.2 h1)
  have hvol : ∫ _x in Set.Icc (-c0) c0, Real.exp (d0 - N * r ^ 2 / 8)
      ≤ 2 * Real.exp (d0 - N * r ^ 2 / 8) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hsmall : 2 * Real.exp (d0 - N * r ^ 2 / 8) ≤ r * Z1 := by
    have h1 : 2 * Real.exp (d0 - N * r ^ 2 / 8) * Real.sqrt (N / (2 * π))
        ≤ r * Real.exp (d0 - 2 - N * r ^ 2 / 16) := by
      have e1 : Real.exp (d0 - N * r ^ 2 / 8)
          = Real.exp (d0 - 2 - N * r ^ 2 / 16) * Real.exp 2 * (Real.exp (N * r ^ 2 / 16))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : 2 * Real.exp 2 * Real.sqrt (N / (2 * π)) * (Real.exp (N * r ^ 2 / 16))⁻¹ ≤ r := by
        rw [mul_inv_le_iff₀ (Real.exp_pos _)]
        exact htail
      have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (d0 - 2 - N * r ^ 2 / 16)).le
      rw [e1]
      linarith only [this]
    have h3 : r * Real.exp (d0 - 2 - N * r ^ 2 / 16) ≤ r * (Real.sqrt (N / (2 * π)) * Z1) :=
      mul_le_mul_of_nonneg_left (hlow.trans (mul_le_mul_of_nonneg_left hZ01 hsq0.le)) r0.le
    refine le_of_mul_le_mul_right ((h1.trans h3).trans (le_of_eq (by ring))) hsq0
  have hmean : ∫ x in Set.Icc (-c0) c0, |x| * Real.exp (φ x + g x) ≤ 2 * r * Z1 := by
    have h1 : ∫ x in Set.Icc (-c0) c0, |x| * Real.exp (φ x + g x)
        ≤ ∫ x in Set.Icc (-c0) c0, (r * Real.exp (φ x + g x) + Real.exp (d0 - N * r ^ 2 / 8)) :=
      setIntegral_mono_on i3 ((i1.const_mul r).add (integrableOn_const (by simp))) measurableSet_Icc hpt
    rw [integral_add (i1.const_mul r) (integrableOn_const (by simp)), integral_const_mul] at h1
    linarith only [h1, hvol, hsmall]
  have hm : ∫ x in Set.Icc (-c0) c0, g x * Real.exp (φ x + g x) ≤ (4 * C * n * r) * Z1 := by
    have h1 : ∫ x in Set.Icc (-c0) c0, g x * Real.exp (φ x + g x)
        ≤ ∫ x in Set.Icc (-c0) c0, 2 * C * n * (|x| * Real.exp (φ x + g x)) := by
      refine setIntegral_mono_on i2 (i3.const_mul _) measurableSet_Icc fun x hx => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hgx x hx) (Real.exp_pos _).le
    rw [integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2 * C * n by positivity)
    exact (h1.trans h2).trans (le_of_eq (by ring))
  have hJ := jensen_le (μ := volume.restrict (Set.Icc (-c0) c0)) φ g (4 * C * n * r) i0 i1 i2 hm
  rw [← hZ0, ← hZ1] at hJ
  have hfin : Real.exp (4 * C * n * r) ≤ Real.exp (C' * (n * r)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (le_max_left (4 * C) (|K| * (Cd + 1) + 2))
      (mul_nonneg n0 r0.le)
    linarith only [this]
  have := mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_right hfin Z00.le)) hsq0.le
  exact this.trans (le_of_eq (by ring))

end

end BoundedDegree.Local.Core
