module

public import HamBip.Low.Lower

/-!
# The lower bound `1 - o(1) ≤ D_n / P_n`
-/

@[expose] public section

namespace HamBip.Low

open Finset Filter Equiv HamBip.Conc LatinSeq.Counting
open LatinSeq (Bip regs Emu Z zbar bsize tendsto_bsize)
open scoped Classical Topology

noncomputable section

variable {n b : ℕ}

theorem Cm_eq (t : ℕ) (ht : t ≤ 1) (ε : ℝ) (m : ℕ) :
    Cm n t ε m = Real.exp (m * (2 * t + ε)) / ((n.factorial : ℝ) ^ t * Bn n m) := by
  unfold Cm
  have e : ∀ i ∈ range m, (Real.exp (-(2 * ((t + 2 * i : ℕ) : ℝ)) - ε) * Fn n)⁻¹ =
      Real.exp (2 * t + ε) * (Real.exp (-(4 * i : ℝ)) * Fn n)⁻¹ := by
    intro i _
    rw [mul_inv, mul_inv, ← mul_assoc, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
    congr 2
    push_cast; ring
  rw [prod_congr rfl e, prod_mul_distrib, prod_const, card_range, ← Real.exp_nat_mul, prod_inv_distrib]
  unfold Bn
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- The estimate of the excess, for both parities. -/
def Yb (ε δ v e : ℝ) (b : ℕ) : ℝ :=
  Real.exp (2 * (b * ε) + δ) * (Real.exp (2 * δ) * Real.sqrt v + e) + (Real.exp (2 * (b * ε) + δ) - 1)

/-- `n` even: the union of the first pairs. -/
theorem sum_even {ε δ v e : ℝ} (n2 : 2 ≤ n) (hb : 4 * b ≤ n) (ε0 : 0 ≤ ε) (δ0 : 0 ≤ δ) (e0 : 0 ≤ e)
    (two : ∀ i ≤ 2 * b, ∀ G ∈ regs n (n - i),
      Real.exp (-(2 * i : ℝ) - ε) * Fn n ≤ HP G ∧ (HP G : ℝ) ≤ Real.exp (-(2 * i : ℝ) + ε) * Fn n)
    (hv : Emu n (2 * b) (fun G => (gf n b G - 1) ^ 2) = v) :
    ∑ H ∈ regs n (0 + 2 * b), |Cm n 0 ε b * W n 0 b Hᶜ - ((regs n (0 + 2 * b)).card : ℝ)⁻¹| ≤ Yb ε δ v e b := by
  rw [Nat.zero_add]
  set R : ℝ := ((regs n (2 * b)).card : ℝ) with hR
  have R0 : 0 < R := regs_card_pos (by omega)
  have P0 : 0 < Ph n b := Ph_pos (by omega)
  have B0 := Bn_pos n b
  have lb := (lists_bounds (ε := ε) (b := b) n2 hb two).1
  rw [← hR] at lb
  set κ : ℝ := Real.exp (b * ε) * (Ph n b * R) / Bn n b with hκ
  have κ1 : 1 ≤ κ := by
    rw [hκ, one_le_div B0, mul_comm (Ph n b)]
    have := mul_le_mul_of_nonneg_left lb.1 (Real.exp_pos (b * ε)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have κ2 : κ ≤ Real.exp (2 * (b * ε) + δ) := by
    have : κ ≤ Real.exp (2 * (b * ε)) := by
      rw [hκ, div_le_iff₀ B0, mul_comm (Ph n b)]
      refine (mul_le_mul_of_nonneg_left lb.2 (Real.exp_pos (b * ε)).le).trans (le_of_eq ?_)
      rw [← mul_assoc, ← Real.exp_add, two_mul]
    exact this.trans (Real.exp_le_exp.2 (by linarith))
  have pt : ∀ H, |Cm n 0 ε b * W n 0 b Hᶜ - R⁻¹| ≤ R⁻¹ * (κ * |gf n b H - 1| + (κ - 1)) := by
    intro H
    have e1 : Cm n 0 ε b * W n 0 b Hᶜ = R⁻¹ * (κ * gf n b H) := by
      rw [Cm_eq 0 (Nat.zero_le _), W_zero]
      unfold gf
      rw [hκ, Nat.cast_zero, mul_zero, zero_add, pow_zero, one_mul]
      have := R0.ne'
      have := P0.ne'
      have := B0.ne'
      field_simp
    have e2 : Cm n 0 ε b * W n 0 b Hᶜ - R⁻¹ = R⁻¹ * (κ * (gf n b H - 1) + (κ - 1)) := by
      rw [e1]; ring
    rw [e2, abs_mul, abs_of_pos (inv_pos.2 R0)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_of_eq ?_)) (inv_pos.2 R0).le
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ κ), abs_of_nonneg (by linarith : (0 : ℝ) ≤ κ - 1)]
  refine (sum_le_sum fun H _ => pt H).trans ?_
  have avg : (∑ H ∈ regs n (2 * b), |gf n b H - 1|) / R ≤ Real.sqrt v := by
    refine (abs_avg_le _ _).trans_eq ?_
    rw [← hv]; rfl
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← hR]
  have eq : R⁻¹ * (κ * (∑ H ∈ regs n (2 * b), |gf n b H - 1|) + R * (κ - 1)) =
      κ * ((∑ H ∈ regs n (2 * b), |gf n b H - 1|) / R) + (κ - 1) := by
    have := R0.ne'
    field_simp
  rw [eq]
  unfold Yb
  refine add_le_add (mul_le_mul κ2 (avg.trans ?_) (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) R0.le)
    (Real.exp_pos _).le) (by linarith)
  have : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith)
  have := le_mul_of_one_le_left (Real.sqrt_nonneg v) this
  linarith

/-- `n` odd: the union of the single matching and of the first pairs. -/
theorem sum_odd {ε δ v e : ℝ} (n2 : 2 ≤ n) (hb : 4 * b + 1 ≤ n) (ε0 : 0 ≤ ε) (δ0 : 0 ≤ δ)
    (two : ∀ i ≤ 2 * b, ∀ G ∈ regs n (n - i),
      Real.exp (-(2 * i : ℝ) - ε) * Fn n ≤ HP G ∧ (HP G : ℝ) ≤ Real.exp (-(2 * i : ℝ) + ε) * Fn n)
    (av : ∀ G ∈ regs n (n - 2 * b), Real.exp (-(2 * b : ℝ) - δ) * n.factorial ≤ Z G ∧
      (Z G : ℝ) ≤ Real.exp (-(2 * b : ℝ) + δ) * n.factorial)
    (hv : Emu n (2 * b) (fun G => (gf n b G - 1) ^ 2) = v)
    (he : LatinSeq.Lower.er1 n (2 * b + 1) = e) (z0 : 0 < zbar n (2 * b + 1)) :
    ∑ H ∈ regs n (1 + 2 * b), |Cm n 1 ε b * W n 1 b Hᶜ - ((regs n (1 + 2 * b)).card : ℝ)⁻¹| ≤ Yb ε δ v e b := by
  rw [Nat.add_comm 1]
  set R : ℝ := ((regs n (2 * b)).card : ℝ) with hR
  set R' : ℝ := ((regs n (2 * b + 1)).card : ℝ) with hR'
  set z := zbar n (2 * b + 1) with hz
  have R0 : 0 < R := regs_card_pos (by omega)
  have R'0 : 0 < R' := regs_card_pos (by omega)
  have P0 : 0 < Ph n b := Ph_pos (by omega)
  have B0 := Bn_pos n b
  have nf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  set y : ℝ := Real.exp (-(2 * b : ℝ)) * n.factorial with hy
  have y0 : 0 < y := mul_pos (Real.exp_pos _) nf
  have split : ∀ a : ℝ, Real.exp (-(2 * b : ℝ) + a) * n.factorial = Real.exp a * y := fun a => by
    rw [hy, Real.exp_add]; ring
  have av' : ∀ K ∈ regs n (2 * b), Real.exp (-δ) * y ≤ Z Kᶜ ∧ (Z Kᶜ : ℝ) ≤ Real.exp δ * y := by
    intro K hK
    have h := av Kᶜ (compl_mem hK)
    rw [sub_eq_add_neg, split, split] at h
    exact h
  have zR : z * R' = ∑ K ∈ regs n (2 * b), (Z Kᶜ : ℝ) := by
    have h := sum_match (n := n) (b := b) (by omega) fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h
    have c : ∑ H ∈ regs n (2 * b + 1), ((LatinSeq.Lower.PM H).card : ℝ) = ∑ H ∈ regs n (2 * b + 1), (Z H : ℝ) := rfl
    rw [← h, c, hz]
    unfold zbar Emu
    rw [← hR', div_mul_cancel₀ _ R'0.ne']
  have zlo : Real.exp (-δ) * y * R ≤ z * R' := by
    rw [zR, hR, mul_comm _ ((regs n (2 * b)).card : ℝ), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun K hK => (av' K hK).1
  have zup : z * R' ≤ Real.exp δ * y * R := by
    rw [zR, hR, mul_comm _ ((regs n (2 * b)).card : ℝ), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun K hK => (av' K hK).2
  have lb := (lists_bounds (ε := ε) (b := b) n2 (by omega) two).1
  rw [← hR] at lb
  set κ : ℝ := Real.exp (b * (2 + ε)) * Ph n b * (z * R') / (n.factorial * Bn n b) with hκ
  set q : ℝ := Ph n b * R / Bn n b with hq
  have q0 : 0 < q := div_pos (mul_pos P0 R0) B0
  have q1 : Real.exp (-(b * ε)) ≤ q := by
    rw [hq, le_div_iff₀ B0, mul_comm (Ph n b)]; exact lb.1
  have q2 : q ≤ Real.exp (b * ε) := by
    rw [hq, div_le_iff₀ B0, mul_comm (Ph n b)]; exact lb.2
  have ey : Real.exp (b * (2 + ε)) * y = Real.exp (b * ε) * n.factorial := by
    rw [hy, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have kq : ∀ a : ℝ, Real.exp (b * (2 + ε)) * Ph n b * (Real.exp a * y * R) / (n.factorial * Bn n b) =
      Real.exp a * Real.exp (b * ε) * q := by
    intro a
    have e : Real.exp (b * (2 + ε)) * Ph n b * (Real.exp a * y * R) =
        Real.exp a * (Real.exp (b * (2 + ε)) * y) * (Ph n b * R) := by ring
    rw [e, ey, hq]
    have := nf.ne'
    have := B0.ne'
    field_simp
  have D0 : 0 < (n.factorial : ℝ) * Bn n b := mul_pos nf B0
  have C0 : 0 ≤ Real.exp (b * (2 + ε)) * Ph n b := (mul_pos (Real.exp_pos _) P0).le
  have κlo : Real.exp (-δ) ≤ κ := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left zlo C0) D0.le
    rw [kq, ← hκ] at h
    refine le_trans ?_ h
    rw [mul_assoc]
    refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
    have := mul_le_mul_of_nonneg_left q1 (Real.exp_pos (b * ε)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have κup : κ ≤ Real.exp (2 * (b * ε) + δ) := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left zup C0) D0.le
    rw [kq, ← hκ] at h
    refine h.trans ?_
    rw [show 2 * (b * ε) + δ = δ + b * ε + b * ε by ring, Real.exp_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_left q2 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have κ0 : 0 < κ := lt_of_lt_of_le (Real.exp_pos _) κlo
  have κ1 : |κ - 1| ≤ Real.exp (2 * (b * ε) + δ) - 1 := by
    have h1 := Real.add_one_le_exp (-δ)
    have h2 := Real.add_one_le_exp δ
    have h3 : Real.exp δ ≤ Real.exp (2 * (b * ε) + δ) := by
      have : 0 ≤ (b : ℝ) * ε := by positivity
      exact Real.exp_le_exp.2 (by linarith)
    have h4 : 0 ≤ (b : ℝ) * ε := by positivity
    have h5 := Real.add_one_le_exp (2 * (b * ε) + δ)
    rw [abs_le]
    constructor <;> linarith
  set X : Bip n → ℝ := fun H => ∑ σ ∈ LatinSeq.Lower.PM H, gf n b (H \ LatinSeq.Counting.mg σ) with hX
  have pt : ∀ H, |Cm n 1 ε b * W n 1 b Hᶜ - R'⁻¹| ≤
      R'⁻¹ * (κ * ((∑ σ ∈ LatinSeq.Lower.PM H, |gf n b (H \ LatinSeq.Counting.mg σ) - 1|) / z + |(Z H : ℝ) / z - 1|) +
        |κ - 1|) := by
    intro H
    have XW : (W n 1 b Hᶜ : ℝ) = Ph n b * X H := by
      rw [W_one, Nat.cast_sum, hX]
      dsimp only
      rw [mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      unfold gf
      rw [mul_div_cancel₀ _ P0.ne']
    have e1 : Cm n 1 ε b * W n 1 b Hᶜ = R'⁻¹ * (κ * (X H / z)) := by
      rw [Cm_eq 1 le_rfl, XW, hκ, Nat.cast_one, mul_one, pow_one]
      have := R'0.ne'
      have := z0.ne'
      have := nf.ne'
      have := B0.ne'
      field_simp
    have e2 : Cm n 1 ε b * W n 1 b Hᶜ - R'⁻¹ = R'⁻¹ * (κ * (X H / z - 1) + (κ - 1)) := by
      rw [e1]; ring
    have XZ : |X H - Z H| ≤ ∑ σ ∈ LatinSeq.Lower.PM H, |gf n b (H \ LatinSeq.Counting.mg σ) - 1| := by
      have e : X H - Z H = ∑ σ ∈ LatinSeq.Lower.PM H, (gf n b (H \ LatinSeq.Counting.mg σ) - 1) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [e]; exact abs_sum_le_sum_abs _ _
    have tri : |X H / z - 1| ≤
        (∑ σ ∈ LatinSeq.Lower.PM H, |gf n b (H \ LatinSeq.Counting.mg σ) - 1|) / z + |(Z H : ℝ) / z - 1| := by
      have e : X H / z - 1 = (X H - Z H) / z + ((Z H : ℝ) / z - 1) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_div, abs_of_pos z0]
      exact div_le_div_of_nonneg_right XZ z0.le
    rw [e2, abs_mul, abs_of_pos (inv_pos.2 R'0)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) (inv_pos.2 R'0).le
    rw [abs_mul, abs_of_pos κ0]
    exact mul_le_mul_of_nonneg_left tri κ0.le
  refine (sum_le_sum fun H _ => pt H).trans ?_
  set S1 := ∑ H ∈ regs n (2 * b + 1), ∑ σ ∈ LatinSeq.Lower.PM H, |gf n b (H \ LatinSeq.Counting.mg σ) - 1| with hS1
  set S2 := ∑ H ∈ regs n (2 * b + 1), |(Z H : ℝ) / z - 1| with hS2
  have total : (∑ H ∈ regs n (2 * b + 1), R'⁻¹ *
      (κ * ((∑ σ ∈ LatinSeq.Lower.PM H, |gf n b (H \ LatinSeq.Counting.mg σ) - 1|) / z + |(Z H : ℝ) / z - 1|) + |κ - 1|)) =
      κ * (S1 / (z * R') + S2 / R') + |κ - 1| := by
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib, ← sum_div, ← hS1, ← hS2, ← hR']
    have := R'0.ne'
    have := z0.ne'
    field_simp
  rw [total]
  have m1 : S1 / (z * R') ≤ Real.exp (2 * δ) * Real.sqrt v := by
    have avg : (∑ K ∈ regs n (2 * b), |gf n b K - 1|) / R ≤ Real.sqrt v := by
      refine (abs_avg_le _ _).trans_eq ?_
      rw [← hv]; rfl
    have s1 : S1 ≤ Real.exp δ * y * (R * Real.sqrt v) := by
      rw [hS1, sum_match (n := n) (b := b) (by omega) fun K => |gf n b K - 1|]
      refine (sum_le_sum fun K hK => mul_le_mul_of_nonneg_right (av' K hK).2 (abs_nonneg _)).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_pos (Real.exp_pos _) y0).le
      rw [div_le_iff₀ R0] at avg
      linarith
    have s2 : y * R ≤ Real.exp δ * (z * R') := by
      have := mul_le_mul_of_nonneg_left zlo (Real.exp_pos δ).le
      rwa [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    rw [div_le_iff₀ (mul_pos z0 R'0)]
    refine s1.trans ?_
    have := mul_le_mul_of_nonneg_left s2 (mul_nonneg (Real.exp_pos δ).le (Real.sqrt_nonneg v))
    have e2 : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by rw [two_mul, Real.exp_add]
    rw [e2]
    linarith
  have m2 : S2 / R' = e := by
    rw [← he, hS2, hR']
    rfl
  have m10 : 0 ≤ S1 / (z * R') :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mul_pos z0 R'0).le
  have m20 : 0 ≤ S2 / R' := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) R'0.le
  unfold Yb
  exact add_le_add (mul_le_mul κup (add_le_add m1 m2.le) (add_nonneg m10 m20) (Real.exp_pos _).le) κ1

/-! ## The step -/

theorem stepLowerH : StepLowerH := by
  intro _ av small conc ε0 hε0
  obtain ⟨εn, εpos, εb, εz, hbd⟩ := hp_bounds av
  obtain ⟨Ca, Ca0, avo⟩ := LatinSeq.Counting.avoid
  have conc73 : LatinSeq.Concentration := by
    have R := LatinSeq.results
    have mom := R.moments R.normExp
    have incl := R.inclusion mom
    have norm := R.normRegular mom
    have cvar := R.countVariance mom
    have var := R.taylorVariance cvar R.templates
    have dense := R.dense R.normExp R.zeroFree R.templates var
    have mean := R.meanUpper incl norm cvar R.zeroFree R.templates var dense
    exact R.concentration norm R.zeroFree var dense mean
  -- the second moment of the block
  set v : ℕ → ℝ := fun n => Emu n (2 * bh n) fun G => (gf n (bh n) G - 1) ^ 2 with hv
  have v0 : ∀ n, 0 ≤ v n := fun n => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have vlim : Tendsto v atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨k0, h⟩ := small (η / 2) (by positivity)
    filter_upwards [h, tendsto_bh.eventually_ge_atTop k0, tendsto_bsize.eventually_ge_atTop 3] with n hn hk h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (v0 n)]
    exact lt_of_le_of_lt (hn (bh n) hk (bh_le h3)) (by linarith)
  set δn : ℕ → ℝ := fun n => Ca * (2 * (bh n : ℝ)) * (2 * bh n + 1) / n with hδn
  have δlim : Tendsto δn atTop (𝓝 0) := by
    have t := ((bh_pow 2 (by norm_num)).const_mul (4 * Ca)).add ((bh_pow 1 (by norm_num)).const_mul (2 * Ca))
    simp only [mul_zero, add_zero] at t
    exact t.congr fun n => by simp only [hδn]; ring
  have sm : ∀ᶠ n : ℕ in atTop, 40 * bh n ≤ n := by
    have t := (bh_pow 1 (by norm_num)).const_mul (40 : ℝ)
    rw [mul_zero] at t
    filter_upwards [t.eventually_le_const one_pos, eventually_ge_atTop 1] with n h n1
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    rw [pow_one, mul_div_assoc', div_le_one n0] at h
    exact_mod_cast h
  have range : ∀ᶠ n : ℕ in atTop, 2 * bh n + 1 ∈ Icc (bsize n) (n - bsize n) := by
    filter_upwards [sm, tendsto_bsize.eventually_ge_atTop 3] with n h h3
    have a := bh_ge (n := n)
    have c := bh_le h3
    rw [mem_Icc]; omega
  set e : ℕ → ℝ := fun n => LatinSeq.Lower.er1 n (2 * bh n + 1) with he
  have e0 : ∀ n, 0 ≤ e n := fun n => LatinSeq.Lower.er1_nonneg _ _
  have elim : Tendsto e atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall e0) ?_ conc73
    filter_upwards [range] with n h
    exact single_le_sum (f := fun j => LatinSeq.Lower.er1 n j) (fun j _ => LatinSeq.Lower.er1_nonneg _ _) h
  set Y : ℕ → ℝ := fun n => Yb (εn n) (δn n) (v n) (e n) (bh n) with hY
  have Ylim : Tendsto Y atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * ((bh n : ℝ) * εn n) + δn n) atTop (𝓝 0) := by
      have := (εb.const_mul 2).add δlim
      simpa only [mul_zero, add_zero] using this
    have h2 := (Real.continuous_exp.tendsto 0).comp h1
    have h3 := (Real.continuous_exp.tendsto (2 * (0 : ℝ))).comp (δlim.const_mul 2)
    have h4 := (h2.mul ((h3.mul vlim.sqrt).add elim)).add (h2.sub_const 1)
    simp only [Real.exp_zero, mul_zero, Real.sqrt_zero, add_zero, sub_self] at h4
    exact h4
  set S : ℕ → ℝ := fun n => ∑ j ∈ Icc (bsize n + 1) n, er1 n j with hS
  have Slim : Tendsto S atTop (𝓝 0) := conc
  obtain ⟨d, hd, hd1, hdε⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ d ≤ ε0 :=
    ⟨min ε0 1, lt_min hε0 one_pos, min_le_right _ _, min_le_left _ _⟩
  set θ : ℝ := d / 3 with hθ
  set low : ℕ → ℝ := fun n => (1 - 4 * ((bh n : ℝ) * εn n)) - Y n - 3 * S n - v n / θ ^ 2 with hlow
  have lowlim : Tendsto low atTop (𝓝 1) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (εb.const_mul 4)).sub Ylim).sub (Slim.const_mul 3)
      |>.sub (vlim.div_const (θ ^ 2))
    simp only [mul_zero, sub_zero, zero_div] at h1
    exact h1
  filter_upwards [lowlim.eventually_const_le (show 1 - d / 3 < 1 by linarith), sm, hbd,
    εz.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num), tendsto_bsize.eventually_ge_atTop 3, range,
    eventually_ge_atTop 2] with n hl h40 hb hε4 h3 hr n2
  set b := bh n with hbb
  set t := n % 2 with ht
  set L := n / 2 with hL
  have t1 : t ≤ 1 := by omega
  have htL : t + 2 * L = n := by omega
  have b2 := bh_ge (n := n)
  have b3 := bh_le h3
  rw [← hbb] at b2 b3
  have two : ∀ i ≤ 2 * b + 1, ∀ G ∈ regs n (n - i),
      Real.exp (-(2 * i : ℝ) - εn n) * Fn n ≤ HP G ∧ (HP G : ℝ) ≤ Real.exp (-(2 * i : ℝ) + εn n) * Fn n :=
    fun i hi G hG => hb.2 i (by omega) G hG
  have twoi : ∀ i < b, ∀ G ∈ regs n (n - (t + 2 * i)),
      Real.exp (-(2 * ((t + 2 * i : ℕ) : ℝ)) - εn n) * Fn n ≤ HP G ∧
        (HP G : ℝ) ≤ Real.exp (-(2 * ((t + 2 * i : ℕ) : ℝ)) + εn n) * Fn n :=
    fun i hi G hG => two _ (by omega) G hG
  have le := rho_le (t := t) n2 b (by omega) fun i hi G hG => (twoi i hi G hG).1
  have exb := ex_le (t := t) n2 (b := b) (by omega) (le b le_rfl)
  have exY : ex n t b ≤ Y n := by
    refine exb.trans ?_
    have z0 : 0 < zbar n (2 * b + 1) := by
      rw [mem_Icc] at hr
      exact LatinSeq.zbar_pos (by omega) (by omega)
    have δ0 : 0 ≤ δn n := by simp only [hδn]; positivity
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [show t = 0 from h]
      exact sum_even n2 (by omega) (εpos n) δ0 (e0 n) (fun i hi => two i (by omega)) rfl
    · rw [show t = 1 from h]
      refine sum_odd n2 (by omega) (εpos n) δ0 (fun i hi => two i (by omega)) (fun G hG => ?_) rfl rfl z0
      obtain ⟨lo, up⟩ := avo n (2 * b) (by omega) G hG
      have c : Ca * (((2 * b : ℕ) : ℝ) * (((2 * b : ℕ) : ℝ) + 1)) / n = δn n := by
        simp only [hδn, ← hbb]; push_cast; ring
      have c2 : ((2 * b : ℕ) : ℝ) = 2 * (b : ℝ) := by push_cast; ring
      rw [c, c2] at lo up
      exact ⟨lo, up⟩
  have M : 1 - 4 * ((b : ℝ) * εn n) ≤ mass n t b := by
    refine le_trans ?_ (mass_first n2 t1 (εpos n) (by linarith) b (by omega) twoi b le_rfl)
    have h := one_add_mul_le_pow (a := -(4 * εn n)) (by linarith [εpos n]) b
    rw [← sub_eq_add_neg] at h
    linarith
  have tel := telescope (t := t) n2 htL t1 (b := b) (s := bsize n + 1) (by omega) (by omega)
  have mono : mass n t (L - b) ≤ mass n t b :=
    antitone_nat_of_succ_le (f := mass n t) mass_antitone (by omega : b ≤ L - b)
  have fin := final_bound (t := t) n2 rfl htL (b := b) (by omega) (δ := θ) (v := v n) (by positivity)
    (by rw [hθ]; linarith) rfl
  have hS' : ∑ i ∈ Icc (bsize n + 1) n, er1 n i = S n := rfl
  rw [hS'] at tel
  have l : low n ≤ mass n t (L - b) - (v n / θ ^ 2 + ex n t (L - b)) := by
    simp only [hlow, ← hbb]
    linarith
  have h1 : (1 - θ) * (1 - d / 3) ≤ (Dn n : ℝ) / Pn n :=
    (mul_le_mul_of_nonneg_left (hl.trans l) (by rw [hθ]; linarith)).trans fin
  refine le_trans ?_ h1
  rw [hθ]
  nlinarith [sq_nonneg d]

end

end HamBip.Low
