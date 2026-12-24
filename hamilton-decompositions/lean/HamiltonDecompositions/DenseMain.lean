module

public import HamiltonDecompositions.DenseLim
public import HamiltonDecompositions.ConcentrationDense
public import HamiltonDecompositions.TemplatesReduction
public import HamiltonDecompositions.Consistency

/-!
# `DenseExpansion` from `InclusionExpansion`, `ZeroFree` and `TaylorForm`

Port of `DenseMain.lean` of the project `twoFactorizations`. The limit `(2κ + κ²)/6` is the same as for the 2-factors,
although the probabilities of the triangles and of the 4-cycles are zero here.
-/

@[expose] public section

namespace HamiltonDecompositions.Dense

open Finset Filter Polynomial
open OneFactorizations (regs Emu Ymat)
open OneFactorizations.Cumulants (cl qm chiG HG)
open OneFactorizations.MeanExpansion (Weight pat simp1 pg mult s0 t0 chiR LF)
open TwoFactorizations (pdens bsize tendsto_bsize mul_bsize_le card_regs_pos pow_le_of_bsize_le InclusionExpansion)
open TwoFactorizations.Dense hiding high_order coeff_low four_eq ev tendsto_args tendsto_ev low_order zeroFreeAt_large 
  denseExpansion_of_taylorForm m2 cont Q hG Pp w3_eq w4_eq coeff1 coeff2 coeff3 coeff4 val_K22 val_P2 val_K2
open scoped Classical Topology

noncomputable section

/-- **The Taylor coefficients of order at least five are negligible in mean.** -/
theorem high_order (tf : TaylorForm) (i : ℕ) (hi : 5 ≤ i) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 2 * j → j + 1 ≤ n →
      |Emu (2 * n + 1) (2 * j) fun G => iteratedDeriv i
          (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial| ≤
        C * ((((2 * n + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
  obtain ⟨k, hk, heq⟩ := tf i (by omega)
  have hR : ∀ R : Setoid (Fin i × Fin 2), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 2 * j → j + 1 ≤ n →
      |(if (∀ e, qm R (e, 0) ≠ qm R (e, 1)) then
          k R n * Emu (2 * n + 1) (2 * j) (fun G => ∑ φ : Fin (cl R) ↪ Fin (2 * n + 1),
            ∏ e, Ymat G (pdens n j) (φ (qm R (e, 0))) (φ (qm R (e, 1))))
        else 0)| ≤ C * ((((2 * n + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
    intro R
    by_cases hL : ∀ e, qm R (e, 0) ≠ qm R (e, 1)
    swap
    · refine ⟨0, Eventually.of_forall fun n j _ _ => ?_⟩
      rw [if_neg hL, abs_zero, zero_mul]
    obtain ⟨C1, hC10, hC1⟩ := hk R hL
    obtain ⟨C2, hC20, hC2⟩ := pat_bound (s0 R) (t0 R) hL
    refine ⟨C1 * C2, ?_⟩
    filter_upwards [hC1, hC2] with n h1 h2 j hj hjd
    rw [if_pos hL]
    set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
    have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
    have hN0 : (0 : ℝ) < N := by linarith
    have esum : ∀ G : SimpleGraph (Fin (2 * n + 1)), (∑ φ : Fin (cl R) ↪ Fin (2 * n + 1),
        ∏ e, Ymat G (pdens n j) (φ (qm R (e, 0))) (φ (qm R (e, 1)))) =
        pat (s0 R) (t0 R) (Ymat G (pdens n j)) := by
      intro G
      unfold pat
      rw [← sum_filter]
      symm
      refine sum_bij' (fun x hx => ⟨x, (mem_filter.1 hx).2⟩) (fun φ _ => (φ : Fin (cl R) → Fin (2 * n + 1)))
        (fun _ _ => mem_univ _) (fun φ _ => mem_filter.2 ⟨mem_univ _, φ.injective⟩) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [esum]
    have h2' := h2 j hj hjd
    have hci := count_ineq hi hL
    have hchi : chiR R = chiG (HG R univ) := rfl
    set χ := chiG (HG R univ) with hχ
    set σ := (simp1 (s0 R) (t0 R) + 1) / 2 with hσ
    rw [hchi] at hci
    rw [abs_mul]
    have hX : 0 < N ^ (i + χ) := pow_pos hN0 _
    refine le_of_mul_le_mul_right ?_ hX
    have h3 := mul_le_mul h1 h2' (abs_nonneg _) (mul_nonneg hC10 hN0.le)
    refine le_trans (le_of_eq (by ring)) (h3.trans ?_)
    have key : N * (N ^ cl R * (N⁻¹) ^ σ) ≤ (N⁻¹) ^ 2 * N ^ (i + χ) := by
      have e1 : N * (N ^ cl R * (N⁻¹) ^ σ) = N ^ (cl R + 1) / N ^ σ := by
        rw [inv_pow, pow_succ]; ring
      have e2 : (N⁻¹) ^ 2 * N ^ (i + χ) = N ^ (i + χ) / N ^ 2 := by
        rw [inv_pow]; ring
      rw [e1, e2, div_le_div_iff₀ (pow_pos hN0 _) (pow_pos hN0 _), ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hN1 (by omega)
    have := mul_le_mul_of_nonneg_left key (mul_nonneg hC10 hC20)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  choose C hC using hR
  refine ⟨∑ R, C R, ?_⟩
  filter_upwards [heq, eventually_all.2 hC, mul_bsize_le 4, eventually_ge_atTop 4] with n h1 h2 hb hbn j hj hjd
  have hbj : bsize n ≤ j := by omega
  have e : (Emu (2 * n + 1) (2 * j) fun G => iteratedDeriv i
        (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial) =
      ∑ R : Setoid (Fin i × Fin 2), if (∀ e, qm R (e, 0) ≠ qm R (e, 1)) then
          k R n * Emu (2 * n + 1) (2 * j) (fun G => ∑ φ : Fin (cl R) ↪ Fin (2 * n + 1),
            ∏ e, Ymat G (pdens n j) (φ (qm R (e, 0))) (φ (qm R (e, 1))))
        else 0 := by
    unfold Emu
    rw [sum_congr rfl fun G hG => h1 j hbj (by omega) G hG, sum_comm, sum_div]
    refine sum_congr rfl fun R _ => ?_
    by_cases hL : ∀ e, qm R (e, 0) ≠ qm R (e, 1)
    · simp only [if_pos hL]
      rw [← mul_sum, mul_div_assoc]
    · simp only [if_neg hL, sum_const_zero, zero_div]
  rw [e, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R _ => h2 R j hj hjd)

lemma coeff_low {N : ℕ} (hN : 9 ≤ N) (hm : m2 N ≠ 0) (G : SimpleGraph (Fin N)) (p : ℝ) (Y : Weight (Fin N))
    (hY : Y.y = Ymat G p) : (Wpoly G p).coeff 1 = 0 ∧ (Wpoly G p).coeff 2 = 0 := by
  constructor
  · rw [coeff1, ← hY, full_K2 Y]
    ring
  · rw [coeff2, ← hY, full_P2 Y, full_K22 Y, val_K22 hN hm, val_P2 hN hm]
    have h2 : (N : ℝ) - 2 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 2) (by omega)
    have h3 : (N : ℝ) - 3 ≠ 0 := by exact_mod_cast cast_ne (N := N) (a := 3) (by omega)
    field_simp
    ring

lemma four_eq {N : ℕ} (hm : m2 N ≠ 0) (G : SimpleGraph (Fin N)) (p : ℝ)
    (h1 : (Wpoly G p).coeff 1 = 0) (h2 : (Wpoly G p).coeff 2 = 0) :
    ∑ i ∈ Icc 1 4, iteratedDeriv i (fun t : ℝ => Real.log ((Wpoly G p).eval t)) 0 / i.factorial
      = (Wpoly G p).coeff 3 + (Wpoly G p).coeff 4 := by
  set l : ℕ → ℝ := fun k => iteratedDeriv k (fun t => Real.log ((Wpoly G p).eval t)) 0 with hl
  have hP : (Wpoly G p).eval 0 = 1 := by
    have e : (Wpoly G p).eval 0 = (m2 N)⁻¹ * m2 N := by
      simp [Wpoly, eval_finsetSum, eval_prod, m2]
    rw [e, inv_mul_cancel₀ hm]
  have h0 : (Wpoly G p).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, hP]
  have r : ∀ n : ℕ, ((n + 1).factorial : ℝ) * (Wpoly G p).coeff (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) *
      l (k + 1) * (((n - k).factorial : ℝ) * (Wpoly G p).coeff (n - k)) :=
    OneFactorizations.MeanExpansion.log_rec (Wpoly G p) hP
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  have r3 := r 3
  simp only [sum_range_succ, sum_range_zero, zero_add] at r0 r1 r2 r3
  norm_num [Nat.choose, Nat.factorial, h0, h1, h2] at r0 r1 r2 r3
  have l1 : l 1 = 0 := by linarith
  have l2 : l 2 = 0 := by linarith
  have l3 : l 3 = 6 * (Wpoly G p).coeff 3 := by linarith
  have l4 : l 4 = 24 * (Wpoly G p).coeff 4 := by rw [l1, zero_mul, zero_add] at r3; linarith
  have hsum : ∑ i ∈ Icc 1 4, l i / i.factorial = l 1 + l 2 / 2 + l 3 / 6 + l 4 / 24 := by
    rw [show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num [Nat.factorial]
    ring
  show ∑ i ∈ Icc 1 4, l i / i.factorial = _
  rw [hsum, l1, l2, l3, l4]
  ring

/-- The limit functions evaluated along `N = 2n + 1`. -/
def ev (g : ℝ → ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  g (((2 * n + 1 : ℕ) : ℝ))⁻¹ (((2 * n + 1 : ℕ) : ℝ) ^ 3 * Pp (2 * n + 1) C3)
    (((2 * n + 1 : ℕ) : ℝ) ^ 4 * Pp (2 * n + 1) C4)

lemma tendsto_args : Tendsto (fun n : ℕ => ((((2 * n + 1 : ℕ) : ℝ))⁻¹,
    (((2 * n + 1 : ℕ) : ℝ) ^ 3 * Pp (2 * n + 1) C3, ((2 * n + 1 : ℕ) : ℝ) ^ 4 * Pp (2 * n + 1) C4)))
    atTop (𝓝 (0, 0, 0)) := by
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_odd)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [Pp_zero C3 (by decide) (by decide) (by omega), mul_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [Pp_zero C4 (by decide) (by decide) (by omega), mul_zero]

lemma tendsto_ev {g : ℝ → ℝ → ℝ → ℝ} {l : ℝ}
    (h : ContinuousAt (fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2) (0, 0, 0) ∧ g 0 0 0 = l) :
    Tendsto (ev g) atTop (𝓝 l) := by
  have := h.1.tendsto.comp tendsto_args
  rw [h.2] at this
  exact this

/-- **Orders three and four.** -/
theorem low_order : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 2 * j → j + 1 ≤ n →
    |((2 * n + 1 : ℕ) : ℝ) * (Emu (2 * n + 1) (2 * j) fun G =>
        ∑ i ∈ Icc 1 4, iteratedDeriv i
          (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial) -
      (2 * ((pdens n j)⁻¹ - 1) + ((pdens n j)⁻¹ - 1) ^ 2) / 6| ≤ ε := by
  intro ε hε
  obtain ⟨C3', hC30, hC3⟩ := mean_C3
  obtain ⟨C4', hC40, hC4⟩ := mean_C4
  set err : ℕ → ℝ := fun n =>
    |ev g301 n - 1 / 3| + |ev g302 n - (-1 / 3)| + |ev g401 n - 0| + |ev g402 n - 1 / 2| + |ev g403 n - 0| +
      (|ev g3T0 n| + |ev g4T0 n| + |ev g4T1 n|) * (C3' * (((2 * n + 1 : ℕ) : ℝ))⁻¹) +
      |ev g4F0 n| * (C4' * (((2 * n + 1 : ℕ) : ℝ))⁻¹) with herr
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => (((2 * n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_odd)
    have d : ∀ (g : ℝ → ℝ → ℝ → ℝ) (l : ℝ), Tendsto (ev g) atTop (𝓝 l) →
        Tendsto (fun n => |ev g n - l|) atTop (𝓝 0) := fun g l h => by
      have := (h.sub_const l).abs
      rwa [sub_self, abs_zero] at this
    have t1 := d _ _ (tendsto_ev (g := g301) (l := 1 / 3) ⟨lim0_g301.1, lim0_g301.2.trans (by norm_num)⟩)
    have t2 := d _ _ (tendsto_ev (g := g302) (l := -1 / 3) ⟨lim0_g302.1, lim0_g302.2.trans (by norm_num)⟩)
    have t3 := d _ _ (tendsto_ev (g := g401) (l := 0) ⟨lim0_g401.1, lim0_g401.2.trans (by norm_num)⟩)
    have t4 := d _ _ (tendsto_ev (g := g402) (l := 1 / 2) ⟨lim0_g402.1, lim0_g402.2.trans (by norm_num)⟩)
    have t5 := d _ _ (tendsto_ev (g := g403) (l := 0) ⟨lim0_g403.1, lim0_g403.2.trans (by norm_num)⟩)
    have u1 := (tendsto_ev (g := g3T0) ⟨lim0_g3T0.1, lim0_g3T0.2⟩).abs
    have u2 := (tendsto_ev (g := g4T0) ⟨lim0_g4T0.1, lim0_g4T0.2⟩).abs
    have u3 := (tendsto_ev (g := g4T1) ⟨lim0_g4T1.1, lim0_g4T1.2⟩).abs
    have u4 := (tendsto_ev (g := g4F0) ⟨lim0_g4F0.1, lim0_g4F0.2⟩).abs
    have := ((((t1.add t2).add t3).add t4).add t5).add (((u1.add u2).add u3).mul (hi.const_mul C3'))
    have := this.add (u4.mul (hi.const_mul C4'))
    simp only [mul_zero, add_zero] at this
    exact this
  filter_upwards [herr0.eventually_le_const hε, hC3, hC4, eventually_ge_atTop 4] with n he h3 h4 hn4 j hj hjd
  set κ := (pdens n j)⁻¹ - 1 with hκ
  refine le_trans ?_ he
  have hj0 : 0 < j := by omega
  have hn0 : 0 < n := by omega
  have hp0 : 0 < pdens n j := div_pos (by exact_mod_cast hj0) (by exact_mod_cast hn0)
  have hκ0 : 0 ≤ κ := by
    have hp1 : pdens n j ≤ 1 := by
      unfold pdens
      rw [div_le_one (by exact_mod_cast hn0)]
      exact_mod_cast (by omega : j ≤ n)
    have : 1 ≤ (pdens n j)⁻¹ := one_le_inv_iff₀.2 ⟨hp0, hp1⟩
    rw [hκ]; linarith
  have hκ1 : κ ≤ 1 := by
    have h2 : (1 : ℝ) / 2 ≤ pdens n j := by
      unfold pdens
      rw [div_le_div_iff₀ two_pos (by exact_mod_cast hn0)]
      exact_mod_cast (by omega : 1 * n ≤ j * 2)
    have : (pdens n j)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hp0 two_pos]; linarith
    rw [hκ]; linarith
  have hreg : (regs (2 * n + 1) (2 * j)).Nonempty := by
    have h := card_regs_pos (n := n) (j := j) (by omega)
    exact card_pos.1 (by exact_mod_cast h)
  have hm' : m2 (2 * n + 1) ≠ 0 := by
    have := card_pos.2 (hams_nonempty (n := n) (by omega))
    unfold m2; exact_mod_cast this.ne'
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n + 1)
  set a : ℝ := (ev g301 n * κ + ev g302 n * κ ^ 2 + (ev g401 n * κ + ev g402 n * κ ^ 2 + ev g403 n * κ ^ 3)) / N
    with ha
  set b : ℝ := (ev g3T0 n + (ev g4T0 n + ev g4T1 n * κ)) / N ^ 3 with hb
  set c : ℝ := ev g4F0 n / N ^ 4 with hc
  set T := Emu (2 * n + 1) (2 * j) (fun G => pt (Ymat G (pdens n j)) C3) with hT
  set F := Emu (2 * n + 1) (2 * j) (fun G => pt (Ymat G (pdens n j)) C4) with hF
  have e : (Emu (2 * n + 1) (2 * j) fun G => ∑ i ∈ Icc 1 4, iteratedDeriv i
      (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial) = a + b * T + c * F := by
    refine Emu_affine hreg _ _ _ a b c fun G hG => ?_
    set Y := regW hn0 hj0 G hG with hY
    have hy : Y.y = Ymat G (pdens n j) := rfl
    have hYa : Y.a = κ := rfl
    have low := coeff_low (by omega) hm' G (pdens n j) Y hy
    rw [four_eq hm' G (pdens n j) low.1 low.2, w3_eq (by omega) hm' G (pdens n j) Y hy,
      w4_eq (by omega) hm' G (pdens n j) Y hy, hy, hYa, ha, hb, hc]
    unfold ev
    rw [← hN]
    ring
  rw [e]
  have key : N * (a + b * T + c * F) - (2 * κ + κ ^ 2) / 6 =
      ((ev g301 n - 1 / 3) * κ + (ev g302 n - (-1 / 3)) * κ ^ 2 + (ev g401 n - 0) * κ +
        (ev g402 n - 1 / 2) * κ ^ 2 + (ev g403 n - 0) * κ ^ 3) +
      (ev g3T0 n + ev g4T0 n + ev g4T1 n * κ) * (T / N ^ 2) + ev g4F0 n * (F / N ^ 3) := by
    rw [ha, hb, hc]
    field_simp
    ring
  rw [key]
  have hk : ∀ (x : ℝ) (m : ℕ), |x * κ ^ m| ≤ |x| := by
    intro x m
    rw [abs_mul, abs_of_nonneg (pow_nonneg hκ0 m)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hκ0 hκ1)
  have hk1 : ∀ x : ℝ, |x * κ| ≤ |x| := fun x => by simpa using hk x 1
  have hTb : |T / N ^ 2| ≤ C3' * N⁻¹ := by
    rw [abs_div, abs_of_pos (pow_pos hN0 2), div_le_iff₀ (pow_pos hN0 2)]
    have h := h3 j hj hjd
    change |T| ≤ C3' * N at h
    refine h.trans_eq ?_
    field_simp
  have hFb : |F / N ^ 3| ≤ C4' * N⁻¹ := by
    rw [abs_div, abs_of_pos (pow_pos hN0 3), div_le_iff₀ (pow_pos hN0 3)]
    have h := h4 j hj hjd
    change |F| ≤ C4' * N ^ 2 at h
    refine h.trans_eq ?_
    field_simp
  simp only [herr, ← hN]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (hk1 _) (hk _ 2))) (hk1 _))) (hk _ 2))) (hk _ 3))
  · rw [abs_mul]
    refine mul_le_mul ?_ hTb (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (hk1 _))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hFb (abs_nonneg _)

/-- The zero-free disc allows any large truncation order; we need one which is at least four. -/
lemma zeroFreeAt_large (h : ZeroFree) : ∃ η > (0 : ℝ), ∃ L : ℕ, 4 ≤ L ∧ ∃ C : ℝ, Conc.ZeroFreeAt η L C := by
  obtain ⟨η0, hη0, L0, C0, h⟩ := h
  set η : ℝ := min η0 1 with hη'
  have hη : 0 < η := lt_min hη0 one_pos
  set L : ℕ := ⌈1000 / η⌉₊ with hL
  have hL4 : 4 ≤ L := by
    have h1 : (1000 : ℝ) ≤ 1000 / η := by
      rw [le_div_iff₀ hη]
      have : η ≤ 1 := min_le_right _ _
      linarith
    have h2 : (4 : ℝ) ≤ (L : ℝ) := le_trans (by linarith) (h1.trans (Nat.le_ceil _))
    exact_mod_cast h2
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 200 * 5 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ n j : ℕ, 1 ≤ bsize n → bsize n ≤ j →
      ((2 * n + 1 : ℕ) : ℝ) ^ 5 ≤ c * (j : ℝ) ^ m :=
    ⟨_, fun n j h hj => by rw [hm]; exact pow_le_of_bsize_le h hj 5⟩
  refine ⟨η, hη, L, hL4, 2 * c, ?_⟩
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  unfold Conc.ZeroFreeAt
  filter_upwards [h, hlim.eventually_ge_atTop 2, tendsto_bsize.eventually_ge_atTop 1] with n hn h2 hb
    j hj hjd G hG hNB
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hb.trans hj
  have hz : ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0 := by
    intro t ht
    refine (hn j hj hjd G hG hNB).1 t (ht.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le hj1 (min_le_left _ _)
  refine ⟨hz, ?_⟩
  have hR : (2 : ℝ) ≤ (j : ℝ) ^ η :=
    h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hη.le)
  have h0 : (Wpoly G (pdens n j)).eval 0 = 1 := by
    refine eval_zero_Wpoly G _ fun h0 => hz 0 (by rw [norm_zero]; positivity) ?_
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, h0, map_zero]
  unfold Ptaylor
  refine (OneFactorizations.log_eval_one_approx _ h0 _ hR hz L).trans ?_
  have hLη : (m : ℝ) ≤ η * ((L + 1 : ℕ) : ℝ) := by
    have h1 : 1000 / η ≤ L := by rw [hL]; exact Nat.le_ceil _
    rw [div_le_iff₀ hη] at h1
    have h2 : (m : ℝ) = 1000 := by rw [hm]; norm_num
    rw [h2]
    push_cast
    linarith
  have hpow : (j : ℝ) ^ m ≤ ((j : ℝ) ^ η) ^ (L + 1) := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ η), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj1 hLη
  have hN := hc n j hb hj
  have hN0 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n + 1)
  have hdeg : ((Wpoly G (pdens n j)).natDegree : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast natDegree_Wpoly_le G (pdens n j)
  have hc0 : 0 ≤ c := by
    have h2' : (0 : ℝ) < (j : ℝ) ^ m := pow_pos (by linarith) _
    exact (pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos hN0 5) hN) h2'.le).le
  have hN5 : ((2 * n + 1 : ℕ) : ℝ) ^ 5 ≤ c * ((j : ℝ) ^ η) ^ (L + 1) :=
    hN.trans (mul_le_mul_of_nonneg_left hpow hc0)
  have hX : (0 : ℝ) < ((j : ℝ) ^ η) ^ (L + 1) := by positivity
  rw [inv_pow]
  generalize ((j : ℝ) ^ η) ^ (L + 1) = X at hN5 hX ⊢
  generalize ((2 * n + 1 : ℕ) : ℝ) = N at hN5 hN0 hdeg ⊢
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hX (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hdeg (pow_nonneg hN0.le 4)
  rw [← pow_succ'] at h1
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans hN5) two_pos.le

/-- **Lemma 11.1.** -/
theorem denseExpansion_of_taylorForm (ie : InclusionExpansion) (zf : ZeroFree) (tf : TaylorForm) :
    DenseExpansion := by
  intro ε hε
  obtain ⟨η, hη, L, hL4, CZ, hZF⟩ := zeroFreeAt_large zf
  obtain ⟨C, hC⟩ := Conc.half_main ie (templates_of_coeffs tf) η hη L CZ hZF
  choose CH hCH using fun i : ℕ => fun hi : 5 ≤ i => high_order tf i hi
  have hhigh : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Icc 5 L, ∀ j, n ≤ 2 * j → j + 1 ≤ n →
      |Emu (2 * n + 1) (2 * j) fun G => iteratedDeriv i
          (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial| ≤
        (if h : 5 ≤ i then CH i h else 0) * ((((2 * n + 1 : ℕ) : ℝ))⁻¹) ^ 2 := by
    refine (eventually_all_finset (Icc 5 L)).2 fun i hi => ?_
    have h5 := (mem_Icc.1 hi).1
    rw [dif_pos h5]
    exact hCH i h5
  set S : ℝ := ∑ i ∈ Icc 5 L, if h : 5 ≤ i then CH i h else 0 with hS
  have hi : Tendsto (fun n : ℕ => (((2 * n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_odd)
  have hsq : Tendsto (fun n : ℕ => C * (((2 * n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_odd)).const_mul C
    rwa [mul_zero] at this
  have hS0 : Tendsto (fun n : ℕ => S * (((2 * n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    have := hi.const_mul S
    rwa [mul_zero] at this
  have h3 : (0 : ℝ) < ε / 3 := by positivity
  filter_upwards [hC, hhigh, low_order (ε / 3) h3, hsq.eventually_le_const h3, hS0.eventually_le_const h3,
    eventually_gt_atTop 0] with n hn hh hlo he1 he2 hn0 j hj hjd
  dsimp only
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n + 1)
  rcases eq_or_lt_of_le hjd with heq | hlt
  · subst heq
    have h := dense_top hn0
    dsimp only at h
    rw [← hN] at h
    rw [h, abs_zero]
    positivity
  have hj0 : 0 < j := by omega
  set p := pdens n j with hp
  have hp0 : 0 < p := div_pos (by exact_mod_cast hj0) (by exact_mod_cast hn0)
  set κ := (1 - p) / p with hκ'
  have hκ : p⁻¹ - 1 = κ := by
    rw [hκ', sub_div, one_div, div_self hp0.ne']
  have h1 := (hn j (by omega) hjd).2
  have h2 := hlo j hj hlt
  rw [hκ] at h2
  set E4 := Emu (2 * n + 1) (2 * j) (fun G => ∑ i ∈ Icc 1 4, iteratedDeriv i
    (fun t : ℝ => Real.log ((Wpoly G p).eval t)) 0 / i.factorial) with hE4
  set EH := ∑ i ∈ Icc 5 L, Emu (2 * n + 1) (2 * j) (fun G => iteratedDeriv i
    (fun t : ℝ => Real.log ((Wpoly G p).eval t)) 0 / i.factorial) with hEH
  have hsplit : Emu (2 * n + 1) (2 * j) (Ptaylor L n j) = E4 + EH := by
    have hu : Icc 1 L = Icc 1 4 ∪ Icc 5 L := by
      ext i; simp only [mem_union, mem_Icc]; omega
    have hd : Disjoint (Icc 1 4) (Icc 5 L) := by
      rw [disjoint_left]
      intro i h1 h2
      rw [mem_Icc] at h1 h2
      omega
    simp only [hE4, hEH, Emu]
    rw [← sum_div, ← add_div]
    congr 1
    rw [sum_comm (s := Icc 5 L), ← sum_add_distrib]
    refine sum_congr rfl fun G _ => ?_
    unfold Ptaylor
    rw [hu, sum_union hd]
  have hEHb : |EH| ≤ S * N⁻¹ ^ 2 := by
    rw [hS, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hh i hi j hj hlt)
  rw [hsplit] at h1
  set X := Real.log (zbar (2 * n + 1) j) - Real.log (((hams (2 * n + 1)).card : ℝ) * p ^ (2 * n + 1)) with hX
  have hgoal : Real.log (zbar (2 * n + 1) j) -
      (Real.log (((hams (2 * n + 1)).card : ℝ) * p ^ (2 * n + 1)) + (2 * κ + κ ^ 2) / (6 * N)) =
      (X - (E4 + EH)) + EH + (N * E4 - (2 * κ + κ ^ 2) / 6) / N := by
    rw [hX]
    field_simp
    ring
  rw [hgoal]
  have h1' : |X - (E4 + EH)| ≤ C * N ^ (-(3 / 2 : ℝ)) := by
    rw [hX, sub_sub]; exact h1
  have hb1 : |X - (E4 + EH)| ≤ (ε / 3) / N := by
    refine h1'.trans ?_
    have e : N ^ (-(3 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) / N := by
      rw [show (-(3 / 2 : ℝ)) = -(1 / 2) - 1 by ring, Real.rpow_sub_one hN0.ne']
    rw [e, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right he1 hN0.le
  have hb2 : |EH| ≤ (ε / 3) / N := by
    refine hEHb.trans ?_
    have : S * N⁻¹ ^ 2 = (S * N⁻¹) / N := by ring
    rw [this]
    exact div_le_div_of_nonneg_right he2 hN0.le
  have hb3 : |(N * E4 - (2 * κ + κ ^ 2) / 6) / N| ≤ (ε / 3) / N := by
    rw [abs_div, abs_of_pos hN0]
    exact div_le_div_of_nonneg_right h2 hN0.le
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hb1 hb2)) hb3).trans_eq ?_)
  ring

end

end HamiltonDecompositions.Dense

namespace HamiltonDecompositions

/-- **Section 7, first point.** -/
theorem stepDense : StepDense := fun ie _ zf tf => Dense.denseExpansion_of_taylorForm ie zf tf

end HamiltonDecompositions
