module

public import TwoFactorizations.DenseLim
public import TwoFactorizations.DenseBound
public import TwoFactorizations.ConcentrationDense
public import TwoFactorizations.ZeroFreeReduction
public import TwoFactorizations.TwoFactorCount

/-!
# `DenseExpansion` from `InclusionExpansion`, `ZeroFree` and `TaylorForm`

`StepDense` of `Steps.lean` only has `Templates` as information on the Taylor polynomial, and `Templates` determines it
only up to an arbitrary constant. The proof here uses `TaylorForm`, which implies `Templates`.
-/

@[expose] public section

namespace TwoFactorizations.Dense

open Finset Filter Polynomial
open OneFactorizations (regs Emu Ymat)
open OneFactorizations.MeanExpansion (Weight pat simp1 pg mult)
open scoped Classical Topology

noncomputable section

/-! ## The cycle probabilities -/

/-- `(N-1)! √(N/π) e^(-3/4)`. -/
def Ac (N : ℕ) : ℝ := ((N - 1).factorial : ℝ) * √((N : ℝ) / Real.pi) * Real.exp (-(3 / 4))

lemma Ac_pos {N : ℕ} (h : 0 < N) : 0 < Ac N := by
  unfold Ac
  have : (0 : ℝ) < (N : ℝ) / Real.pi := div_pos (by exact_mod_cast h) Real.pi_pos
  have := Real.sqrt_pos.2 this
  positivity

lemma tendsto_ratio :
    Tendsto (fun N : ℕ => m2 N / Ac N) atTop (𝓝 1) ∧ ∀ᶠ N : ℕ in atTop, 0 < m2 N := by
  obtain ⟨C, hC⟩ := twoFactorCount
  have hm : ∀ N : ℕ, (numTwoFactors N : ℝ) = m2 N := fun N => by
    rw [numTwoFactors_eq]; rfl
  have h1 : Tendsto (fun N : ℕ => C / (N : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun N : ℕ => (5 : ℝ) / (8 * N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h3 : Tendsto (fun N : ℕ => Real.log (m2 N / Ac N) + 5 / (8 * N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hC] with N hN
    rw [Real.norm_eq_abs, ← hm]
    exact hN
  have h4 : Tendsto (fun N : ℕ => Real.log (m2 N / Ac N)) atTop (𝓝 0) := by
    have := h3.sub h2
    simp only [add_sub_cancel_right, sub_zero] at this
    exact this
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < m2 N := by
    filter_upwards [hC, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * C)]
      with N hN h0 h5
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h => ?_
    have h' : (numTwoFactors N : ℝ) = 0 := by rw [hm]; exact h.symm
    change |Real.log ((numTwoFactors N : ℝ) / Ac N) + 5 / (8 * N)| ≤ C / (N : ℝ) ^ 2 at hN
    rw [h', zero_div, Real.log_zero, zero_add] at hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast h0
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)] at hN
    have h6 : 5 * (N : ℝ) ≤ 8 * C := by
      refine le_of_mul_le_mul_right ?_ hN0
      nlinarith
    linarith
  refine ⟨?_, hpos⟩
  have h7 := (Real.continuous_exp.tendsto 0).comp h4
  rw [Real.exp_zero] at h7
  refine h7.congr' ?_
  filter_upwards [hpos, eventually_gt_atTop 0] with N hN h0
  exact Real.exp_log (div_pos hN (Ac_pos h0))

lemma tendsto_one_sub (a : ℝ) : Tendsto (fun N : ℕ => 1 - a / (N : ℝ)) atTop (𝓝 1) := by
  have := (tendsto_const_div_atTop_nhds_zero_nat a).const_sub 1
  rwa [sub_zero] at this

lemma tendsto_div_sub (a : ℝ) : Tendsto (fun N : ℕ => (N : ℝ) / ((N : ℝ) - a)) atTop (𝓝 1) := by
  have h2 := (tendsto_one_sub a).inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [one_sub_div this, inv_div]

lemma tendsto_sqrt_sub (a : ℝ) : Tendsto (fun N : ℕ => √(1 - a / (N : ℝ))) atTop (𝓝 1) := by
  have := (tendsto_one_sub a).sqrt
  rwa [Real.sqrt_one] at this

lemma Ac_sub (N k : ℕ) (h : k < N) (d : ℝ) (hd : ((N - 1).factorial : ℝ) = d * ((N - k - 1).factorial : ℝ))
    (hd0 : d ≠ 0) : Ac (N - k) / Ac N = √(1 - k / (N : ℝ)) / d := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNk : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := Nat.cast_sub h.le
  have h1 : (0 : ℝ) ≤ 1 - k / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hN]; exact_mod_cast h.le
  have h2 : √(((N : ℝ) - k) / Real.pi) = √(1 - k / (N : ℝ)) * √((N : ℝ) / Real.pi) := by
    rw [← Real.sqrt_mul h1]
    congr 1
    field_simp
  unfold Ac
  rw [hd, hNk, h2]
  have h3 : √((N : ℝ) / Real.pi) ≠ 0 := (Real.sqrt_pos.2 (div_pos hN Real.pi_pos)).ne'
  have h4 : ((N - k - 1).factorial : ℝ) ≠ 0 := by positivity
  have h5 : Real.exp (-(3 / 4)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

lemma tendsto_cyc (k : ℕ) (d : ℕ → ℝ) (hd : ∀ N, k < N → ((N - 1).factorial : ℝ) = d N * ((N - k - 1).factorial : ℝ))
    (hl : Tendsto (fun N : ℕ => (N : ℝ) ^ k / d N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ k * (m2 (N - k) / m2 N)) atTop (𝓝 1) := by
  obtain ⟨h1, h2⟩ := tendsto_ratio
  have h3 := h1.comp (tendsto_sub_atTop_nat k)
  have h4 := (h3.div h1 one_ne_zero).mul (hl.mul (tendsto_sqrt_sub k))
  simp only [div_one, mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [h2, eventually_gt_atTop k, (tendsto_sub_atTop_nat k).eventually h2] with N hN hk hNk
  have hA := Ac_pos (N := N) (by omega)
  have hA' := Ac_pos (N := N - k) (by omega)
  have hd0 : d N ≠ 0 := by
    intro h
    have := hd N hk
    rw [h, zero_mul] at this
    exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) this
  have e := Ac_sub N k hk (d N) (hd N hk) hd0
  have e' : √(1 - (k : ℝ) / N) = Ac (N - k) / Ac N * d N := by rw [e, div_mul_cancel₀ _ hd0]
  simp only [Function.comp_apply, Pi.div_apply]
  rw [e']
  have := hN.ne'
  have := hA.ne'
  have := hA'.ne'
  field_simp

lemma fact3 (N : ℕ) (h : 3 < N) : ((N - 1).factorial : ℝ) =
    (((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) * ((N - 3 - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 4 := ⟨N - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 - 1 = m by omega]
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

lemma fact4 (N : ℕ) (h : 4 < N) : ((N - 1).factorial : ℝ) =
    (((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) * ((N : ℝ) - 4)) * ((N - 4 - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 5 := ⟨N - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 4 - 1 = m by omega]
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

lemma tendsto_c3 : Tendsto (fun N : ℕ => (N : ℝ) ^ 3 * (m2 (N - 3) / m2 N)) atTop (𝓝 1) := by
  refine tendsto_cyc 3 _ fact3 ?_
  have := ((tendsto_div_sub 1).mul (tendsto_div_sub 2)).mul (tendsto_div_sub 3)
  rw [one_mul, one_mul] at this
  refine this.congr fun N => ?_
  rw [div_mul_div_comm, div_mul_div_comm]
  ring

lemma tendsto_c4 : Tendsto (fun N : ℕ => (N : ℝ) ^ 4 * (m2 (N - 4) / m2 N)) atTop (𝓝 1) := by
  refine tendsto_cyc 4 _ fact4 ?_
  have := (((tendsto_div_sub 1).mul (tendsto_div_sub 2)).mul (tendsto_div_sub 3)).mul (tendsto_div_sub 4)
  rw [one_mul, one_mul, one_mul] at this
  refine this.congr fun N => ?_
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  ring

/-! ## The weight of a regular graph -/

def regW {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (G : SimpleGraph (Fin (2 * n + 1)))
    (hG : G ∈ regs (2 * n + 1) (2 * j)) : Weight (Fin (2 * n + 1)) where
  y := Ymat G (pdens n j)
  a := (pdens n j)⁻¹ - 1
  symm u v := by simp only [Ymat, eq_comm (a := u), G.adj_comm u v]
  diag u := by simp [Ymat]
  row u := by
    have h1 : ∀ v, Ymat G (pdens n j) u v
        = (if G.Adj u v then (pdens n j)⁻¹ else 0) - 1 + (if u = v then 1 else 0) := by
      intro v
      unfold Ymat
      split_ifs with h h' h'
      · subst h; exact absurd h' G.irrefl
      all_goals ring
    have hdeg : (univ.filter (G.Adj u)).card = 2 * j := by
      have h := (mem_filter.1 hG).2 u
      convert h
    simp only [h1, sum_add_distrib, sum_sub_distrib]
    rw [← sum_filter, sum_const, hdeg, sum_const, sum_ite_eq, if_pos (mem_univ _), card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    unfold pdens
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [inv_div]
    push_cast
    field_simp
    ring
  sq u v h := by
    unfold Ymat
    rw [if_neg h]
    split_ifs <;> ring

/-! ## The Taylor coefficients of order at most four -/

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

/-! ## The triangles and the 4-cycles -/

lemma simp1_of_injective {v : ℕ} {ι : Type*} [Fintype ι] (s t : ι → Fin v) (h : ∀ e, s e ≠ t e)
    (hi : Function.Injective fun e => s(s e, t e)) : simp1 s t = Fintype.card ι := by
  unfold simp1
  rw [OneFactorizations.MeanExpansion.pg_edgeFinset s t h, filter_true_of_mem, card_image_of_injective _ hi,
    card_univ]
  intro z hz
  obtain ⟨e, -, rfl⟩ := mem_image.1 hz
  unfold mult
  rw [card_eq_one]
  refine ⟨e, ?_⟩
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun hf => hi hf, fun hf => hf ▸ rfl⟩

lemma pt_C3 {N : ℕ} (y : Fin N → Fin N → ℝ) : pt y C3 = pat (v := 3) (ι := Fin 3) ![0, 1, 2] ![1, 2, 0] y := by
  unfold pt pat emb
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  simp [C3, Fin.prod_univ_three, mul_assoc]

lemma pt_C4 {N : ℕ} (y : Fin N → Fin N → ℝ) : pt y C4 = pat (v := 4) (ι := Fin 4) ![0, 1, 2, 3] ![1, 2, 3, 0] y := by
  unfold pt pat emb
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  simp [C4, Fin.prod_univ_four, mul_assoc]

lemma mean_C3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 2 * j → j + 1 ≤ n →
    |Emu (2 * n + 1) (2 * j) fun G => pt (Ymat G (pdens n j)) C3| ≤ C * ((2 * n + 1 : ℕ) : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := pat_bound (v := 3) (ι := Fin 3) ![0, 1, 2] ![1, 2, 0] (by decide)
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with n hn j hj hjd
  have h := hn j hj hjd
  rw [simp1_of_injective _ _ (by decide) (by decide), Fintype.card_fin] at h
  simp only [pt_C3]
  refine h.trans_eq ?_
  have h0 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show (3 + 1) / 2 = 2 from rfl]
  field_simp

lemma mean_C4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j, n ≤ 2 * j → j + 1 ≤ n →
    |Emu (2 * n + 1) (2 * j) fun G => pt (Ymat G (pdens n j)) C4| ≤ C * ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := pat_bound (v := 4) (ι := Fin 4) ![0, 1, 2, 3] ![1, 2, 3, 0] (by decide)
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with n hn j hj hjd
  have h := hn j hj hjd
  rw [simp1_of_injective _ _ (by decide) (by decide), Fintype.card_fin] at h
  simp only [pt_C4]
  refine h.trans_eq ?_
  have h0 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show (4 + 1) / 2 = 2 from rfl]
  field_simp

/-! ## The mean of the orders three and four -/

/-- The limit functions evaluated along `N = 2n + 1`. -/
def ev (g : ℝ → ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  g (((2 * n + 1 : ℕ) : ℝ))⁻¹ (((2 * n + 1 : ℕ) : ℝ) ^ 3 * Pp (2 * n + 1) C3)
    (((2 * n + 1 : ℕ) : ℝ) ^ 4 * Pp (2 * n + 1) C4)

lemma tendsto_odd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id

lemma tendsto_args : Tendsto (fun n : ℕ => ((((2 * n + 1 : ℕ) : ℝ))⁻¹,
    (((2 * n + 1 : ℕ) : ℝ) ^ 3 * Pp (2 * n + 1) C3, ((2 * n + 1 : ℕ) : ℝ) ^ 4 * Pp (2 * n + 1) C4)))
    atTop (𝓝 (0, 1, 1)) := by
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_odd)
  · refine (tendsto_c3.comp tendsto_odd).congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    simp only [Function.comp_apply]
    rw [Pp_closed C3 (by decide) (by decide) (by decide) (by omega)]
  · refine (tendsto_c4.comp tendsto_odd).congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    simp only [Function.comp_apply]
    rw [Pp_closed C4 (by decide) (by decide) (by decide) (by omega)]

lemma tendsto_ev {g : ℝ → ℝ → ℝ → ℝ} {l : ℝ}
    (h : ContinuousAt (fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2) (0, 1, 1) ∧ g 0 1 1 = l) :
    Tendsto (ev g) atTop (𝓝 l) := by
  have := h.1.tendsto.comp tendsto_args
  rw [h.2] at this
  exact this

lemma Emu_affine {N r : ℕ} (hr : (regs N r).Nonempty) (f g h : SimpleGraph (Fin N) → ℝ) (a b c : ℝ)
    (e : ∀ G ∈ regs N r, f G = a + b * g G + c * h G) : Emu N r f = a + b * Emu N r g + c * Emu N r h := by
  have h0 : ((regs N r).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hr).ne'
  unfold Emu
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, ← mul_sum, nsmul_eq_mul]
  field_simp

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
    have t1 := d _ _ (tendsto_ev (g := g301) (l := 1 / 3) ⟨lim_g301.1, lim_g301.2.trans (by norm_num)⟩)
    have t2 := d _ _ (tendsto_ev (g := g302) (l := -1 / 3) ⟨lim_g302.1, lim_g302.2.trans (by norm_num)⟩)
    have t3 := d _ _ (tendsto_ev (g := g401) (l := 0) ⟨lim_g401.1, lim_g401.2.trans (by norm_num)⟩)
    have t4 := d _ _ (tendsto_ev (g := g402) (l := 1 / 2) ⟨lim_g402.1, lim_g402.2.trans (by norm_num)⟩)
    have t5 := d _ _ (tendsto_ev (g := g403) (l := 0) ⟨lim_g403.1, lim_g403.2.trans (by norm_num)⟩)
    have u1 := (tendsto_ev (g := g3T0) ⟨lim_g3T0.1, lim_g3T0.2⟩).abs
    have u2 := (tendsto_ev (g := g4T0) ⟨lim_g4T0.1, lim_g4T0.2⟩).abs
    have u3 := (tendsto_ev (g := g4T1) ⟨lim_g4T1.1, lim_g4T1.2⟩).abs
    have u4 := (tendsto_ev (g := g4F0) ⟨lim_g4F0.1, lim_g4F0.2⟩).abs
    have := ((((t1.add t2).add t3).add t4).add t5).add (((u1.add u2).add u3).mul (hi.const_mul C3'))
    have := this.add (u4.mul (hi.const_mul C4'))
    simp only [mul_zero, add_zero] at this
    exact this
  filter_upwards [herr0.eventually_le_const hε, hC3, hC4, eventually_ge_atTop 4,
    tendsto_odd.eventually tendsto_ratio.2] with n he h3 h4 hn4 hm j hj hjd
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
  have hm' : m2 (2 * n + 1) ≠ 0 := hm.ne'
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

/-! ## The truncation order -/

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

/-! ## The conclusion -/

/-- **The dense expansion**, from `InclusionExpansion`, `ZeroFree` and `TaylorForm`. -/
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
  set X := Real.log (zbar (2 * n + 1) j) - Real.log (((regs (2 * n + 1) 2).card : ℝ) * p ^ (2 * n + 1)) with hX
  have hgoal : Real.log (zbar (2 * n + 1) j) -
      (Real.log (((regs (2 * n + 1) 2).card : ℝ) * p ^ (2 * n + 1)) + (2 * κ + κ ^ 2) / (6 * N)) =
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

end TwoFactorizations.Dense
