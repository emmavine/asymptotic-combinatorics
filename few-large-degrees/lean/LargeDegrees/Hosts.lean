module

public import LargeDegrees.Hypotheses
public import MixedDegree.Final

@[expose] public section

/-!
# The random hosts (lemmas 4.1, 5.3 and 5.4), from the hypotheses of §§ 2 to 5

`hostMean_of`, `hostEntropy_of`, `denseHost_of`.
-/

namespace LargeDegrees

open Finset BoundedDegree Spectral Filter Topology Asymptotics
open scoped Classical

noncomputable section

/-! ## Eventual inequalities -/

lemma eventually_log_rpow (p c : ℝ) (hp : 0 < p) (hc : 0 < c) : ∀ᶠ N : ℕ in atTop, Real.log N ≤ c * (N : ℝ) ^ p := by
  have h := (isLittleO_log_rpow_atTop hp).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with N hN h1
  rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hN
  exact hN

lemma eventually_log_ge (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ Real.log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

lemma eventually_rpow_ge (p c : ℝ) (hp : 0 < p) : ∀ᶠ N : ℕ in atTop, c ≤ (N : ℝ) ^ p :=
  ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

lemma eventually_omega_le {ω : ℕ → ℝ} (hω : SlowFunction ω) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ω N ≤ c * Real.log N := by
  filter_upwards [hω.isLittleO.bound hc, eventually_log_ge 0] with N hN h0
  rw [Real.norm_of_nonneg (zero_le_one.trans (hω.one_le N)), Real.norm_of_nonneg h0] at hN
  exact hN

/-- The sizes used for the hosts. -/
structure Sizes (N : ℕ) : Prop where
  N1 : (1000 : ℝ) ≤ N
  L16 : 16 ≤ Real.log N
  Lsmall : Real.log N ≤ (N : ℝ) ^ ((1 : ℝ) / 20) / 8
  y8 : 8 ≤ (N : ℝ) ^ ((1 : ℝ) / 5)

lemma eventually_sizes : ∀ᶠ N : ℕ in atTop, Sizes N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1000 : ℝ)), eventually_log_ge 16,
    eventually_log_rpow (1 / 20) (1 / 8) (by norm_num) (by norm_num), eventually_rpow_ge (1 / 5) 8 (by norm_num)]
    with N a b c d
  exact ⟨a, b, by linarith, d⟩

/-- What the sizes give for a host of degree `s` and factors of degree `d`. -/
lemma sizes_host {N s d : ℕ} {w : ℝ} (S : Sizes N) (hw1 : 1 ≤ w) (hwL : w ≤ Real.log N) (hsN : s ≤ N - 1)
    (hd : (N : ℝ) / w ≤ d) (hsd : (N : ℝ) / w ≤ (s : ℝ) - d) :
    1 ≤ d ∧ d < s ∧ specT N ≤ (s : ℝ) / 2 ∧ 40 ≤ kap s d (specT N) ∧
      Real.log (3 * N) + (N : ℝ) * specT N / s + 4 * N / kap s d (specT N) ≤ 3 * (N : ℝ) ^ ((3 : ℝ) / 5) := by
  have hN := S.N1
  have N0 : (0 : ℝ) < N := by linarith
  have w0 : 0 < w := by linarith
  have L0 : 0 ≤ Real.log N := by linarith [S.L16]
  set L := Real.log N with hL
  have q0 : 0 < (N : ℝ) / w := div_pos N0 w0
  have d0 : (0 : ℝ) < d := q0.trans_le hd
  have sd0 : (0 : ℝ) < (s : ℝ) - d := q0.trans_le hsd
  have s0 : (0 : ℝ) < s := by linarith
  have hsN' : (s : ℝ) ≤ N := by exact_mod_cast (hsN.trans (Nat.sub_le _ _))
  have hp : ∀ a b : ℝ, (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) := fun a b => (Real.rpow_add N0 a b).symm
  have hsq : Real.sqrt N = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hL10 : L ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 10) / 64 := by
    have h := mul_le_mul S.Lsmall S.Lsmall L0 (div_nonneg (Real.rpow_nonneg N0.le _) (by norm_num))
    have e : (N : ℝ) ^ ((1 : ℝ) / 20) / 8 * ((N : ℝ) ^ ((1 : ℝ) / 20) / 8) = (N : ℝ) ^ ((1 : ℝ) / 10) / 64 := by
      rw [div_mul_div_comm, hp]; norm_num
    rw [pow_two]; rwa [e] at h
  have hspec0 : 0 ≤ specT N := mul_nonneg (Real.sqrt_nonneg _) L0
  have hsge : 2 * ((N : ℝ) / w) ≤ s := by linarith
  have hspec : specT N ≤ (N : ℝ) / w := by
    rw [le_div_iff₀ w0]
    calc specT N * w ≤ specT N * L := mul_le_mul_of_nonneg_left hwL hspec0
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) * L ^ 2 := by rw [specT, ← hL, hsq]; ring
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg N0.le _)
          have : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have := Real.rpow_nonneg N0.le ((1 : ℝ) / 10)
          linarith
      _ = N := by rw [hp]; norm_num
  have h1d : 1 ≤ d := by exact_mod_cast (Nat.cast_pos.1 d0)
  have hds : d < s := by
    have : (d : ℝ) < s := by linarith
    exact_mod_cast this
  have hs2 : specT N ≤ (s : ℝ) / 2 := by linarith
  have hLam : (N : ℝ) / w / 2 ≤ Spectral.Lam s d * s := by
    have e : Spectral.Lam s d * s = (d : ℝ) * ((s : ℝ) - d) / s := by unfold Spectral.Lam; field_simp
    rw [e, le_div_iff₀ s0]
    rcases le_total (d : ℝ) ((s : ℝ) - d) with h | h
    · nlinarith [mul_le_mul hd (show (s : ℝ) / 2 ≤ (s : ℝ) - d by linarith) (by positivity) d0.le]
    · nlinarith [mul_le_mul hsd (show (s : ℝ) / 2 ≤ (d : ℝ) by linarith) (by positivity) sd0.le]
  have hLam0 : 0 ≤ Spectral.Lam s d := by
    have h : 0 ≤ Spectral.Lam s d * s := le_trans (by positivity) hLam
    exact nonneg_of_mul_nonneg_left h s0
  have hkap : (N : ℝ) / w / 4 ≤ kap s d (specT N) := by
    have h : Spectral.Lam s d * ((s : ℝ) / 2) ≤ kap s d (specT N) := mul_le_mul_of_nonneg_left (by linarith) hLam0
    linarith
  have hNw : (N : ℝ) / L ≤ (N : ℝ) / w := div_le_div_of_nonneg_left N0.le w0 hwL
  have h160 : 160 * L ≤ N := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (N : ℝ) / 20 := by
      have h19 : (20 : ℝ) ≤ (N : ℝ) ^ ((19 : ℝ) / 20) := by
        have h8 : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) ^ ((19 : ℝ) / 20) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h4 : (N : ℝ) ^ ((19 : ℝ) / 20) = (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 20) := by
          rw [eq_div_iff (Real.rpow_pos_of_pos N0 _).ne', hp]; norm_num
        have h5 : (N : ℝ) ^ ((19 : ℝ) / 20) = (N : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [hp]; norm_num
        have h6 : (3 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
          have h7 : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith [S.y8]
        rw [h5]; nlinarith [S.y8]
      have e : (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((19 : ℝ) / 20) = N := by rw [hp]; norm_num
      have := mul_le_mul_of_nonneg_left h19 (Real.rpow_nonneg N0.le ((1 : ℝ) / 20))
      linarith
    linarith [S.Lsmall]
  have h40 : 40 ≤ kap s d (specT N) := by
    have h : 40 ≤ (N : ℝ) / L / 4 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by linarith [S.L16])]; linarith
    linarith
  refine ⟨h1d, hds, hs2, h40, ?_⟩
  have t1 : Real.log (3 * N) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) N0.ne']
    have : Real.log 3 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have t2 : (N : ℝ) * specT N / s ≤ (N : ℝ) ^ ((3 : ℝ) / 5) / 128 := by
    have h1 : (N : ℝ) * specT N / s ≤ specT N * L / 2 := by
      rw [div_le_iff₀ s0]
      have h2 : (N : ℝ) ≤ L * s / 2 := by
        have : 2 * ((N : ℝ) / L) ≤ s := by linarith
        rw [← mul_div_assoc, div_le_iff₀ (by linarith [S.L16])] at this
        linarith
      have := mul_le_mul_of_nonneg_right h2 hspec0
      linarith
    have h3 : specT N * L = (N : ℝ) ^ ((1 : ℝ) / 2) * L ^ 2 := by rw [specT, ← hL, hsq]; ring
    have h4 := mul_le_mul_of_nonneg_left hL10 (Real.rpow_nonneg N0.le ((1 : ℝ) / 2))
    have h5 : (N : ℝ) ^ ((1 : ℝ) / 2) * ((N : ℝ) ^ ((1 : ℝ) / 10) / 64) = (N : ℝ) ^ ((3 : ℝ) / 5) / 64 := by
      rw [← mul_div_assoc, hp]; norm_num
    linarith
  have t3 : 4 * (N : ℝ) / kap s d (specT N) ≤ 16 * L := by
    have k0 : 0 < kap s d (specT N) := by linarith
    rw [div_le_iff₀ k0]
    have h : (N : ℝ) / L / 4 ≤ kap s d (specT N) := by linarith
    rw [div_div, div_le_iff₀ (by linarith [S.L16])] at h
    nlinarith
  have hL35 : L ≤ (N : ℝ) ^ ((3 : ℝ) / 5) / 8 := by
    have : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (N : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith [S.Lsmall]
  have := Real.rpow_nonneg N0.le ((3 : ℝ) / 5)
  linarith

/-! ## Averages and probabilities -/

lemma avg_ite {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] (c : ℝ) :
    avg s (fun x => if p x then c else 0) = c * ((s.filter p).card / s.card) := by
  unfold avg
  rw [← sum_filter, sum_const, nsmul_eq_mul]; ring

/-- Lemma 2.9(2): a rare event of the reference law stays rare under a law of small relative entropy. -/
lemma prob_le {N : ℕ} {Ω : Type*} [DecidableEq Ω] (U : Finset Ω) (hU : U.Nonempty) (π : Ω → SimpleGraph (Fin N))
    (T : Finset (SimpleGraph (Fin N))) (hT : ∀ x ∈ U, π x ∈ T) (p : SimpleGraph (Fin N) → Prop) [DecidablePred p]
    {a : ℝ} (ha : 0 < a) (hp : ((T.filter p).card : ℝ) ≤ Real.exp (-a) * T.card) :
    avg U (fun x => if p (π x) then (1 : ℝ) else 0) ≤ (kl U π (fun _ => (T.card : ℝ)⁻¹) + Real.log 2) / a := by
  obtain ⟨x0, hx0⟩ := hU
  have T0 : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 ⟨_, hT x0 hx0⟩
  set g : SimpleGraph (Fin N) → ℝ := fun y => Real.exp (if p y then a else 0) with hg
  have h := gibbs ⟨x0, hx0⟩ π (fun _ => (T.card : ℝ)⁻¹) g T hT (fun _ _ => inv_pos.2 T0)
    (fun _ _ => (Real.exp_pos _).le) (fun _ _ => Real.exp_pos _)
  have e1 : avg U (fun x => Real.log (g (π x))) = a * avg U (fun x => if p (π x) then (1 : ℝ) else 0) := by
    unfold avg
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [hg]; simp only [Real.log_exp]
    split_ifs <;> simp
  have e2 : ∑ y ∈ T, (T.card : ℝ)⁻¹ * g y ≤ 2 := by
    have hgle : ∀ y ∈ T, g y ≤ 1 + (if p y then Real.exp a else 0) := by
      intro y _
      simp only [hg]
      split_ifs <;> simp
    have h2 := sum_le_sum hgle
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_filter, sum_const, nsmul_eq_mul] at h2
    have h3 : ((T.filter p).card : ℝ) * Real.exp a ≤ T.card := by
      have := mul_le_mul_of_nonneg_right hp (Real.exp_pos a).le
      have e : Real.exp (-a) * T.card * Real.exp a = T.card := by
        rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
    rw [← mul_sum, inv_mul_le_iff₀ T0]
    linarith
  have e3 : 0 < ∑ y ∈ T, (T.card : ℝ)⁻¹ * g y :=
    sum_pos (fun _ _ => mul_pos (inv_pos.2 T0) (Real.exp_pos _)) ⟨_, hT x0 hx0⟩
  have e4 := Real.log_le_log e3 e2
  rw [e1] at h
  rw [le_div_iff₀ ha]
  linarith

/-! ## Existence of regular graphs -/

lemma regs_nonempty : ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, 1 ≤ s → s ≤ N - 1 → Even (N * s) →
    (regs N s).Nonempty := by
  obtain ⟨N₀, h⟩ := regularCount_of_local BoundedDegree.localEstimate (1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop N₀] with N hN s hs1 hsN he
  rcases eq_or_lt_of_le hsN with rfl | hlt
  · exact ⟨⊤, mem_regs.2 isRegular_top⟩
  have h' := h N hN s hs1 (by omega) he
  rw [nonempty_iff_ne_empty]
  intro h0
  rw [h0] at h'
  norm_num at h'

/-! ## Lemma 5.3(5) -/

theorem hostMean_of (himp : ImportedFactorCount) (hcr : CrudeUpper) (htail : SpectralTail) : HostMean := by
  intro ω hω ε hε
  obtain ⟨N₁, h1⟩ := himp ω hω (ε / 2) (by positivity)
  obtain ⟨N₂, h2⟩ := htail
  have hlim : Tendsto (fun N : ℕ => ((N : ℝ) ^ ((4 : ℝ) / 5)) ^ 2 * Real.exp (-(1 / 2) * (N : ℝ) ^ ((4 : ℝ) / 5)))
      atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1 / 2) (by norm_num)
    have h' := h.comp ((tendsto_rpow_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).comp tendsto_natCast_atTop_atTop)
    exact h'.congr fun N => by simp [Function.comp, Real.rpow_two]
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂, eventually_sizes,
    eventually_omega_le hω 1 one_pos, regs_nonempty,
    hlim.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))] with N n1 n2 S hwL hne hsmall
  intro s d hsN hNs hNd hd hsd
  rw [one_mul] at hwL
  have hw1 := hω.one_le N
  set w := ω N with hw
  have w0 : 0 < w := by linarith
  obtain ⟨h1d, hds, -, -, -⟩ := sizes_host S hw1 hwL hsN hd hsd
  have hne' : (regs N s).Nonempty := hne s (by omega) hsN hNs
  refine ⟨hne', ?_⟩
  have hN := S.N1
  have N0 : (0 : ℝ) < N := by linarith
  set L := Real.log N with hL
  set y := (N : ℝ) ^ ((4 : ℝ) / 5) with hy
  set M := (N : ℝ) ^ N with hM
  set bad2 : SimpleGraph (Fin N) → Prop := fun H => ¬ SpecBound H (specT N)
  have B0 : 0 < Bf N s d := Bf_pos N s d
  have pt : ∀ H ∈ regs N s, |(Zf H d : ℝ) / Bf N s d - 1|
      ≤ ε / 2 / w + (if bad2 H then M + 1 else 0) := by
    intro H hH
    have X0 : 0 ≤ (Zf H d : ℝ) / Bf N s d := div_nonneg (Nat.cast_nonneg _) B0.le
    have e0 : 0 ≤ ε / 2 / w := by positivity
    have M0 : (0 : ℝ) ≤ if bad2 H then M + 1 else 0 := by
      split_ifs
      · have : 0 ≤ M := by rw [hM]; positivity
        linarith
      · exact le_rfl
    have habs : |(Zf H d : ℝ) / Bf N s d - 1| ≤ (Zf H d : ℝ) / Bf N s d + 1 := by
      rw [abs_le]; constructor <;> linarith
    by_cases hsp : SpecBound H (specT N)
    · have := h1 N n1 s d hsN hNs hNd hd hsd H hH hsp
      linarith
    · have hc := hcr N s d H hH hsN h1d hds hNd
      rw [if_pos (show bad2 H from hsp)]
      linarith
  have hav := avg_mono (U := regs N s) pt
  have hcard : (0 : ℝ) < (regs N s).card := by exact_mod_cast hne'.card_pos
  have p2 : (((regs N s).filter bad2).card : ℝ) / (regs N s).card ≤ Real.exp (-((N : ℝ) * L ^ 2 / 8)) := by
    rw [div_le_iff₀ hcard]; exact h2 N n2 s hsN hNs
  have esum : avg (regs N s) (fun H => ε / 2 / w + (if bad2 H then M + 1 else 0))
      = ε / 2 / w + (M + 1) * ((((regs N s).filter bad2).card : ℝ) / (regs N s).card) := by
    rw [avg_add, avg_const hne', avg_ite]
  rw [esum] at hav
  refine hav.trans ?_
  have y0 : 0 ≤ y := Real.rpow_nonneg N0.le _
  have hyN : y ≤ N := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := (N : ℝ)) (y := 4 / 5) (z := 1) (by linarith) (by norm_num)
    rwa [Real.rpow_one] at h
  have T2 : (M + 1) * ((((regs N s).filter bad2).card : ℝ) / (regs N s).card) ≤ 2 * Real.exp (-(1 / 2) * y) := by
    have M1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ (by linarith)
    have eM : M = Real.exp ((N : ℝ) * L) := by rw [hM, hL, Real.exp_nat_mul, Real.exp_log N0]
    have h := mul_le_mul (show M + 1 ≤ 2 * M by linarith) p2 (by positivity) (by linarith)
    refine h.trans ?_
    rw [eM, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have L16 := S.L16
    have h16 : (N : ℝ) * L * 16 ≤ (N : ℝ) * L * L := mul_le_mul_of_nonneg_left L16 (by positivity)
    have hNL : (N : ℝ) ≤ N * L := le_mul_of_one_le_right N0.le (by linarith)
    have e : (N : ℝ) * L ^ 2 = N * L * L := by ring
    linarith
  have hy1 : 1 ≤ y := by
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hwy : w ≤ y ^ 2 := by
    have h1 : w ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
      have := S.Lsmall
      have := Real.rpow_nonneg N0.le ((1 : ℝ) / 20)
      linarith
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : y ≤ y ^ 2 := le_self_pow₀ hy1 (by norm_num)
    linarith
  have key : 4 * Real.exp (-(1 / 2) * y) ≤ ε / 2 / w := by
    rw [le_div_iff₀ w0]
    have h := mul_le_mul_of_nonneg_left hwy (show 0 ≤ 4 * Real.exp (-(1 / 2) * y) by positivity)
    have e : 4 * Real.exp (-(1 / 2) * y) * y ^ 2 = 4 * (y ^ 2 * Real.exp (-(1 / 2) * y)) := by ring
    linarith
  have e : ε / 2 / w + ε / 2 / w = ε / w := by ring
  have := Real.exp_pos (-(1 / 2) * y)
  linarith

/-! ## Lemma 5.4 -/

theorem hostEntropy_of (himp : ImportedFactorCount) (hcr : CrudeUpper) (htail : SpectralTail) : HostEntropy := by
  intro ω hω ε hε
  obtain ⟨N₁, h1⟩ := himp ω hω (ε / 2) (by positivity)
  obtain ⟨N₂, h2⟩ := htail
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂, eventually_sizes,
    eventually_omega_le hω 1 one_pos, eventually_omega_le hω (ε / 32) (by positivity)]
    with N n1 n2 S hwL hwL'
  intro s d hsN hNs hNd hd hsd Ω _ U π hU hπ hpos
  rw [one_mul] at hwL
  have hw1 := hω.one_le N
  set w := ω N with hw
  have w0 : 0 < w := by linarith
  obtain ⟨h1d, hds, -, -, -⟩ := sizes_host S hw1 hwL hsN hd hsd
  have hN := S.N1
  have N0 : (0 : ℝ) < N := by linarith
  have L16 := S.L16
  set L := Real.log N with hL
  have L0 : 0 < L := by linarith
  set T := (regs N s : Finset (SimpleGraph (Fin N))) with hT
  set K := kl U π (fun _ => (T.card : ℝ)⁻¹) with hK
  have K0 : 0 ≤ K := kl_nonneg hU π T hπ
  set bad2 : SimpleGraph (Fin N) → Prop := fun H => ¬ SpecBound H (specT N)
  have B0 : 0 < Bf N s d := Bf_pos N s d
  have pt : ∀ x ∈ U, Real.log ((Zf (π x) d : ℝ) / Bf N s d)
      ≤ ε / 2 / w + (N * L) * (if bad2 (π x) then (1 : ℝ) else 0) := by
    intro x hx
    have hH := hπ x hx
    have X0 : 0 < (Zf (π x) d : ℝ) / Bf N s d := div_pos (by exact_mod_cast hpos x hx) B0
    have e0 : 0 ≤ ε / 2 / w := by positivity
    have M0 : 0 ≤ (N * L) * (if bad2 (π x) then (1 : ℝ) else 0) :=
      mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    by_cases hsp : SpecBound (π x) (specT N)
    · have h := h1 N n1 s d hsN hNs hNd hd hsd (π x) hH hsp
      have h' := Real.log_le_sub_one_of_pos X0
      have := (le_abs_self _).trans h
      linarith
    · have hc := hcr N s d (π x) hH hsN h1d hds hNd
      have h' := Real.log_le_log X0 hc
      rw [Real.log_pow] at h'
      rw [if_pos (show bad2 (π x) from hsp), mul_one]
      linarith
  have hav := avg_mono (U := U) pt
  rw [avg_add, avg_const hU] at hav
  have esm : ∀ (c : ℝ) (f : Ω → ℝ), avg U (fun x => c * f x) = c * avg U f := fun c f => by
    unfold avg; rw [← mul_sum, mul_div_assoc]
  rw [esm] at hav
  refine hav.trans ?_
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hU
    exact ⟨_, hπ x hx⟩
  have hb : 0 < (N : ℝ) * L ^ 2 / 8 := by positivity
  have q2 := prob_le U hU π T hπ bad2 hb (h2 N n2 s hsN hNs)
  rw [← hK] at q2
  have l2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have l20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have T2 : (N * L) * avg U (fun x => if bad2 (π x) then (1 : ℝ) else 0) ≤ (K + 1) * (8 / L) := by
    refine (mul_le_mul_of_nonneg_left q2 (by positivity)).trans ?_
    have e : (N : ℝ) * L * ((K + Real.log 2) / (N * L ^ 2 / 8)) = (K + Real.log 2) * (8 / L) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have T2' : (K + 1) * (8 / L) ≤ (K + 1) * (ε / 4 / w) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [div_le_div_iff₀ L0 w0]
    linarith
  have e : ε / w * (1 + K) = ε / 2 / w + (K + 1) * (ε / 4 / w) + (K + 1) * (ε / 4 / w) + (ε / w / 2) * K := by ring
  have e1 : 0 ≤ (K + 1) * (ε / 4 / w) := mul_nonneg (by linarith) (by positivity)
  have e0 : 0 ≤ (ε / w / 2) * K := mul_nonneg (by positivity) K0
  linarith

/-! ## Almost complete hosts -/

end

end LargeDegrees
