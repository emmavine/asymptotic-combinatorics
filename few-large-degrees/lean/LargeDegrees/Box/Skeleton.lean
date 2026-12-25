module

public import LargeDegrees.Box.Defs

@[expose] public section

/-!
# `ImportedFactorCount` from the box integral

The steps are named `Prop`s; `imported_of` deduces the imported statement from `LocBox`, `RepBox` and `PropB`, using
`Imported.localised_count` (in `LocBox`), `Imported.Gm_eq` and `Constants.ismzMain_div_Bf`.
`PropB` is in turn to be deduced from `RowBound`, `RestBound`, `CoefBound`, `DiffBound` and the generic `McD`, `Phase`.
-/

namespace LargeDegrees.Box

open MeasureTheory Matrix Finset BoundedDegree LargeDegrees.Spectral LargeDegrees.Constants LargeDegrees.Imported
  ProbabilityTheory
open scoped Real

noncomputable section

open scoped Classical

/-! ### Lemmas of the box -/

/-- Lemma T.4: the rows of `T` (here `κ = 3`, since the spectral norm is at most `√N log N`). -/
def RowBound : Prop := Ev fun N s _ H => ∀ a : Fin N, ∑ b, |Tm H s a b| ≤ 3

/-- Lemma A2: the coefficients `α_a = F_aaa`, `β_a = 3 Σ_{b≠a} F_abb`. -/
def CoefBound : Prop := Ev fun N s d H => ∀ a : Fin N,
  |Fc H s d a a a| ≤ 4 / Real.sqrt (LL s d * s) ∧
  |3 * ∑ b ∈ univ.erase a, Fc H s d a b b| ≤ 4 / Real.sqrt (LL s d * s)

/-- Lemma R: the entries of the tensor which are not all equal are small. -/
def RestBound : Prop := Ev fun N s d H =>
  6 * ∑ a, ∑ b, ∑ c, (if a = b ∧ b = c then (0 : ℝ) else Fc H s d a b c ^ 2) ≤ (N : ℝ) ^ (-(2 / 5) : ℝ)

/-- Lemma D: bounded differences of `V` on the box. -/
def DiffBound : Prop := Ev fun N s d H => ∀ (a : Fin N) (g g' : Fin N → ℝ), g ∈ boxC N → g' ∈ boxC N →
  (∀ b, b ≠ a → g b = g' b) → ‖Vbox H s d g - Vbox H s d g'‖ ≤ 40000 * Msz N ^ 4 / (LL s d * s)

/-! ### The three steps of the assembly -/

/-- Proposition Loc: the integral over the small box of angles is the integral over `B'`. -/
def LocBox : Prop := Ev fun N s d H => Even (N * d) →
  ‖(∫ θ in box0 N ((N : ℝ) ^ (-1 / 2 + 1 / 100 : ℝ)), Fint H ((d : ℝ) / s) θ ∂cubeM N)
      - ∫ θ in Bbox H s d, Fint H ((d : ℝ) / s) θ‖
    ≤ Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 200)) * Gm H (LL s d)

/-- The representation in the box (lemmas W and C). -/
def RepBox : Prop := Ev fun N s d H =>
  ∫ θ in Bbox H s d, Fint H ((d : ℝ) / s) θ = (Gm H (LL s d) : ℂ) * boxInt H s d

/-- Proposition B. -/
def PropB : Prop := Ev fun N s d H => ‖boxInt H s d - (Real.exp (Xi H s d) : ℂ)‖ ≤ (N : ℝ) ^ (-(1 / 5) : ℝ)

/-- The counting theorem with a rate: what the three steps give. -/
def CountRate : Prop := ∀ ω : ℕ → ℝ, SlowFunction ω → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s d : ℕ, s ≤ N - 1 → Even (N * d) →
  (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ (s : ℝ) - d → ∀ H ∈ regs N s, SpecBound H (specT N) →
    |(Zf H d : ℝ) / Bf N s d - 1| ≤ (N : ℝ) ^ (-(1 / 10) : ℝ)

/-! ### Assembly -/

/-- What (H) gives for the sizes. -/
structure Sz (N s d : ℕ) (w : ℝ) : Prop where
  N16 : 16 ≤ N
  d1 : 1 ≤ d
  ds : d < s
  s4 : 4 ≤ s
  w1 : 1 ≤ w

/-- `|Ξ| ≤ 2ω`. -/
def XiBound : Prop := ∀ ω : ℕ → ℝ, SlowFunction ω → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s d : ℕ, s ≤ N - 1 →
  (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ (s : ℝ) - d → ∀ H ∈ regs N s, SpecBound H (specT N) → |Xi H s d| ≤ 3 * ω N

/-- `ismzMain` is twice the Gaussian value times `e^Ξ` divided by the prefactor. -/
lemma main_identity {N s d : ℕ} {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (hN : 0 < N) (hd0 : 0 < d)
    (hds : d < s) (hsp : SpecBound H (specT N)) (hρs : specT N < s) (hρ0 : 0 ≤ specT N) (hpar : Even (N * d))
    (hdet : 0 < (Qm H s).det) :
    ((2 * π) ^ N * ((d : ℝ) / s) ^ (N * d / 2) * (1 - (d : ℝ) / s) ^ (N * (s - d) / 2))⁻¹
        * (2 * (Gm H (LL s d) * Real.exp (Xi H s d))) = ismzMain H s d := by
  set l : ℝ := (d : ℝ) / s with hl
  have s0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have l0 : 0 < l := div_pos (by exact_mod_cast hd0) s0
  have l1 : l < 1 := by rw [hl, div_lt_one s0]; exact_mod_cast hds
  have l1' : 0 < 1 - l := by linarith
  have L0 : 0 < l * (1 - l) := mul_pos l0 l1'
  have hLL : LL s d = l * (1 - l) := rfl
  have hQ : signless H s = Qm H s := rfl
  rw [Gm_eq hH hN hsp hρ0 hρs (hLL ▸ L0), hQ, hLL]
  unfold ismzMain
  rw [← hl]
  set L := l * (1 - l) with hL
  have pi0 := Real.pi_pos
  -- the powers
  have hm : ((N * d / 2 : ℕ) : ℝ) = (N : ℝ) * d / 2 := by
    obtain ⟨k, hk⟩ := hpar
    rw [show N * d / 2 = k by omega]
    have : (N : ℝ) * d = k + k := by exact_mod_cast hk
    linarith
  have hm' : ((N * (s - d) / 2 : ℕ) : ℝ) = (N : ℝ) * s / 2 - (N : ℝ) * d / 2 := by
    have h2 : 2 * (N * d / 2) = N * d := by obtain ⟨k, hk⟩ := hpar; omega
    have h3 := two_card_edges hH
    have h4 : N * d ≤ N * s := Nat.mul_le_mul_left _ hds.le
    have e : N * (s - d) / 2 = H.edgeFinset.card - N * d / 2 := by rw [Nat.mul_sub]; omega
    have h5 : N * d / 2 ≤ H.edgeFinset.card := by omega
    have h6 : (2 : ℝ) * H.edgeFinset.card = N * s := by exact_mod_cast h3
    rw [e, Nat.cast_sub h5, hm]; linarith
  have ls : l * s = d := by rw [hl]; field_simp
  have pref : (l ^ l * (1 - l) ^ (1 - l)) ^ (-((s : ℝ) * N / 2))
      = (l ^ (N * d / 2) * (1 - l) ^ (N * (s - d) / 2))⁻¹ := by
    rw [← Real.rpow_natCast l, ← Real.rpow_natCast (1 - l), hm, hm',
      Real.mul_rpow (Real.rpow_nonneg l0.le _) (Real.rpow_nonneg l1'.le _), ← Real.rpow_mul l0.le,
      ← Real.rpow_mul l1'.le, mul_inv, ← Real.rpow_neg l0.le, ← Real.rpow_neg l1'.le]
    congr 2
    · rw [← ls]; ring
    · rw [← ls]; ring
  have e1 : (2 * π * L) ^ ((N : ℝ) / 2) = Real.sqrt (2 * π * L) ^ N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    ring_nf
  have e2 : (2 * π) ^ N = Real.sqrt (2 * π) ^ N * Real.sqrt (2 * π) ^ N := by
    rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
  have e3 : Real.sqrt (L ^ N * (Qm H s).det) = Real.sqrt L ^ N * Real.sqrt (Qm H s).det := by
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt L0.le]
  have e4 : Real.sqrt (2 * π * L) = Real.sqrt (2 * π) * Real.sqrt L := Real.sqrt_mul (by positivity) _
  rw [pref, e1, e2, e3, e4, mul_pow]
  have a1 : Real.sqrt (2 * π) ^ N ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'
  have a2 : Real.sqrt L ^ N ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 L0).ne'
  have a3 : Real.sqrt (Qm H s).det ≠ 0 := (Real.sqrt_pos.2 hdet).ne'
  have a4 : l ^ (N * d / 2) ≠ 0 := pow_ne_zero _ l0.ne'
  have a5 : (1 - l) ^ (N * (s - d) / 2) ≠ 0 := pow_ne_zero _ l1'.ne'
  field_simp

/-- **The counting theorem from the box integral**, with its rate. -/
theorem rate_of (hloc : LocBox) (hrep : RepBox) (hB : PropB) (hXi : XiBound) : CountRate := by
  intro ω hω
  obtain ⟨N1, h1⟩ := localised_count ω hω (ε := 1 / 100) (by norm_num) (by norm_num)
  obtain ⟨N2, h2⟩ := hloc ω hω
  obtain ⟨N3, h3⟩ := hrep ω hω
  obtain ⟨N4, h4⟩ := hB ω hω
  obtain ⟨N5, h5⟩ := hXi ω hω
  obtain ⟨N6, h6⟩ := ismzMain_div_Bf hω
  have ev : ∀ᶠ N : ℕ in Filter.atTop, 16 ≤ N ∧ ω N ≤ Real.log N ∧ 4 ≤ Real.log N ∧
      Real.log N ≤ (N : ℝ) ^ ((1 : ℝ) / 40) / 4 ∧ 12 * ω N ≤ (N : ℝ) ^ ((1 : ℝ) / 200) ∧
      Real.exp (3 * ω N) ≤ (N : ℝ) ^ ((1 : ℝ) / 40) ∧ 7 ≤ (N : ℝ) ^ ((1 : ℝ) / 40) ∧
      Real.log N ≤ 5 * (N : ℝ) ^ ((1 : ℝ) / 200) := by
    have lg : Filter.Tendsto (fun N : ℕ => Real.log N) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have pw : ∀ p c : ℝ, 0 < p → 0 < c → ∀ᶠ N : ℕ in Filter.atTop, Real.log N ≤ c * (N : ℝ) ^ p := by
      intro p c hp hc
      have h := (isLittleO_log_rpow_atTop hp).bound hc
      filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
        tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N hN h1
      rwa [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hN
    have om : ∀ c : ℝ, 0 < c → ∀ᶠ N : ℕ in Filter.atTop, ω N ≤ c * Real.log N := by
      intro c hc
      filter_upwards [hω.isLittleO.bound hc, lg.eventually_ge_atTop 0] with N h h0
      rwa [Real.norm_of_nonneg (zero_le_one.trans (hω.one_le N)), Real.norm_of_nonneg h0] at h
    filter_upwards [Filter.eventually_ge_atTop 16, om 1 one_pos, om (1 / 120) (by norm_num),
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 7,
      lg.eventually_ge_atTop 4, pw (1 / 40) (1 / 4) (by norm_num) (by norm_num),
      pw (1 / 200) (1 / 10) (by norm_num) (by norm_num),
      pw (1 / 200) 5 (by norm_num) (by norm_num)]
      with N a b c d e f g i
    have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    refine ⟨a, by linarith, e, by linarith, by linarith, ?_, d, i⟩
    · have h' : 3 * ω N ≤ Real.log N * (1 / 40) := by linarith
      refine (Real.exp_le_exp.2 h').trans (le_of_eq ?_)
      rw [Real.rpow_def_of_pos N0]
  obtain ⟨N7, h7⟩ := Filter.eventually_atTop.1 ev
  refine ⟨max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) N7), fun N hN s d hsN hNd hd hsd H hHm hsp => ?_⟩
  simp only [max_le_iff, ge_iff_le] at hN
  obtain ⟨⟨⟨n1, n2⟩, n3, n4⟩, ⟨n5, n6⟩, n7⟩ := hN
  obtain ⟨N16, hwL, L4, hL40, h12, hexp, h7x, h200⟩ := h7 N n7
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have N1r : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have w1 := hω.one_le N
  have w0 : 0 < ω N := by linarith
  have L0 : 0 < Real.log N := by linarith
  have hsd' : (N : ℝ) / ω N ≤ ((s - d : ℕ) : ℝ) ∧ d < s := by
    have p : (0 : ℝ) < N / ω N := div_pos N0 w0
    have : (d : ℝ) < s := by linarith
    have ds : d < s := by exact_mod_cast this
    rw [Nat.cast_sub ds.le]; exact ⟨hsd, ds⟩
  have d0 : 0 < d := by
    have p : (0 : ℝ) < N / ω N := div_pos N0 w0
    have : (0 : ℝ) < d := by linarith
    exact_mod_cast this
  have hds := hsd'.2
  have s0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hH : IsRegular H s := mem_regs.1 hHm
  have ρ0 : 0 ≤ specT N := mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg N1r)
  have ρs : specT N < s := by
    have a : 2 * ((N : ℝ) / Real.log N) ≤ s := by
      have h : (N : ℝ) / Real.log N ≤ N / ω N := div_le_div_of_nonneg_left N0.le w0 hwL
      linarith
    have b : specT N < 2 * ((N : ℝ) / Real.log N) := by
      have hr : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt N0.le
      have r0 : 0 < Real.sqrt N := Real.sqrt_pos.2 N0
      have h1 : Real.log N ^ 2 ≤ Real.sqrt N := by
        have h2 := pow_le_pow_left₀ L0.le hL40 2
        have h3 : ((N : ℝ) ^ ((1 : ℝ) / 40) / 4) ^ 2 ≤ Real.sqrt N := by
          rw [div_pow, ← Real.rpow_mul_natCast N0.le, Real.sqrt_eq_rpow]
          have h4 : (N : ℝ) ^ ((1 : ℝ) / 40 * (2 : ℕ)) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le N1r (by norm_num)
          have := Real.rpow_nonneg N0.le ((1 : ℝ) / 40 * (2 : ℕ))
          linarith
        linarith
      rw [specT, show 2 * ((N : ℝ) / Real.log N) = 2 * N / Real.log N by ring, lt_div_iff₀ L0]
      have := mul_le_mul_of_nonneg_left h1 r0.le
      linarith
    linarith
  -- the determinant
  have hdet : 0 < (Qm H s).det := by
    have deg : ∀ v, H.degree v = s := by
      intro v
      have h := hH v
      rwa [Set.ncard_eq_toFinset_card', ← SimpleGraph.neighborFinset,
        SimpleGraph.card_neighborFinset_eq_degree] at h
    obtain ⟨U, μ, i0, e1, e2, edec, ei, eμ⟩ := exists_diag deg (by omega) hsp ρs
    have hQ : Qm H s = cj U (fun i => s + μ i) := by
      rw [Qm, edec, ← cj_one e2, cj_smul, cj_add]; simp
    rw [hQ, cj_det e1]
    refine prod_pos fun i _ => ?_
    by_cases h : i = i0
    · rw [h, ei]; linarith
    · have := (abs_le.1 (eμ i h)).1; linarith
  -- the count
  obtain ⟨E, hE, hZ⟩ := h1 N n1 s d hd hsd hNd H hHm hsp
  have A := h2 N n2 s d hsN hd hsd H hHm hsp hNd
  have B := h3 N n3 s d hsN hd hsd H hHm hsp
  have C := h4 N n4 s d hsN hd hsd H hHm hsp
  have X := h5 N n5 s d hsN hd hsd H hHm hsp
  have F := h6 N n6 s d hd hsd'.1 hds.le H hHm hsp
  have id := main_identity hH (by omega) d0 hds hsp ρs ρ0 hNd hdet
  have hLam : Lam s d = LL s d := rfl
  rw [hLam] at hE
  set G := Gm H (LL s d) with hG
  set I0 := ∫ θ in box0 N ((N : ℝ) ^ (-1 / 2 + 1 / 100 : ℝ)), Fint H ((d : ℝ) / s) θ ∂cubeM N with hI0
  set P : ℝ := (2 * π) ^ N * ((d : ℝ) / s) ^ (N * d / 2) * (1 - (d : ℝ) / s) ^ (N * (s - d) / 2) with hP
  set X0 := Xi H s d with hX0
  have l0 : 0 < (d : ℝ) / s := div_pos (by exact_mod_cast d0) s0
  have l1' : 0 < 1 - (d : ℝ) / s := by
    have : (d : ℝ) / s < 1 := by rw [div_lt_one s0]; exact_mod_cast hds
    linarith
  have P0 : 0 < P := by
    have := Real.pi_pos
    positivity
  have Fpos : 0 < ismzMain H s d := by
    have : 0 < Gm H (LL s d) := by
      rw [Gm_eq hH (by omega) hsp ρ0 ρs (show 0 < LL s d from mul_pos l0 l1')]
      refine div_pos (pow_pos (Real.sqrt_pos.2 (by positivity)) _) (Real.sqrt_pos.2 ?_)
      exact mul_pos (pow_pos (mul_pos l0 l1') _) hdet
    rw [← id]
    exact mul_pos (inv_pos.2 P0) (mul_pos two_pos (mul_pos this (Real.exp_pos _)))
  have G0 : 0 ≤ G := by rw [hG]; exact integral_nonneg fun _ => (Real.exp_pos _).le
  -- the error
  set err : ℂ := 2 * (I0 - (G : ℂ) * (Real.exp X0 : ℂ)) + E with herr
  have herrn : ‖err‖ ≤ 2 * G * ((N : ℝ) ^ (-(1 / 5) : ℝ) + 2 * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 200))) := by
    have e : I0 - (G : ℂ) * (Real.exp X0 : ℂ)
        = (I0 - ∫ θ in Bbox H s d, Fint H ((d : ℝ) / s) θ) + (G : ℂ) * (boxInt H s d - (Real.exp X0 : ℂ)) := by
      rw [B]; ring
    have a : ‖I0 - (G : ℂ) * (Real.exp X0 : ℂ)‖
        ≤ Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 200)) * G + G * (N : ℝ) ^ (-(1 / 5) : ℝ) := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add A ?_)
      rw [norm_mul, Complex.norm_of_nonneg G0]
      exact mul_le_mul_of_nonneg_left C G0
    have b : ‖E‖ ≤ 2 * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 200)) * G := by
      refine hE.trans (mul_le_mul_of_nonneg_right ?_ G0)
      have h : (N : ℝ) ^ ((1 : ℝ) / 200) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le N1r (by norm_num)
      have := Real.exp_le_exp.2 (neg_le_neg h)
      have := Real.exp_pos (-(N : ℝ) ^ ((1 : ℝ) / 200))
      linarith
    rw [herr]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_ofNat]
    linarith
  have hratio : ((Zf H d : ℝ) / ismzMain H s d - 1 : ℝ) = ‖err‖ / (2 * G * Real.exp X0) ∨
      |(Zf H d : ℝ) / ismzMain H s d - 1| ≤ ‖err‖ / (2 * G * Real.exp X0) := by
    refine Or.inr ?_
    have G1 : 0 < G := by
      rw [hG, Gm_eq hH (by omega) hsp ρ0 ρs (show 0 < LL s d from mul_pos l0 l1')]
      refine div_pos (pow_pos (Real.sqrt_pos.2 (by positivity)) _) (Real.sqrt_pos.2 ?_)
      exact mul_pos (pow_pos (mul_pos l0 l1') _) hdet
    have den : 0 < 2 * G * Real.exp X0 := mul_pos (mul_pos two_pos G1) (Real.exp_pos _)
    have eF : ismzMain H s d = P⁻¹ * (2 * G * Real.exp X0) := by rw [← id]; ring
    have eZ : (Zf H d : ℂ) = ((P⁻¹ : ℝ) : ℂ) * (((2 * G * Real.exp X0 : ℝ) : ℂ) + err) := by
      rw [hZ, Complex.ofReal_inv, herr]
      push_cast
      ring
    have key : (((Zf H d : ℝ) / ismzMain H s d - 1 : ℝ) : ℂ) = err / ((2 * G * Real.exp X0 : ℝ) : ℂ) := by
      have Pc : (P : ℂ) ≠ 0 := by exact_mod_cast P0.ne'
      have dc : ((2 * G * Real.exp X0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast den.ne'
      rw [eF, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, eZ,
        Complex.ofReal_mul (P⁻¹), Complex.ofReal_inv]
      field_simp
      ring
    have h := congrArg norm key
    rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_of_nonneg den.le] at h
    exact h.le
  have hr1 : |(Zf H d : ℝ) / ismzMain H s d - 1| ≤ 3 * (N : ℝ) ^ (-(1 / 8) : ℝ) := by
    have h := hratio
    have h' : |(Zf H d : ℝ) / ismzMain H s d - 1| ≤ ‖err‖ / (2 * G * Real.exp X0) := by
      rcases h with h | h
      · rw [h, abs_of_nonneg (div_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two G0) (Real.exp_pos _).le))]
      · exact h
    refine h'.trans ?_
    have G1 : 0 < G := by
      rw [hG, Gm_eq hH (by omega) hsp ρ0 ρs (show 0 < LL s d from mul_pos l0 l1')]
      refine div_pos (pow_pos (Real.sqrt_pos.2 (by positivity)) _) (Real.sqrt_pos.2 ?_)
      exact mul_pos (pow_pos (mul_pos l0 l1') _) hdet
    have den : 0 < 2 * G * Real.exp X0 := mul_pos (mul_pos two_pos G1) (Real.exp_pos _)
    rw [div_le_iff₀ den]
    refine herrn.trans ?_
    set x := (N : ℝ) ^ ((1 : ℝ) / 40) with hx
    have x0 : 0 < x := Real.rpow_pos_of_pos N0 _
    have a : (N : ℝ) ^ (-(1 / 5) : ℝ) = (x ^ 8)⁻¹ := by
      rw [hx, ← Real.rpow_mul_natCast N0.le, ← Real.rpow_neg N0.le]; norm_num
    have b : (N : ℝ) ^ (-(1 / 8) : ℝ) = (x ^ 5)⁻¹ := by
      rw [hx, ← Real.rpow_mul_natCast N0.le, ← Real.rpow_neg N0.le]; norm_num
    have c : Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 200)) ≤ (x ^ 8)⁻¹ := by
      have h1 : x ^ 8 = Real.exp (Real.log N / 5) := by
        rw [hx, ← Real.rpow_mul_natCast N0.le, Real.rpow_def_of_pos N0]; congr 1; push_cast; ring
      rw [h1, ← Real.exp_neg]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      linarith
    have d1 : (x : ℝ) ^ 3 ≥ Real.exp (-X0) := by
      have h1 : Real.exp (-X0) ≤ Real.exp (3 * ω N) := by
        refine Real.exp_le_exp.2 ?_
        have := (abs_le.1 X).1; linarith
      have h2 : x ≤ x ^ 3 := le_self_pow₀ (Real.one_le_rpow N1r (by norm_num)) (by norm_num)
      exact (h1.trans hexp).trans h2
    have eX : 1 ≤ x ^ 3 * Real.exp X0 := by
      have h := mul_le_mul_of_nonneg_right d1 (Real.exp_pos X0).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    rw [a, b]
    have k : (x ^ 8)⁻¹ ≤ (x ^ 5)⁻¹ * Real.exp X0 := by
      have e : (x ^ 8)⁻¹ = (x ^ 5)⁻¹ * (x ^ 3)⁻¹ := by rw [← mul_inv, ← pow_add]
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_le_iff_one_le_mul₀ (pow_pos x0 3), mul_comm]; exact eX
    have h := mul_le_mul_of_nonneg_left (show (x ^ 8)⁻¹ + 2 * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 200))
      ≤ 3 * ((x ^ 5)⁻¹ * Real.exp X0) by linarith) (show 0 ≤ 2 * G by linarith)
    refine h.trans (le_of_eq ?_)
    ring
  -- conclusion
  set q := (Zf H d : ℝ) / ismzMain H s d with hq
  set t := ismzMain H s d / Bf N s d with ht
  have eprod : (Zf H d : ℝ) / Bf N s d = q * t := by
    rw [hq, ht]; field_simp
  have tb : |t - 1| ≤ (N : ℝ) ^ (-(1 / 8) : ℝ) :=
    F.trans (Real.rpow_le_rpow_of_exponent_le N1r (by norm_num))
  set z := (N : ℝ) ^ (-(1 / 8) : ℝ) with hz
  have z0 : 0 ≤ z := Real.rpow_nonneg N0.le _
  have z1 : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos N1r (by norm_num)
  have fin : |q * t - 1| ≤ 7 * z := by
    have e : q * t - 1 = (q - 1) * t + (t - 1) := by ring
    have tabs : |t| ≤ 2 := by
      have := abs_le.1 tb
      rw [abs_le]; constructor <;> linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hr1 tabs (abs_nonneg _) (by positivity)
    linarith
  rw [eprod]
  refine fin.trans ?_
  have e : (N : ℝ) ^ (-(1 / 10) : ℝ) = z * (N : ℝ) ^ ((1 : ℝ) / 40) := by
    rw [hz, ← Real.rpow_add N0]; norm_num
  rw [e, mul_comm]
  exact mul_le_mul_of_nonneg_left h7x z0

/-- **The imported theorem from the box integral.** -/
theorem imported_of (hloc : LocBox) (hrep : RepBox) (hB : PropB) (hXi : XiBound) : ImportedFactorCount := by
  intro ω hω ε hε
  obtain ⟨N1, h1⟩ := rate_of hloc hrep hB hXi ω hω
  have ev : ∀ᶠ N : ℕ in Filter.atTop, ω N * (N : ℝ) ^ (-(1 / 10) : ℝ) ≤ ε := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).bound hε
    have om : ∀ᶠ N : ℕ in Filter.atTop, ω N ≤ Real.log N := by
      filter_upwards [hω.isLittleO.bound one_pos,
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 0] with N h h0
      rwa [one_mul, Real.norm_of_nonneg (zero_le_one.trans (hω.one_le N)),
        Real.norm_of_nonneg (show 0 ≤ Real.log N from h0)] at h
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, om, Filter.eventually_ge_atTop 1] with N h1 h2 h3
    have N0 : (0 : ℝ) < N := by exact_mod_cast h3
    have L0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast h3)
    rw [Real.norm_of_nonneg L0, Real.norm_of_nonneg (Real.rpow_nonneg N0.le _)] at h1
    have h4 := mul_le_mul_of_nonneg_right (h2.trans h1) (Real.rpow_nonneg N0.le (-(1 / 10) : ℝ))
    rwa [mul_assoc, ← Real.rpow_add N0, add_neg_cancel, Real.rpow_zero, mul_one] at h4
  obtain ⟨N2, h2⟩ := Filter.eventually_atTop.1 ev
  refine ⟨max N1 N2, fun N hN s d hsN _ hNd hd hsd H hHm hsp => ?_⟩
  refine (h1 N (le_trans (le_max_left _ _) hN) s d hsN hNd hd hsd H hHm hsp).trans ?_
  rw [le_div_iff₀ (lt_of_lt_of_le one_pos (hω.one_le N)), mul_comm]
  exact h2 N (le_trans (le_max_right _ _) hN)

end

end LargeDegrees.Box
