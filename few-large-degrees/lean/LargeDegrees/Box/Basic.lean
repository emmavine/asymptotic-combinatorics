module

public import LargeDegrees.Box.Skeleton

@[expose] public section

/-!
# Sizes, the functional calculus of the host, lemmas T and A2
-/

namespace LargeDegrees.Box

open MeasureTheory Matrix Finset BoundedDegree LargeDegrees.Spectral LargeDegrees.Constants LargeDegrees.Imported
  ProbabilityTheory Filter
open scoped Real

noncomputable section

open scoped Classical

variable {N s d : ℕ}

/-! ### Sizes -/

/-- What (H) gives (using only `ω ≤ log N`). -/
structure Sizes (N s d : ℕ) : Prop where
  N16 : 16 ≤ N
  L4 : 4 ≤ Real.log N
  Lp : 100 * Real.log N ≤ (N : ℝ) ^ ((1 : ℝ) / 1000)
  d1 : 1 ≤ d
  ds : d < s
  sN : s ≤ N
  sL : 2 * ((N : ℝ) / Real.log N) ≤ s
  Ls : (N : ℝ) / (2 * Real.log N) ≤ LL s d * s

lemma lam_min {a b M : ℝ} (ha : M ≤ a) (hb : M ≤ b) (a0 : 0 < a) (b0 : 0 < b) : M / 2 ≤ a * b / (a + b) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total a b with h | h
  · have := mul_le_mul_of_nonneg_right ha (show 0 ≤ (a + b) / 2 by linarith)
    have := mul_le_mul_of_nonneg_left (show (a + b) / 2 ≤ b by linarith) a0.le
    linarith
  · have := mul_le_mul_of_nonneg_right hb (show 0 ≤ (a + b) / 2 by linarith)
    have := mul_le_mul_of_nonneg_left (show (a + b) / 2 ≤ a by linarith) b0.le
    linarith

lemma eventually_sizes {ω : ℕ → ℝ} (hω : SlowFunction ω) :
    ∀ᶠ N : ℕ in atTop, ∀ s d : ℕ, s ≤ N - 1 → (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ (s : ℝ) - d →
      Sizes N s d ∧ ω N ≤ Real.log N := by
  have lg : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have pw : ∀ᶠ N : ℕ in atTop, Real.log N ≤ 1 / 100 * (N : ℝ) ^ ((1 : ℝ) / 1000) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).bound
      (show (0 : ℝ) < 1 / 100 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with N hN h1
    rwa [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hN
  have om : ∀ᶠ N : ℕ in atTop, ω N ≤ Real.log N := by
    filter_upwards [hω.isLittleO.bound one_pos, lg.eventually_ge_atTop 0] with N h h0
    rwa [one_mul, Real.norm_of_nonneg (zero_le_one.trans (hω.one_le N)), Real.norm_of_nonneg h0] at h
  filter_upwards [eventually_ge_atTop 16, lg.eventually_ge_atTop 4, pw, om] with N a b c e
  intro s d hsN hd hsd
  refine ⟨?_, e⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have w0 : 0 < ω N := lt_of_lt_of_le one_pos (hω.one_le N)
  have L0 : 0 < Real.log N := by linarith
  have NL : (0 : ℝ) < N / Real.log N := div_pos N0 L0
  have le : (N : ℝ) / Real.log N ≤ N / ω N := div_le_div_of_nonneg_left N0.le w0 e
  have hdL := le.trans hd
  have hbL := le.trans hsd
  have d0 : (0 : ℝ) < d := lt_of_lt_of_le NL hdL
  have b0 : (0 : ℝ) < (s : ℝ) - d := lt_of_lt_of_le NL hbL
  have d1 : 1 ≤ d := by
    have : 0 < d := by exact_mod_cast d0
    omega
  have ds : d < s := by
    have : (d : ℝ) < s := by linarith
    exact_mod_cast this
  have s0 : (0 : ℝ) < s := by linarith
  refine ⟨a, b, by linarith, d1, ds, le_trans hsN (Nat.sub_le _ _), by linarith, ?_⟩
  have h := lam_min hdL hbL d0 b0
  have e1 : (d : ℝ) + ((s : ℝ) - d) = s := by ring
  have e2 : LL s d * s = d * ((s : ℝ) - d) / s := by unfold LL; field_simp
  rw [e1] at h
  rw [e2, show (N : ℝ) / (2 * Real.log N) = N / Real.log N / 2 by ring]
  exact h

lemma Ev_of {P : ∀ N : ℕ, ℕ → ℕ → SimpleGraph (Fin N) → Prop}
    (h : ∀ᶠ N : ℕ in atTop, ∀ s d : ℕ, Sizes N s d → ∀ H ∈ regs N s, SpecBound H (specT N) → P N s d H) :
    Ev P := by
  intro ω hω
  refine eventually_atTop.1 ?_
  filter_upwards [h, eventually_sizes hω] with N h1 h2
  intro s d hsN hd hsd H hH hsp
  exact h1 s d (h2 s d hsN hd hsd).1 H hH hsp

/-- The sizes in numbers. -/
structure Num (N s d : ℕ) : Prop where
  N0 : (0 : ℝ) < N
  N1 : (1 : ℝ) ≤ N
  s0 : (0 : ℝ) < s
  s1000 : (1000 : ℝ) ≤ s
  l0 : 0 < (d : ℝ) / s
  l1 : (d : ℝ) / s < 1
  L0 : 0 < LL s d
  L4 : LL s d ≤ 1 / 4
  Ls0 : 0 < LL s d * s
  Lsbig : Real.sqrt N ≤ LL s d * s
  rho0 : 0 ≤ specT N
  rho8 : specT N ≤ s / 8
  row : Real.sqrt N * (specT N / s) ^ 2 ≤ 1 / 2

lemma Sizes.num (S : Sizes N s d) : Num N s d := by
  have N16 : (16 : ℝ) ≤ N := by exact_mod_cast S.N16
  have N0 : (0 : ℝ) < N := by linarith
  have N1 : (1 : ℝ) ≤ N := by linarith
  set L := Real.log N with hL
  have L4 : 4 ≤ L := S.L4
  have L0 : 0 < L := by linarith
  have ds : (d : ℝ) < s := by exact_mod_cast S.ds
  have d0 : (0 : ℝ) < d := by exact_mod_cast S.d1
  have s0 : (0 : ℝ) < s := by linarith
  -- powers of the logarithm
  have pw : ∀ k : ℕ, k ≤ 100 → (100 * L) ^ k ≤ (N : ℝ) ^ ((k : ℝ) / 1000) := by
    intro k _
    have h := pow_le_pow_left₀ (by positivity) S.Lp k
    rwa [← Real.rpow_mul_natCast N0.le, one_div_mul_eq_div] at h
  have hr : Real.sqrt N = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have r0 : 0 < Real.sqrt N := Real.sqrt_pos.2 N0
  have rr : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt N0.le
  have L5 : (100 * L) ^ 5 ≤ Real.sqrt N := by
    refine (pw 5 (by norm_num)).trans ?_
    rw [hr]
    exact Real.rpow_le_rpow_of_exponent_le N1 (by norm_num)
  have big : 10000000 * L ^ 4 ≤ Real.sqrt N := by
    refine le_trans ?_ L5
    have h1 : (10000000 : ℝ) ≤ 100 ^ 5 * L := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 (pow_nonneg L0.le 4)
    calc 10000000 * L ^ 4 ≤ 100 ^ 5 * L * L ^ 4 := this
      _ = (100 * L) ^ 5 := by ring
  have L14 : L ≤ L ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have L24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have sL' : 2 * N ≤ s * L := by
    have h := S.sL
    rw [← hL, ← mul_div_assoc, div_le_iff₀ L0] at h
    exact h
  have rs : Real.sqrt N * (10000000 * L ^ 4) ≤ N := by
    have := mul_le_mul_of_nonneg_left big r0.le
    rwa [rr] at this
  have s1000 : (1000 : ℝ) ≤ s := by
    have h1 : 1000 * L ≤ N := by
      have h2 : 1 * (1000 * L) ≤ Real.sqrt N * (10000000 * L ^ 4) :=
        mul_le_mul (Real.one_le_sqrt.2 N1) (by linarith) (by positivity) r0.le
      linarith
    have : 1000 * L ≤ s * L := by linarith
    exact le_of_mul_le_mul_right this L0
  have l0 : 0 < (d : ℝ) / s := div_pos d0 s0
  have l1 : (d : ℝ) / s < 1 := by rw [div_lt_one s0]; exact ds
  have LL0 : 0 < LL s d := mul_pos l0 (by linarith)
  have rho0 : 0 ≤ specT N := mul_nonneg r0.le L0.le
  have ratio : specT N / s ≤ L ^ 2 / (2 * Real.sqrt N) := by
    rw [div_le_div_iff₀ s0 (by positivity), specT, ← hL]
    have h := mul_le_mul_of_nonneg_left sL' L0.le
    have e : Real.sqrt N * L * (2 * Real.sqrt N) = L * (2 * N) := by
      rw [show Real.sqrt N * L * (2 * Real.sqrt N) = 2 * L * (Real.sqrt N * Real.sqrt N) by ring, rr]; ring
    have e' : L * (s * L) = L ^ 2 * s := by ring
    linarith
  have ratio0 : 0 ≤ specT N / s := div_nonneg rho0 s0.le
  refine ⟨N0, N1, s0, s1000, l0, l1, LL0, ?_, mul_pos LL0 s0, ?_, rho0, ?_, ?_⟩
  · unfold LL; nlinarith [sq_nonneg ((d : ℝ) / s - 1 / 2)]
  · refine le_trans ?_ S.Ls
    rw [← hL, le_div_iff₀ (by positivity)]
    have : Real.sqrt N * (2 * L) ≤ Real.sqrt N * (10000000 * L ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith) r0.le
    linarith
  · have h : specT N / s ≤ 1 / 8 := by
      refine ratio.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [pow_nonneg L0.le 4]
    rw [div_le_iff₀ s0] at h; linarith
  · have h := pow_le_pow_left₀ ratio0 ratio 2
    refine (mul_le_mul_of_nonneg_left h r0.le).trans ?_
    have e : Real.sqrt N * (L ^ 2 / (2 * Real.sqrt N)) ^ 2 = L ^ 4 / (4 * Real.sqrt N) := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith [pow_nonneg L0.le 4]

/-! ### The functional calculus -/

/-- Two diagonalisations of the same matrix give the same functions of it. -/
lemma cj_fun {n : Type*} [Fintype n] [DecidableEq n] {U V : Matrix n n ℝ} {μ ν : n → ℝ} (hU : Uᵀ * U = 1)
    (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) (h : cj U μ = cj V ν) (f : ℝ → ℝ) :
    cj U (fun i => f (μ i)) = cj V (fun i => f (ν i)) := by
  set W := Vᵀ * U with hW
  have key : W * diagonal μ = diagonal ν * W := by
    have h1 := congrArg (fun M => Vᵀ * M * U) h
    simp only [cj] at h1
    rw [show Vᵀ * (U * diagonal μ * Uᵀ) * U = W * diagonal μ * (Uᵀ * U) by simp only [hW, Matrix.mul_assoc],
      show Vᵀ * (V * diagonal ν * Vᵀ) * U = (Vᵀ * V) * diagonal ν * W by simp only [hW, Matrix.mul_assoc],
      hU, hV, Matrix.mul_one, Matrix.one_mul] at h1
    exact h1
  have key' : W * diagonal (fun i => f (μ i)) = diagonal (fun i => f (ν i)) * W := by
    ext i j
    have h1 := Matrix.ext_iff.2 key i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : W i j = 0
    · rw [h0]; ring
    have : μ j = ν i := by
      have : W i j * (μ j - ν i) = 0 := by linear_combination h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)
    rw [this]; ring
  have VW : V * W = U := by rw [hW, ← Matrix.mul_assoc, hV', Matrix.one_mul]
  have WU : W * Uᵀ = Vᵀ := by rw [hW, Matrix.mul_assoc, hU', Matrix.mul_one]
  calc cj U (fun i => f (μ i)) = V * (W * diagonal (fun i => f (μ i))) * Uᵀ := by
        rw [cj, ← Matrix.mul_assoc V, VW]
    _ = V * diagonal (fun i => f (ν i)) * (W * Uᵀ) := by rw [key']; simp only [Matrix.mul_assoc]
    _ = cj V (fun i => f (ν i)) := by rw [WU, cj]

lemma UH_spec (H : SimpleGraph (Fin N)) :
    (UH H)ᵀ * UH H = 1 ∧ UH H * (UH H)ᵀ = 1 ∧ H.adjMatrix ℝ = cj (UH H) (muH H) := by
  have h1 : (UH H)ᵀ * UH H = 1 := by
    have h := Unitary.coe_star_mul_self (isHerm H).eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  refine ⟨h1, mul_eq_one_comm.1 h1, ?_⟩
  have h := (isHerm H).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  simpa only [cj, RCLike.ofReal_real_eq_id, Function.id_comp, UH, muH] using h

/-- The diagonalisation with its eigenvalue bounds, and `T`, `T⁻¹` in it. -/
structure Diag (H : SimpleGraph (Fin N)) (s : ℕ) where
  U : Matrix (Fin N) (Fin N) ℝ
  μ : Fin N → ℝ
  i0 : Fin N
  h1 : Uᵀ * U = 1
  h2 : U * Uᵀ = 1
  hA : H.adjMatrix ℝ = cj U μ
  top : μ i0 = s
  rest : ∀ i, i ≠ i0 → |μ i| ≤ specT N
  hT : Tm H s = cj U (fun i => (Real.sqrt (1 + μ i / s))⁻¹)
  hTi : Ti H s = cj U (fun i => Real.sqrt (1 + μ i / s))

lemma degree_of {H : SimpleGraph (Fin N)} (hH : H ∈ regs N s) : ∀ v, H.degree v = s := by
  intro v
  have h := mem_regs.1 hH v
  rwa [Set.ncard_eq_toFinset_card', ← SimpleGraph.neighborFinset,
    SimpleGraph.card_neighborFinset_eq_degree] at h

lemma exists_Diag (S : Sizes N s d) {H : SimpleGraph (Fin N)} (hH : H ∈ regs N s)
    (hsp : SpecBound H (specT N)) : Nonempty (Diag H s) := by
  have n := S.num
  have hρs : specT N < s := by linarith [n.rho8, n.s0]
  have hN : 0 < N := by have := S.N16; omega
  obtain ⟨U, μ, i0, h1, h2, hA, top, rest⟩ := exists_diag (degree_of hH) hN hsp hρs
  obtain ⟨a, b, c⟩ := UH_spec H
  have e : cj (UH H) (muH H) = cj U μ := c.symm.trans hA
  exact ⟨⟨U, μ, i0, h1, h2, hA, top, rest, cj_fun a b h1 h2 e (fun x => (Real.sqrt (1 + x / s))⁻¹),
    cj_fun a b h1 h2 e (fun x => Real.sqrt (1 + x / s))⟩⟩

variable {H : SimpleGraph (Fin N)}

lemma Diag.ratio (D : Diag H s) (n : Num N s d) (i : Fin N) (hi : i ≠ D.i0) : |D.μ i / s| ≤ 1 / 8 := by
  rw [abs_div, abs_of_pos n.s0, div_le_iff₀ n.s0]
  linarith [D.rest i hi, n.rho8]

lemma Diag.pos (D : Diag H s) (n : Num N s d) (i : Fin N) : 7 / 8 ≤ 1 + D.μ i / s := by
  by_cases h : i = D.i0
  · rw [h, D.top, div_self n.s0.ne']; norm_num
  · have := (abs_le.1 (D.ratio n i h)).1; linarith

lemma Tm_symm (H : SimpleGraph (Fin N)) (s : ℕ) : (Tm H s)ᵀ = Tm H s := cj_transpose _

lemma Diag.TTi (D : Diag H s) (n : Num N s d) : Tm H s * Ti H s = 1 ∧ Ti H s * Tm H s = 1 := by
  have nz : ∀ i, Real.sqrt (1 + D.μ i / s) ≠ 0 := fun i =>
    (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (D.pos n i))).ne'
  constructor <;> rw [D.hT, D.hTi, cj_mul D.h1, ← cj_one D.h2] <;> congr 1 <;> funext i <;> field_simp [nz i]

lemma Diag.TQT (D : Diag H s) (n : Num N s d) : Tm H s * Qm H s * Tm H s = (s : ℝ) • 1 := by
  have hQ : Qm H s = cj D.U (fun i => s + D.μ i) := by
    rw [Qm, D.hA, ← cj_one D.h2, cj_smul, cj_add]; simp
  rw [D.hT, hQ, cj_mul D.h1, cj_mul D.h1, ← cj_one D.h2, cj_smul]
  congr 1; funext i
  have p : 0 < 1 + D.μ i / s := lt_of_lt_of_le (by norm_num) (D.pos n i)
  have s0 := n.s0.ne'
  have e : (s : ℝ) + D.μ i = s * (Real.sqrt (1 + D.μ i / s) * Real.sqrt (1 + D.μ i / s)) := by
    rw [Real.mul_self_sqrt p.le]; field_simp
  have r := (Real.sqrt_pos.2 p).ne'
  generalize Real.sqrt (1 + D.μ i / s) = y at e r ⊢
  rw [e]; field_simp

/-! ### Lemma T.4 -/

lemma f_expand {x : ℝ} (hx : |x| ≤ 1 / 8) : |(Real.sqrt (1 + x))⁻¹ - (1 - x / 2)| ≤ x ^ 2 := by
  obtain ⟨a, b⟩ := abs_le.1 hx
  have p : 0 < 1 + x := by linarith
  set y := Real.sqrt (1 + x) with hy
  have y0 : 0 < y := Real.sqrt_pos.2 p
  have yy : y * y = 1 + x := Real.mul_self_sqrt p.le
  have y1 : 4 / 5 ≤ y := by
    rw [hy]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have ex : x = y * y - 1 := by linarith
  have key : y⁻¹ - (1 - x / 2) = x ^ 2 * ((y + 2) / (2 * y * (y + 1) ^ 2)) := by
    rw [ex]; field_simp; ring
  have q : (y + 2) / (2 * y * (y + 1) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : (9 / 5 : ℝ) ^ 2 ≤ (y + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * y by positivity)
    norm_num at h2
    linarith
  have q0 : 0 ≤ (y + 2) / (2 * y * (y + 1) ^ 2) := by positivity
  rw [key, abs_of_nonneg (mul_nonneg (sq_nonneg _) q0)]
  exact (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans_eq (mul_one _)

lemma cj_apply {U : Matrix (Fin N) (Fin N) ℝ} (f : Fin N → ℝ) (a b : Fin N) :
    cj U f a b = ∑ i, U a i * f i * U b i := by
  rw [cj, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]

lemma Diag.row_sq (D : Diag H s) (a : Fin N) : ∑ i, D.U a i ^ 2 = 1 := by
  have h := Matrix.ext_iff.2 D.h2 a a
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]; exact sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, pow_two]

/-- The row of a function of `A` has square norm at most the square of the sup of the function. -/
lemma Diag.cj_row (D : Diag H s) (f : Fin N → ℝ) {c : ℝ} (hf : ∀ i, f i ^ 2 ≤ c) (a : Fin N) :
    ∑ b, cj D.U f a b ^ 2 ≤ c := by
  have h : cj D.U f * (cj D.U f)ᵀ = cj D.U (fun i => f i * f i) := by rw [cj_transpose, cj_mul D.h1]
  have e : ∑ b, cj D.U f a b ^ 2 = cj D.U (fun i => f i * f i) a a := by
    rw [← h, Matrix.mul_apply]; exact sum_congr rfl fun b _ => by rw [Matrix.transpose_apply, pow_two]
  rw [e, cj_apply]
  have : ∀ i, D.U a i * (f i * f i) * D.U a i ≤ c * D.U a i ^ 2 := fun i => by
    have := mul_le_mul_of_nonneg_right (hf i) (sq_nonneg (D.U a i))
    linear_combination this
  refine (sum_le_sum fun i _ => this i).trans ?_
  rw [← mul_sum, D.row_sq, mul_one]

/-- The top eigenvector is constant: `Π = J/N`. -/
lemma Diag.proj (D : Diag H s) (hH : H ∈ regs N s) (n : Num N s d) (a b : Fin N) :
    cj D.U (fun i => if i = D.i0 then 1 else 0) a b = 1 / N := by
  have deg := degree_of hH
  have N0 := n.N0
  have hN : 0 < N := by exact_mod_cast N0
  -- the constant vector is in the eigenspace of `s` only
  have h1 : H.adjMatrix ℝ *ᵥ 1 = (s : ℝ) • 1 := adj_one deg
  have h2 : ∀ i, i ≠ D.i0 → ∑ v, D.U v i = 0 := by
    intro i hi
    have h := sum_adj deg (fun v => D.U v i)
    have e : H.adjMatrix ℝ *ᵥ (fun v => D.U v i) = D.μ i • fun v => D.U v i := by
      have h3 : H.adjMatrix ℝ * D.U = D.U * diagonal D.μ := by
        rw [D.hA, cj, Matrix.mul_assoc, D.h1, Matrix.mul_one]
      funext v
      have h4 := Matrix.ext_iff.2 h3 v i
      rw [Matrix.mul_diagonal] at h4
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact h4
    rw [e] at h
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h
    have ne : D.μ i ≠ s := by
      intro h0
      have := D.rest i hi
      rw [h0, abs_of_pos n.s0] at this
      linarith [n.rho8, n.s0]
    have : (D.μ i - s) * ∑ v, D.U v i = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)
  -- so the constant vector is a multiple of the top eigenvector
  have col : ∀ v, 1 = D.U v D.i0 * ∑ u, D.U u D.i0 := by
    intro v
    have h : ∑ u, (D.U * D.Uᵀ) v u = 1 := by
      rw [D.h2]; simp [Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [sum_comm] at h
    simp only [← mul_sum] at h
    rw [sum_eq_single D.i0 (fun i _ hi => by rw [h2 i hi, mul_zero]) (fun h => (h (mem_univ _)).elim)] at h
    exact h.symm
  set c := ∑ u, D.U u D.i0 with hc
  have c0 : c ≠ 0 := fun h => by
    have := col ⟨0, hN⟩
    rw [h, mul_zero] at this
    exact one_ne_zero this
  have val : ∀ v, D.U v D.i0 = c⁻¹ := fun v => eq_inv_of_mul_eq_one_left (col v).symm
  have c2 : c * c = N := by
    have : c = (N : ℝ) * c⁻¹ := by
      conv_lhs => rw [hc]
      rw [sum_congr rfl fun v _ => val v, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    conv_lhs => arg 1; rw [this]
    rw [mul_assoc, inv_mul_cancel₀ c0, mul_one]
  rw [cj_apply, sum_eq_single D.i0 (fun i _ hi => by rw [if_neg hi, mul_zero, zero_mul])
    (fun h => (h (mem_univ _)).elim), if_pos rfl, mul_one, val, val, ← mul_inv, c2, one_div]

theorem rowBound : RowBound := by
  refine Ev_of (Eventually.of_forall fun N s d S H hH hsp a => ?_)
  have n := S.num
  obtain ⟨D⟩ := exists_Diag S hH hsp
  have s0 := n.s0
  have N0 := n.N0
  set κ : ℝ := (Real.sqrt 2)⁻¹ - 1 with hκ
  set g : Fin N → ℝ := fun i => if i = D.i0 then 0 else (Real.sqrt (1 + D.μ i / s))⁻¹ - (1 - D.μ i / s / 2) with hg
  set δ : Fin N → ℝ := fun i => if i = D.i0 then 1 else 0 with hδ
  have decomp : Tm H s = 1 - (1 / (2 * (s : ℝ))) • (H.adjMatrix ℝ - (s : ℝ) • cj D.U δ) + κ • cj D.U δ + cj D.U g := by
    have eA : H.adjMatrix ℝ - (s : ℝ) • cj D.U δ = cj D.U (fun i => D.μ i + (-1) * ((s : ℝ) * δ i)) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ ((s : ℝ) • cj D.U δ), cj_smul, cj_smul]
      conv_lhs => arg 1; rw [D.hA]
      rw [cj_add]
    have e1 : (1 : Matrix (Fin N) (Fin N) ℝ) = cj D.U (fun _ => 1) := (cj_one D.h2).symm
    rw [eA, D.hT, e1, sub_eq_add_neg, ← neg_one_smul ℝ ((1 / (2 * (s : ℝ))) • _), cj_smul, cj_smul, cj_add,
      cj_smul, cj_add, cj_add]
    congr 1
    funext i
    by_cases hi : i = D.i0
    · simp only [hδ, hg, if_pos hi, hi, D.top, div_self s0.ne', hκ]
      norm_num
    · simp only [hδ, hg, if_neg hi]
      field_simp
      ring
  have P : ∀ b, cj D.U δ a b = 1 / N := fun b => D.proj hH n a b
  have κb : |κ| ≤ 3 / 10 := by
    have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have r0 : 0 < Real.sqrt 2 := by positivity
    have lo : 7 / 5 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hi : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have e : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      rw [eq_div_iff two_ne_zero, inv_mul_eq_iff_eq_mul₀ r0.ne', r2]
    rw [hκ, e, abs_le]; constructor <;> linarith
  have gb : ∀ i, g i ^ 2 ≤ ((specT N / s) ^ 2) ^ 2 := by
    intro i
    by_cases hi : i = D.i0
    · simp only [hg, if_pos hi]
      rw [zero_pow two_ne_zero]; positivity
    · simp only [hg, if_neg hi]
      have h1 := f_expand (D.ratio n i hi)
      have h2 : (D.μ i / s) ^ 2 ≤ (specT N / s) ^ 2 := by
        rw [← sq_abs, abs_div, abs_of_pos s0]
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (D.rest i hi) s0.le) 2
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
      rwa [sq_abs] at h3
  have E2 : ∑ b, |cj D.U g a b| ≤ 1 / 2 := by
    have h1 := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1 : ℝ)) (fun b => |cj D.U g a b|)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (D.cj_row g gb a) N0.le)
    refine le_trans ?_ n.row
    refine le_of_sq_le_sq (h2.trans (le_of_eq ?_)) (by positivity)
    rw [mul_pow, Real.sq_sqrt N0.le]
  have each : ∀ b, |Tm H s a b| ≤ (if a = b then 1 else 0)
      + (1 / (2 * s) * (H.adjMatrix ℝ a b + s / N) + 3 / 10 / N) + |cj D.U g a b| := by
    intro b
    rw [decomp]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, P, Matrix.one_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    have A0 : 0 ≤ H.adjMatrix ℝ a b := by
      rw [SimpleGraph.adjMatrix_apply]; split <;> norm_num
    have t1 : |(if a = b then (1 : ℝ) else 0) - 1 / (2 * s) * (H.adjMatrix ℝ a b - s * (1 / N))|
        ≤ (if a = b then (1 : ℝ) else 0) + 1 / (2 * s) * (H.adjMatrix ℝ a b + s / N) := by
      refine (abs_sub _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · split <;> simp
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (2 * s) by positivity)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (le_of_eq ?_)) (by positivity)
      rw [abs_of_nonneg A0, abs_of_nonneg (by positivity), mul_one_div]
    have t2 : |κ * (1 / N)| ≤ 3 / 10 / N := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / N by positivity), mul_one_div]
      exact div_le_div_of_nonneg_right κb N0.le
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
    ring
  refine (sum_le_sum fun b _ => each b).trans ?_
  have sA : ∑ b, H.adjMatrix ℝ a b = s := by
    have h := congrFun (adj_one (degree_of hH)) a
    simpa [Matrix.mulVec, dotProduct] using h
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq univ a, if_pos (mem_univ _), ← mul_sum,
    sum_add_distrib, sA, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have e : 1 / (2 * (s : ℝ)) * (s + N * (s / N)) = 1 := by field_simp; ring
  have e' : (N : ℝ) * (3 / 10 / N) = 3 / 10 := by field_simp
  rw [e, e']
  linarith

/-! ### The rows `ℓ_e` and lemma A2 -/

lemma inc_dot {e : Sym2 (Fin N)} (he : e ∈ H.edgeSet) (x : Fin N → ℝ) :
    (fun v => inc H v e) ⬝ᵥ x = esum x e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := (H.mem_edgeSet.1 he).ne
    have h : ∀ v, inc H v s(a, b) = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      intro v
      rw [inc01]
      have : s(a, b) ∈ H.incidenceSet v ↔ v = a ∨ v = b := by
        refine ⟨fun h => Sym2.mem_iff.1 h.2, fun h => ⟨he, Sym2.mem_iff.2 h⟩⟩
      simp only [this]
      by_cases h1 : v = a
      · subst h1; simp [hab]
      · by_cases h2 : v = b
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp only [dotProduct, h, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
      esum_mk]

lemma ell_apply (e : Sym2 (Fin N)) (a : Fin N) :
    ell H s d e a = (Real.sqrt (LL s d * s))⁻¹ * ∑ v, Tm H s a v * inc H v e := rfl

/-- `|ℓ_e|² ≤ 2.3 / (Λs)`. -/
lemma ell_sq (D : Diag H s) (n : Num N s d) {e : Sym2 (Fin N)} (he : e ∈ H.edgeSet) :
    ∑ a, ell H s d e a ^ 2 ≤ 23 / 10 / (LL s d * s) := by
  set b : Fin N → ℝ := fun v => inc H v e with hb
  set f : Fin N → ℝ := fun i => (Real.sqrt (1 + D.μ i / s))⁻¹ with hf
  have bb : b ⬝ᵥ b = 2 := by
    have : b ⬝ᵥ b = ∑ v, inc H v e := sum_congr rfl fun v _ => inc_sq v e
    rw [this, col_sum, if_pos he]
  have key : (Tm H s *ᵥ b) ⬝ᵥ (Tm H s *ᵥ b) ≤ 8 / 7 * 2 := by
    set y := D.Uᵀ *ᵥ b with hy
    have yy : y ⬝ᵥ y = 2 := by
      rw [hy, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, D.h2, one_mulVec, bb]
    have e1 : (Tm H s *ᵥ b) ⬝ᵥ (Tm H s *ᵥ b) = b ⬝ᵥ (cj D.U (fun i => f i * f i)) *ᵥ b := by
      rw [← cj_mul D.h1, ← D.hT, ← mulVec_mulVec, dotProduct_mulVec b, ← mulVec_transpose, Tm_symm]
    have e2 : b ⬝ᵥ (cj D.U (fun i => f i * f i)) *ᵥ b = ∑ i, f i * f i * y i ^ 2 := by
      rw [cj, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec b, ← mulVec_transpose, ← hy]
      exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
    rw [e1, e2, ← yy, dotProduct, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have p : 0 < 1 + D.μ i / s := lt_of_lt_of_le (by norm_num) (D.pos n i)
    have ff : f i * f i ≤ 8 / 7 := by
      simp only [hf]
      rw [← mul_inv, Real.mul_self_sqrt p.le, inv_le_comm₀ p (by norm_num)]
      have := D.pos n i; norm_num; linarith
    rw [← pow_two (y i)]
    exact mul_le_mul_of_nonneg_right ff (sq_nonneg _)
  have e : ∑ a, ell H s d e a ^ 2 = (LL s d * s)⁻¹ * ((Tm H s *ᵥ b) ⬝ᵥ (Tm H s *ᵥ b)) := by
    rw [dotProduct, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [ell, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt n.Ls0.le, pow_two]
  rw [e, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (key.trans (by norm_num)) (inv_nonneg.2 n.Ls0.le)

/-- `Σ_e |ℓ_{ea}| ≤ 3s / √(Λs)`. -/
lemma ell_col (n : Num N s d) (hH : H ∈ regs N s) (hrow : ∀ a, ∑ b, |Tm H s a b| ≤ 3) (a : Fin N) :
    ∑ e ∈ H.edgeFinset, |ell H s d e a| ≤ 3 * s / Real.sqrt (LL s d * s) := by
  have r0 : 0 < Real.sqrt (LL s d * s) := Real.sqrt_pos.2 n.Ls0
  have h : ∑ e, |ell H s d e a| ≤ (Real.sqrt (LL s d * s))⁻¹ * (3 * s) := by
    have each : ∀ e, |ell H s d e a| ≤ (Real.sqrt (LL s d * s))⁻¹ * ∑ v, |Tm H s a v| * inc H v e := by
      intro e
      rw [ell_apply, abs_mul, abs_of_pos (inv_pos.2 r0)]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_))
        (inv_nonneg.2 r0.le)
      rw [abs_mul, abs_of_nonneg (inc_nonneg _ _)]
    refine (sum_le_sum fun e _ => each e).trans ?_
    rw [← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 r0.le)
    simp only [← mul_sum, row_sum (degree_of hH)]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow a) n.s0.le
  rw [div_eq_inv_mul]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans h

lemma abs_c3 (n : Num N s d) : |c3 s d| ≤ LL s d / 6 := by
  have h : |1 - 2 * ((d : ℝ) / s)| ≤ 1 := abs_le.2 ⟨by linarith [n.l1], by linarith [n.l0]⟩
  rw [c3, abs_div, abs_mul, abs_of_pos n.L0, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right n.L0.le h) (by norm_num)

theorem coefBound : CoefBound := by
  intro ω hω
  obtain ⟨N₁, h1⟩ := rowBound ω hω
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop N₁, eventually_sizes hω] with N n1 h2
  intro s d hsN hd hsd H hH hsp a
  have S := (h2 s d hsN hd hsd).1
  have n := S.num
  have hrow := h1 N n1 s d hsN hd hsd H hH hsp
  obtain ⟨D⟩ := exists_Diag S hH hsp
  set Ls := LL s d * s with hLs
  have r0 : 0 < Real.sqrt Ls := Real.sqrt_pos.2 n.Ls0
  have L0 := n.L0
  have s0 := n.s0
  have col := ell_col n hH hrow a
  have sq : ∀ e ∈ H.edgeFinset, ∑ b, ell H s d e b ^ 2 ≤ 23 / 10 / Ls := fun e he =>
    ell_sq D n (SimpleGraph.mem_edgeFinset.1 he)
  -- a common estimate
  have key : ∀ w : Sym2 (Fin N) → ℝ, (∀ e ∈ H.edgeFinset, 0 ≤ w e ∧ w e ≤ 23 / 10 / Ls) →
      |∑ e ∈ H.edgeFinset, ell H s d e a * w e| ≤ 23 / 10 / Ls * (3 * s / Real.sqrt Ls) := by
    intro w hw
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h : ∀ e ∈ H.edgeFinset, |ell H s d e a * w e| ≤ 23 / 10 / Ls * |ell H s d e a| := by
      intro e he
      rw [abs_mul, abs_of_nonneg (hw e he).1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw e he).2 (abs_nonneg _)
    refine (sum_le_sum h).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left col (div_nonneg (by norm_num) n.Ls0.le)
  have val : LL s d / 6 * (23 / 10 / Ls * (3 * s / Real.sqrt Ls)) = 23 / 20 / Real.sqrt Ls := by
    calc _ = 23 / 20 * (LL s d * s / Ls) / Real.sqrt Ls := by ring
      _ = _ := by rw [← hLs, div_self n.Ls0.ne', mul_one]
  have c3b := abs_c3 n
  constructor
  · have e : ∑ e ∈ H.edgeFinset, ell H s d e a * ell H s d e a * ell H s d e a
        = ∑ e ∈ H.edgeFinset, ell H s d e a * ell H s d e a ^ 2 := sum_congr rfl fun e _ => by ring
    rw [Fc, abs_mul, abs_neg, e]
    have h := key (fun e => ell H s d e a ^ 2) fun e he =>
      ⟨sq_nonneg _, le_trans (single_le_sum (f := fun b => ell H s d e b ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ a)) (sq e he)⟩
    refine (mul_le_mul c3b h (abs_nonneg _) (by positivity)).trans ?_
    rw [val]
    exact div_le_div_of_nonneg_right (by norm_num) r0.le
  · have e : ∑ b ∈ univ.erase a, Fc H s d a b b
        = -c3 s d * ∑ e ∈ H.edgeFinset, ell H s d e a * ∑ b ∈ univ.erase a, ell H s d e b ^ 2 := by
      simp only [Fc, ← mul_sum]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun e _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [e, abs_mul, abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have h := key (fun e => ∑ b ∈ univ.erase a, ell H s d e b ^ 2) fun e he =>
      ⟨sum_nonneg fun _ _ => sq_nonneg _,
        le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _) (sq e he)⟩
    refine (mul_le_mul_of_nonneg_left (mul_le_mul c3b h (abs_nonneg _) (by positivity)) (by norm_num)).trans ?_
    rw [val, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) r0.le

end

end LargeDegrees.Box
