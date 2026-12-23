module

public import ArcMarginals.Realization.OneClass.Chain

@[expose] public section

/-!
# The data of the level circuit, kept for the energy estimates
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.OneClassMain

open Finset Filter Topology Realization.Slicing Realization.Reduction Realization.OneClass

/-- A bound on the probability of an event valid for every network holds for the mixture. -/
def Transfers {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (q : Ω → ℝ)
    (J : Ω → Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ) (H : Ω → Equiv.Perm ι → Equiv.Perm ι)
    (ν : Equiv.Perm ι → ℝ) : Prop :=
  ∀ (E : Equiv.Perm ι → Prop) (β : ℝ),
    (∀ ω, q ω ≠ 0 → prob (J ω) (fun x => E (H ω x.2.1)) ≤ β) → prob ν E ≤ β

/-- What the energy part needs of the networks behind a law `ν` on the circuits of the pieces. -/
def NetData {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ι → ℝ) (Γ : SimpleGraph ι) (H₀ cD n : ℕ)
    (M sx : ℝ) (Lm : ℝ → ℝ → ℝ) (nm : ℝ → ℝ → ℕ) (ν : Equiv.Perm ι → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℝ) (R : Ω → Finset (ι × ι)) (Ps : Ω → ι → ι → ℝ)
    (μ : Ω → Equiv.Perm ι → ℝ) (J : Ω → Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ)
    (H : Ω → Equiv.Perm ι → Equiv.Perm ι),
    (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
    (∀ ω, q ω ≠ 0 →
      (∀ x, (inBall Γ H₀ x (touchedBy (R ω))).card ≤ cD) ∧
      (∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ Outcome (R ω) P (Ps ω) n M sx e (μ ω) (J ω) (H ω)) ∧
      MatrixConc (R ω) (Ps ω) (μ ω) n Lm nm ∧
      ∀ x y, Ps ω x y ≠ 0 → x ∉ exits (R ω) ∧ y ∉ entries (R ω)) ∧
    Transfers q J H ν

theorem system_law' {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Type} [Fintype Ω] {q : Ω → ℝ}
    {R : Ω → Finset (ι × ι)} {P : ι → ι → ℝ} {Ps : Ω → ι → ι → ℝ} {μ : Ω → Equiv.Perm ι → ℝ}
    {J : Ω → Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ} {H : Ω → Equiv.Perm ι → Equiv.Perm ι}
    {n : ℕ} {M sx εn f : ℝ} (hn : 1 ≤ n) (M0 : 0 ≤ M) (s0 : 0 ≤ sx) (e0 : 0 ≤ εn) (e1 : εn ≤ 1)
    (hP : ∀ x y, 0 ≤ P x y) (P1 : ∀ x y, P x y ≤ 1) (f0 : 0 < f) (f1 : f ≤ 1)
    (floor : ∀ x y, P x y ≠ 0 → f ≤ P x y)
    (q0 : ∀ ω, 0 ≤ q ω) (q1 : ∑ ω, q ω = 1)
    (hit : ∀ x, prob q (fun ω => x ∈ touchedBy (R ω)) ≤ (n : ℝ) ^ (-M))
    (o : ∀ ω, q ω ≠ 0 → Outcome (R ω) P (Ps ω) n M sx εn (μ ω) (J ω) (H ω)) :
    ∃ ν, PieceLaw P (3 * εn + (n : ℝ) ^ (-M) * (-Real.log f)) (4 * (n : ℝ) ^ (-M)) ν ∧
      Transfers q J H ν := by
  classical
  set ν : Equiv.Perm ι → ℝ := fun σ => ∑ ω, q ω * prob (J ω) (fun x => H ω x.2.1 = σ) with hν
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have t0 : 0 ≤ (n : ℝ) ^ (-M) := Real.rpow_nonneg (by linarith) _
  have logf : 0 ≤ -Real.log f := neg_nonneg.2 (Real.log_nonpos f0.le f1)
  have mix : ∀ E : Equiv.Perm ι → Prop, prob ν E = ∑ ω, q ω * prob (J ω) (fun x => E (H ω x.2.1)) := by
    intro E
    have h : ∀ ω, prob (J ω) (fun x => E (H ω x.2.1))
        = ∑ σ, if E σ then prob (J ω) (fun x => H ω x.2.1 = σ) else 0 := by
      intro ω
      unfold prob
      have h1 : ∀ x, (if E (H ω x.2.1) then J ω x else 0)
          = ∑ σ, if E σ then (if H ω x.2.1 = σ then J ω x else 0) else 0 := by
        intro x
        rw [sum_eq_single (H ω x.2.1) (fun b _ hb => by simp [Ne.symm hb])
          (fun c => absurd (mem_univ _) c)]
        simp
      simp only [h1]
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      split_ifs
      · exact sum_congr rfl fun x _ => by congr
      · exact sum_const_zero
    have h2 : ∀ ω, q ω * prob (J ω) (fun x => E (H ω x.2.1))
        = ∑ σ, q ω * (if E σ then prob (J ω) (fun x => H ω x.2.1 = σ) else 0) := by
      intro ω
      rw [h ω, mul_sum]
    refine Eq.trans ?_ (sum_congr rfl fun ω _ => (h2 ω).symm)
    rw [sum_comm]
    change (∑ σ, if E σ then ν σ else 0) = _
    refine sum_congr rfl fun σ _ => ?_
    split_ifs
    · rfl
    · simp
  have J0 : ∀ ω (E : Equiv.Perm ι × Equiv.Perm ι × Finset ι → Prop), q ω ≠ 0 →
      0 ≤ prob (J ω) E ∧ prob (J ω) E ≤ 1 := by
    intro ω E h
    have := (o ω h).rep.nonneg
    unfold prob
    constructor
    · exact sum_nonneg fun x _ => by split_ifs <;> first | exact this x | exact le_rfl
    · rw [← (o ω h).total]
      exact sum_le_sum fun x _ => by split_ifs <;> first | exact le_rfl | exact this x
  have νnn : ∀ σ, 0 ≤ ν σ := by
    intro σ
    refine sum_nonneg fun ω _ => ?_
    rcases eq_or_ne (q ω) 0 with h | h
    · simp [h]
    · exact mul_nonneg (q0 ω) (J0 ω _ h).1
  have total : ∑ σ, ν σ = 1 := by
    have h := mix (fun _ => True)
    unfold prob at h
    simp only [if_true] at h
    rw [h, ← q1]
    refine sum_congr rfl fun ω _ => ?_
    rcases eq_or_ne (q ω) 0 with h0 | h0
    · simp [h0]
    · rw [(o ω h0).total, mul_one]
  refine ⟨ν, ⟨⟨νnn, total, fun σ h => ?_⟩, fun u v => ?_, fun σ => ?_⟩, fun E β hE => ?_⟩
  · obtain ⟨ω, -, hω⟩ := exists_ne_zero_of_sum_ne_zero h
    have hq : q ω ≠ 0 := left_ne_zero_of_mul hω
    have hp := right_ne_zero_of_mul hω
    unfold prob at hp
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hp
    split_ifs at hx with c
    · have := (o ω hq).circuit x.1 x.2.1 x.2.2 hx
      rw [c] at this
      exact ⟨this.1, this.2.1⟩
    · exact absurd rfl hx
  · have P0 := hP u v
    have bound : ∀ ω, q ω ≠ 0 → |prob (J ω) (fun x => H ω x.2.1 u = v) - P u v|
        ≤ (3 * εn * P u v + 2 * (n : ℝ) ^ (-M))
          + if u ∈ touchedBy (R ω) ∨ v ∈ touchedBy (R ω) then 1 else 0 := by
      intro ω h
      have p01 := J0 ω (fun x => H ω x.2.1 u = v) h
      have base : 0 ≤ 3 * εn * P u v + 2 * (n : ℝ) ^ (-M) :=
        add_nonneg (mul_nonneg (by linarith) P0) (by linarith)
      split_ifs with c
      · have : |prob (J ω) (fun x => H ω x.2.1 u = v) - P u v| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [p01.1, p01.2, P1 u v]
        linarith
      push Not at c
      have hu : u ∉ exits (R ω) := fun hu => c.1 (mem_union_left _ hu)
      have hv : v ∉ entries (R ω) := fun hv => c.2 (mem_union_right _ hv)
      have m := (o ω h).marginal hn M0 s0 e0 hu v
      have cl := (o ω h).close u v hu hv
      have cl' := (abs_le.1 cl).2
      have Ps0 := (o ω h).nonneg u v
      have tri := abs_sub_le (prob (J ω) (fun x => H ω x.2.1 u = v)) (Ps ω u v) (P u v)
      have h2 : Ps ω u v ≤ 2 * P u v := by
        have := mul_le_mul_of_nonneg_right e1 P0
        linarith
      have h1 := mul_le_mul_of_nonneg_left h2 e0
      linarith
    have hitu : prob q (fun ω => u ∈ touchedBy (R ω) ∨ v ∈ touchedBy (R ω)) ≤ 2 * (n : ℝ) ^ (-M) := by
      have : prob q (fun ω => u ∈ touchedBy (R ω) ∨ v ∈ touchedBy (R ω))
          ≤ prob q (fun ω => u ∈ touchedBy (R ω)) + prob q (fun ω => v ∈ touchedBy (R ω)) := by
        unfold prob
        rw [← sum_add_distrib]
        refine sum_le_sum fun ω _ => ?_
        have := q0 ω
        by_cases c1 : u ∈ touchedBy (R ω) <;> by_cases c2 : v ∈ touchedBy (R ω) <;> simp [c1, c2, this]
      linarith [hit u, hit v]
    have e : marg ν u v - P u v = ∑ ω, q ω * (prob (J ω) (fun x => H ω x.2.1 u = v) - P u v) := by
      unfold marg
      rw [mix (fun h => h u = v)]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, q1, one_mul]
    have each : ∀ ω, |q ω * (prob (J ω) (fun x => H ω x.2.1 u = v) - P u v)|
        ≤ q ω * (3 * εn * P u v + 2 * (n : ℝ) ^ (-M))
          + (if u ∈ touchedBy (R ω) ∨ v ∈ touchedBy (R ω) then q ω else 0) := by
      intro ω
      rw [abs_mul, abs_of_nonneg (q0 ω)]
      rcases eq_or_ne (q ω) 0 with h0 | h0
      · simp [h0]
      refine (mul_le_mul_of_nonneg_left (bound ω h0) (q0 ω)).trans (le_of_eq ?_)
      rw [mul_add, mul_ite, mul_one, mul_zero]
    have sumb := (abs_sum_le_sum_abs (fun ω => q ω * (prob (J ω) (fun x => H ω x.2.1 u = v) - P u v))
      univ).trans (sum_le_sum fun ω _ => each ω)
    rw [sum_add_distrib, ← sum_mul, q1, one_mul, ← e] at sumb
    have h5 : 0 ≤ (n : ℝ) ^ (-M) * (-Real.log f) * P u v := mul_nonneg (mul_nonneg t0 logf) P0
    have h6 : ∑ ω, (if u ∈ touchedBy (R ω) ∨ v ∈ touchedBy (R ω) then q ω else 0)
        ≤ 2 * (n : ℝ) ^ (-M) := by
      unfold prob at hitu
      exact le_trans (le_of_eq (sum_congr rfl fun x _ => by congr)) hitu
    linarith
  · have h : ∀ ω, q ω ≠ 0 → prob (J ω) (fun x => H ω x.2.1 = σ)
        ≤ Real.exp ((1 + (3 * εn + (n : ℝ) ^ (-M) * (-Real.log f))) * Fintype.card ι) * ∏ x, P x (σ x) := by
      intro ω hω
      refine ((o ω hω).density hP e0 f0 f1 floor σ).trans (le_of_eq ?_)
      congr 2
      ring
    refine le_trans (sum_le_sum (g := fun ω => q ω *
      (Real.exp ((1 + (3 * εn + (n : ℝ) ^ (-M) * (-Real.log f))) * Fintype.card ι) * ∏ x, P x (σ x)))
      fun ω _ => ?_) (le_of_eq (by rw [← sum_mul, q1, one_mul]))
    rcases eq_or_ne (q ω) 0 with h0 | h0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (h ω h0) (q0 ω)
  · rw [mix E]
    refine (sum_le_sum (g := fun ω => q ω * β) fun ω _ => ?_).trans (le_of_eq (by rw [← sum_mul, q1, one_mul]))
    rcases eq_or_ne (q ω) 0 with h0 | h0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hE ω h0) (q0 ω)

/-- `level_circuit`, keeping the network, the coupling and the repair of every outcome. -/
theorem level_circuit' (hS : StepSystem) (a B D cd M : ℝ) (H₀ : ℕ) (ha : 0 < a) (ha1 : a < 1)
    (hB : 1 ≤ B) (hD : 1 ≤ D) (hcd : 0 < cd) (hM : 1 ≤ M) :
    ∃ k₀ cD : ℕ, ∃ sx : ℝ, 0 < sx ∧ ∀ k ≥ k₀, ∀ [NeZero k] (nn : ℕ → ℕ), ∃ ε : ℕ → ℝ,
    Tendsto ε atTop (𝓝 0) ∧ ∃ Lm : ℝ → ℝ → ℝ, ∃ nm : ℝ → ℝ → ℕ, ∃ nv : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] (W : ι → ι → ℝ)
      (Γ : SimpleGraph ι) (grp : ι → G) (hdiv : ∀ g, k ∣ Fintype.card (Mem grp g)),
      Bistochastic₂ W → Dispersed a D cd nn n W → HasBlockGap W univ univ ((n : ℝ) ^ (-B) / 2) →
      Real.log (Fintype.card ι) ≤ (n : ℝ) ^ D →
      (∀ g, (Fintype.card (Mem grp g) : ℝ) ≤ 3 * k * Real.log n) →
      (∀ x y, W x y ≠ 0 → grp x ≠ grp y) →
      (∀ x, (Nat.card {y // Γ.Adj x y} : ℝ) ≤ (n : ℝ) ^ (D + 1)) →
      (∀ x y, W x y ≠ 0 → Γ.Adj x y) →
      (∀ x y, W x y ≠ 0 → (n : ℝ) ^ (-D) / 2 ≤ W x y) →
      ∃ q : (levelProd grp k hdiv).Outcome → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
        (∀ ω, q ω ≤ Real.exp (ε n * Fintype.card ι) * (levelProd grp k hdiv).weight ω) ∧
        (∀ e L : ℝ, nv e L ≤ n → ∀ (F : Finset G) (E : (levelProd grp k hdiv).Outcome → Prop),
          (F.card : ℝ) ≤ (n : ℝ) ^ e → (∀ ω ω', (∀ g ∈ F, ω g = ω' g) → (E ω ↔ E ω')) →
          |prob q E - (levelProd grp k hdiv).prob E| ≤ (n : ℝ) ^ (-L)) ∧
        ∀ ω, q ω ≠ 0 → ∃ P : ι → ι → ℝ,
          (∀ x y, |P x y - (if lev hdiv ω y = lev hdiv ω x + 1 then k * W x y else 0)|
            ≤ ε n * (k * W x y)) ∧
          (∀ x y, P x y ≠ 0 → lev hdiv ω y = lev hdiv ω x + 1) ∧
          ∃ ν, PieceLaw P (ε n) (4 * (n : ℝ) ^ (-M)) ν ∧
            NetData P Γ H₀ cD n M sx Lm nm ν := by
  classical
  obtain ⟨k₀, cD, sx, sx0, hS⟩ := hS (a / 2) (B + 1) (D + 1) 1 M H₀ (by linarith) (by linarith)
    (by linarith) (by linarith) one_pos (by linarith)
  refine ⟨max k₀ 1, cD, sx, sx0, fun k hk _ nn => ?_⟩
  obtain ⟨nn', εL, hεL, nv, nL, hL⟩ := level_system a B D cd ha ha1 hB hD hcd k nn
  obtain ⟨εS, hεS, Lm, nm, nS, hS⟩ := hS k (le_trans (le_max_left _ _) hk) nn'
  set t : ℕ → ℝ := fun n => (n : ℝ) ^ (-M) * ((D + 1) * Real.log n) with ht
  set ε : ℕ → ℝ := fun n => |εL n| + 3 * |εS n| + |t n| with hε
  have htt : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-M) * Real.log x) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (show 0 < M by linarith)).tendsto_div_nhds_zero
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with x hx
      rw [Real.rpow_neg hx, div_eq_inv_mul]
    have h2 := (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (D + 1)
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [ht, Function.comp]; ring
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := (hεL.abs.add (hεS.abs.const_mul 3)).add htt.abs
    simpa [hε] using this
  have hev : ∀ᶠ n : ℕ in atTop, nL ≤ n ∧ nS ≤ n ∧ 4 ≤ n ∧ |εL n| ≤ 1 / 2 ∧ |εS n| ≤ 1 := by
    have a1 : ∀ᶠ n : ℕ in atTop, |εL n| ≤ 1 / 2 :=
      (show Tendsto (fun n => |εL n|) atTop (𝓝 0) by simpa using hεL.abs).eventually_le_const
        (by norm_num)
    have a2 : ∀ᶠ n : ℕ in atTop, |εS n| ≤ 1 :=
      (show Tendsto (fun n => |εS n|) atTop (𝓝 0) by simpa using hεS.abs).eventually_le_const one_pos
    filter_upwards [eventually_ge_atTop nL, eventually_ge_atTop nS, eventually_ge_atTop 4, a1, a2]
      with n b1 b2 b3 b4 b5
    exact ⟨b1, b2, b3, b4, b5⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨ε, hεt, Lm, nm, nv, N, fun n hn ι G _ _ _ _ W Γ grp hdiv hW hdisp hgap hsize hgrp hinner hdeg hcont
    hfloor => ?_⟩
  obtain ⟨cL, cS, c4, eL, eS⟩ := hN n hn
  have nR : (4 : ℝ) ≤ n := by exact_mod_cast c4
  have n0 : (0 : ℝ) < n := by linarith
  have εge : |εL n| ≤ ε n := by
    simp only [hε]; linarith [abs_nonneg (εS n), abs_nonneg (t n)]
  obtain ⟨q, q0, q1, dens, tv, hsys⟩ := hL n cL ι G W Γ grp hdiv hW hdisp hgap hsize hgrp hinner hdeg hcont
  refine ⟨q, q0, q1, fun ω => (dens ω).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    ((levelProd grp k hdiv).weight_nonneg ω)), tv, fun ω hω => ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans εge) (Nat.cast_nonneg _)
  obtain ⟨P, sys, close⟩ := hsys ω hω
  have kW : ∀ x y, 0 ≤ (k : ℝ) * W x y := fun x y => mul_nonneg (Nat.cast_nonneg _) (hW.nonneg x y)
  refine ⟨P, fun x y => (close x y).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans εge) (kW x y)),
    fun x y h => (sys.weights.supp x y h).1, ?_⟩
  have P0 := sys.weights.nonneg
  have P1 : ∀ x y, P x y ≤ 1 := fun x y =>
    (single_le_sum (f := fun y => P x y) (fun y _ => P0 x y) (mem_univ y)).trans_eq
      (sys.weights.row x (by simp [exits]))
  set f : ℝ := (n : ℝ) ^ (-(D + 1)) with hf
  have f0 : 0 < f := Real.rpow_pos_of_pos n0 _
  have f1 : f ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have logf : -Real.log f = (D + 1) * Real.log n := by
    rw [hf, Real.log_rpow n0]; ring
  have floor : ∀ x y, P x y ≠ 0 → f ≤ P x y := by
    intro x y hxy
    have h := close x y
    rw [if_pos (sys.weights.supp x y hxy).1] at h
    have W0 : W x y ≠ 0 := by
      intro z
      rw [z, mul_zero, mul_zero, sub_zero] at h
      exact hxy (abs_nonpos_iff.1 h)
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    have h1 := (abs_le.1 h).1
    have h2 : εL n * (k * W x y) ≤ 1 / 2 * (k * W x y) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans eL) (kW x y)
    have h3 : W x y ≤ k * W x y := le_mul_of_one_le_left (hW.nonneg x y) k1
    have h4 := hfloor x y W0
    have h5 : f ≤ (n : ℝ) ^ (-D) / 4 := by
      have e : f = (n : ℝ) ^ (-D) * (n : ℝ)⁻¹ := by
        rw [hf, neg_add, Real.rpow_add n0, Real.rpow_neg_one]
      rw [e, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) nR) (Real.rpow_nonneg n0.le _)
    linarith
  obtain ⟨Ω, _, q', R, Ps, μ, J, H, q'0, q'1, hit, hω'⟩ := hS n cS ι (lev hdiv ω) P Γ sys
  have o : ∀ ω', q' ω' ≠ 0 → Outcome (R ω') P (Ps ω') n M sx |εS n| (μ ω') (J ω') (H ω') := by
    intro ω' h
    obtain ⟨-, -, touched, -, free, close', prod, -, rep, circ⟩ := hω' ω' h
    have le : εS n ≤ |εS n| := le_abs_self _
    refine ⟨?_, free.nonneg, fun x y hx hy => (close' x y hx hy).trans
      (mul_le_mul_of_nonneg_right le (P0 x y)), ?_, ?_, circ⟩
    · exact le_trans (Nat.cast_le.2 (card_le_card subset_union_left)) touched
    · refine ⟨prod.nonneg, prod.sum_one, prod.supp, fun x hx y => (prod.marginal x hx y).trans
        (mul_le_mul_of_nonneg_right le (free.nonneg x y)), fun g => (prod.density g).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith) (Nat.cast_nonneg _))) (prod_nonneg fun _ _ => free.nonneg _ _)
    · exact ⟨rep.nonneg, rep.initial, rep.supp, fun g => (rep.density g).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right le
          (Nat.cast_nonneg _))) (prod.nonneg g)), rep.touched⟩
  obtain ⟨ν, hν, htr⟩ := system_law' (n := n) (M := M) (sx := sx) (εn := |εS n|) (f := f) (by omega)
    (by linarith) sx0.le (abs_nonneg _) eS P0 P1 f0 f1 floor q'0 q'1 hit o
  have ηle : 3 * |εS n| + (n : ℝ) ^ (-M) * (-Real.log f) ≤ ε n := by
    rw [logf]
    have := le_abs_self (t n)
    simp only [hε, ht] at this ⊢
    linarith [abs_nonneg (εL n)]
  have net : NetData P Γ H₀ cD n M sx Lm nm ν := by
    refine ⟨Ω, inferInstance, q', R, Ps, μ, J, H, q'0, q'1, fun ω' h => ?_, htr⟩
    obtain ⟨-, -, -, ball, free, -, -, mc, -, -⟩ := hω' ω' h
    exact ⟨ball, ⟨|εS n|, abs_nonneg _, eS, o ω' h⟩, mc, fun x y hxy => (free.supp x y hxy).2⟩
  refine ⟨ν, ⟨hν.law, fun u v => (hν.marginal u v).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right ηle (P0 u v)) _), fun σ => (hν.density σ).trans ?_⟩, net⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (by linarith) (Nat.cast_nonneg _))) (prod_nonneg fun _ _ => P0 _ _)

end Realization.OneClassMain
