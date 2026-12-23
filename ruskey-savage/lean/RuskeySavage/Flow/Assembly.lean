module

public import RuskeySavage.Flow.Basics
public import RuskeySavage.Tools.CutCriterion
public import RuskeySavage.Basic.Asymptotics

@[expose] public section

/-!
# The flow theorem: the deterministic assembly

`stepFlow_of : StepNets → StepCutTests → ToolSparse → StepFlow`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Filter Topology

variable {n : ℕ}

/-! ## "For `n` large" -/

/-- The inequalities that hold for `n` large. -/
structure Large (B₀ C₀ C : ℝ) (n : ℕ) : Prop where
  n1000 : 1000 ≤ n
  qsmall : qP n ≤ 1 / 10000
  zeta : C * zetaP n ≤ 1 / 1000
  alpha_delta : (n : ℝ) ^ (-20 : ℝ) ≤ deltaP n / 20
  alpha_chord : (n : ℝ) ^ (-20 : ℝ) ≤ 1 / 80 * (n : ℝ) ^ (-(18 / 1000) : ℝ)
  half : (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 / 4000000 * deltaP n
  sparse : (n : ℝ) ^ (-(7 / 8) : ℝ) ≤ 1 / 1000 * deltaP n
  small10 : (n : ℝ) ^ (-9 : ℝ) ≤ 1 / 1000000
  expo : 302 * (n : ℝ) ^ (B₀ + C₀) < (2 : ℝ) ^ (freeExp * n)

lemma eventually_qP_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, qP n ≤ ε := by
  have h := eventually_rpow_le (c := ε) (α := -(1 / 100000)) (β := 0) hε (by norm_num)
  filter_upwards [h, eventually_ge_atTop 1] with n hn h1
  rw [Real.rpow_zero, mul_one] at hn
  exact (qP_bounds h1).1.trans hn

lemma eventually_expo (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 302 * (n : ℝ) ^ a < (2 : ℝ) ^ (freeExp * n) := by
  have hb : 0 < Real.log 2 * freeExp := log_free_pos
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a _ hb).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1 / 302 by norm_num)] with n hn
  simp only [Function.comp_apply] at hn
  have e : (2 : ℝ) ^ (freeExp * n) = Real.exp (Real.log 2 * freeExp * n) := by
    rw [Real.rpow_def_of_pos two_pos]; ring_nf
  have hp := Real.exp_pos (Real.log 2 * freeExp * n)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hp] at hn
  rw [e]; linarith

lemma eventually_large (B₀ C₀ C : ℝ) : ∀ᶠ n : ℕ in atTop, Large B₀ C₀ C n := by
  have hz : ∀ᶠ n : ℕ in atTop, C * zetaP n ≤ 1 / 1000 := by
    have hq : Tendsto (fun n : ℕ => qP n) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [eventually_qP_le (half_pos hε)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (qP_pos n)]
      linarith
    have h1 : Tendsto (fun n : ℕ => C * zetaP n) atTop (𝓝 (C * (0:ℝ) ^ (1 / 3 : ℝ))) :=
      (hq.rpow_const (Or.inr (by norm_num))).const_mul C
    rw [Real.zero_rpow (by norm_num), mul_zero] at h1
    exact (h1.eventually_lt_const (show (0:ℝ) < 1 / 1000 by norm_num)).mono fun _ h => h.le
  have hd : ∀ n : ℕ, deltaP n = (n : ℝ) ^ (-(6 / 1000) : ℝ) := fun n => deltaP_eq
  filter_upwards [eventually_ge_atTop 1000, eventually_qP_le (ε := 1 / 10000) (by norm_num), hz,
    eventually_rpow_le (c := 1 / 20) (α := -20) (β := -(6 / 1000)) (by norm_num) (by norm_num),
    eventually_rpow_le (c := 1 / 80) (α := -20) (β := -(18 / 1000)) (by norm_num) (by norm_num),
    eventually_rpow_le (c := 1 / 4000000) (α := -(1 / 2)) (β := -(6 / 1000)) (by norm_num)
      (by norm_num),
    eventually_rpow_le (c := 1 / 1000) (α := -(7 / 8)) (β := -(6 / 1000)) (by norm_num)
      (by norm_num),
    eventually_rpow_le (c := 1 / 1000000) (α := -9) (β := 0) (by norm_num) (by norm_num),
    eventually_expo (B₀ + C₀)] with n h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [Real.rpow_zero, mul_one] at h8
  exact ⟨h1, h2, h3, by rw [hd]; linarith, h5, by rw [hd]; exact h6, by rw [hd]; exact h7, h8, h9⟩

/-! ## Facts about the degrees in a state of the law -/

/-- What the assembly uses of the datum and of a state `(G, T)`: the degrees `r`, `d`. -/
structure Degrees (M G : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ) : Prop where
  r_low : ∀ v, 10 * deltaP n ≤ wdeg Y v
  r_high : ∀ v, wdeg Y v ≤ 2
  d_low : ∀ v, 10 * deltaP n ≤ dOf M G v
  d_high : ∀ v, dOf M G v ≤ 2
  ell : ∀ v, dOf M G v ≤ 3 / qP n * wdeg Y v

lemma delta_le_q (hn : 1 ≤ n) : deltaP n ≤ 2 * qP n := by
  refine le_trans ?_ (qP_bounds hn).2.le
  rw [deltaP_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

variable {B₀ C₀ c C : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))} {μ : FinDist (DrawState n)} {ω : DrawState n}

/-- If `deg_x v = 1 = b_v`, then `deg_G v = 1` in every state. -/
lemma deg_forced (hL : LawCore c C M k x Y BB μ) (hD : DrawData B₀ M o k x Y BB)
    (hω : ω ∈ μ.supp) {v : V n} (hb : bdem M v = 1) (hx : wdeg x v = 1) : deg ω.1 v = 1 := by
  classical
  have hfree : ∀ ω ∈ μ.supp, ω.1 ⊆ freeE M := fun ω h e he =>
    hD.x_weight.mem_of_ne (mem_wsupp.1 (hL.sub ω h he))
  have hdeg : ∀ ω ∈ μ.supp, (deg ω.1 v : ℝ) = ∑ u, if s(v, u) ∈ ω.1 then (1:ℝ) else 0 := by
    intro ω h
    have hl : IsLoopless ω.1 := fun e he hd => by
      have := (mem_freeE.1 (hfree ω h he)).1
      induction e using Sym2.ind with
      | h a b => exact (show (Q n).Adj a b from this).ne (Sym2.mk_isDiag_iff.1 hd)
    rw [← wdeg_indic v]
    rfl
  have hE : ∑ ω ∈ μ.supp, μ.w ω * (deg ω.1 v : ℝ) = 1 := by
    have h1 : ∀ u, ∑ ω ∈ μ.supp, μ.w ω * (if s(v, u) ∈ ω.1 then (1:ℝ) else 0) = x s(v, u) := by
      intro u
      have h2 : ∑ ω ∈ μ.supp, μ.w ω * (if s(v, u) ∈ ω.1 then (1:ℝ) else 0) =
          μ.prob (fun ω => s(v, u) ∈ ω.1) := by
        unfold FinDist.prob
        exact sum_congr rfl fun ω _ => by split_ifs <;> simp
      rw [h2]
      by_cases hu : s(v, u) ∈ freeE M
      · exact hL.marginal _ hu
      · rw [hD.x_weight.off _ hu]
        refine le_antisymm ?_ (prob_nonneg μ _)
        have : μ.prob (fun ω => s(v, u) ∈ ω.1) = 0 := by
          unfold FinDist.prob
          exact sum_eq_zero fun ω h => if_neg fun hm => hu (hfree ω h hm)
        exact this.le
    calc ∑ ω ∈ μ.supp, μ.w ω * (deg ω.1 v : ℝ)
        = ∑ ω ∈ μ.supp, ∑ u, μ.w ω * (if s(v, u) ∈ ω.1 then (1:ℝ) else 0) :=
          sum_congr rfl fun ω h => by rw [hdeg ω h, mul_sum]
      _ = ∑ u, x s(v, u) := by rw [sum_comm]; exact sum_congr rfl fun u _ => h1 u
      _ = 1 := hx
  have hle : ∀ ω ∈ μ.supp, deg ω.1 v ≤ 1 := fun ω h => hb ▸ hL.deg_le ω h v
  have h0 : ∑ ω ∈ μ.supp, μ.w ω * (1 - (deg ω.1 v : ℝ)) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, μ.w_sum, hE, sub_self]
  have h3 := (sum_eq_zero_iff_of_nonneg (fun ω h => mul_nonneg (μ.w_nonneg ω h)
    (sub_nonneg.2 (by exact_mod_cast hle ω h)))).1 h0 ω hω
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 (hL.pos ω hω).ne'
  · have : (deg ω.1 v : ℝ) = 1 := by linarith
    exact_mod_cast this

lemma degrees (hn : 1000 ≤ n) (hq : qP n ≤ 1 / 10000) (hL : LawCore c C M k x Y BB μ)
    (hD : DrawData B₀ M o k x Y BB) (hω : ω ∈ μ.supp) : Degrees M ω.1 Y := by
  have h1n : 1 ≤ n := by omega
  have hδ : 0 < deltaP n := deltaP_pos h1n
  have hq0 := qP_pos n
  have hδ1 : 10 * deltaP n ≤ 1 / 2 := by
    have := delta_le_q h1n
    linarith
  have hx0 : ∀ v, 0 ≤ wdeg x v := fun v => hD.x_weight.wdeg_nonneg v
  have hw : wP n = 1 - 10 * deltaP n := rfl
  have hr : ∀ v, wdeg Y v = bdem M v - wP n * wdeg x v := hD.Y_deg
  have hb2 : ∀ v, bdem M v ≤ 2 := fun v => by unfold bdem; omega
  have hb1 : ∀ v, 1 ≤ bdem M v := by
    intro v
    by_contra h
    have h0 : bdem M v = 0 := by omega
    have := hD.Y_low v
    rw [hr, h0, Nat.cast_zero, zero_sub] at this
    have : 0 ≤ wP n * wdeg x v := mul_nonneg (by rw [hw]; linarith) (hx0 v)
    linarith
  have hgd : ∀ v, deg ω.1 v ≤ bdem M v := hL.deg_le ω hω
  have hdlow : ∀ v, 10 * deltaP n ≤ dOf M ω.1 v ∧ dOf M ω.1 v ≤ 2 := by
    intro v
    have hbv : (bdem M v : ℝ) ≤ 2 := by exact_mod_cast hb2 v
    have hbv1 : (1 : ℝ) ≤ bdem M v := by exact_mod_cast hb1 v
    have hg0 : (0 : ℝ) ≤ deg ω.1 v := Nat.cast_nonneg _
    unfold dOf
    refine ⟨?_, ?_⟩
    swap
    · have : 0 ≤ wP n * (deg ω.1 v : ℝ) := mul_nonneg (by rw [hw]; linarith) hg0
      linarith
    rcases (hgd v).lt_or_eq with h | h
    · have h' : (deg ω.1 v : ℝ) ≤ bdem M v - 1 := by
        have : (deg ω.1 v : ℝ) + 1 ≤ bdem M v := by exact_mod_cast h
        linarith
      have := mul_le_mul_of_nonneg_left h' (show 0 ≤ wP n by rw [hw]; linarith)
      have e : wP n * ((bdem M v : ℝ) - 1) = bdem M v - 1 - 10 * deltaP n * bdem M v
          + 10 * deltaP n := by rw [hw]; ring
      have : 10 * deltaP n * 1 ≤ 10 * deltaP n * bdem M v :=
        mul_le_mul_of_nonneg_left hbv1 (by positivity)
      linarith
    · have h' : (deg ω.1 v : ℝ) = bdem M v := by exact_mod_cast h
      have e : (bdem M v : ℝ) - wP n * bdem M v = 10 * deltaP n * bdem M v := by rw [hw]; ring
      rw [h', e]
      exact le_mul_of_one_le_right (by positivity) hbv1
  have hr2 : ∀ v, wdeg Y v ≤ 2 := hD.Y_high
  refine ⟨hD.Y_low, hr2, fun v => (hdlow v).1, fun v => (hdlow v).2, fun v => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hq0]
  have hd2 := (hdlow v).2
  have hd0 : 0 ≤ dOf M ω.1 v := le_trans (by positivity) (hdlow v).1
  have key : qP n ≤ wdeg Y v → dOf M ω.1 v * qP n ≤ 3 * wdeg Y v := by
    intro h
    have : dOf M ω.1 v * qP n ≤ 2 * qP n := mul_le_mul_of_nonneg_right hd2 hq0.le
    linarith
  -- `deg_x v` is a multiple of `q = 1/K`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, wdeg x v = m * qP n := by
    choose j hj using hD.x_grid
    exact ⟨∑ u, j s(v, u), by
      unfold wdeg
      rw [Nat.cast_sum, sum_mul]
      exact sum_congr rfl fun u _ => hj _⟩
  have hw0 : 0 ≤ wP n := by rw [hw]; linarith
  have hw1 : wP n ≤ 1 := by rw [hw]; linarith
  have hwx : wP n * wdeg x v ≤ wdeg x v := mul_le_of_le_one_left (hx0 v) hw1
  have hb12 : bdem M v = 1 ∨ bdem M v = 2 := by have := hb1 v; have := hb2 v; omega
  rcases hb12 with hb | hb
  · have hxle : wdeg x v ≤ 1 := by
      refine hD.x_covered v fun h => ?_
      have h0 : deg M v = 0 := (mem_filter.1 h).2
      unfold bdem at hb; omega
    rcases hxle.lt_or_eq with h | h
    · refine key ?_
      have hK : (0 : ℝ) < KP n := KP_pos n
      have hmK : m < KP n := by
        have h' : (m : ℝ) / KP n < 1 := by
          rw [div_eq_mul_one_div]; rw [hm] at h; exact h
        rw [div_lt_one hK] at h'
        exact_mod_cast h'
      have hx1 : wdeg x v ≤ 1 - qP n := by
        have h' : (m : ℝ) + 1 ≤ KP n := by exact_mod_cast hmK
        have := mul_le_mul_of_nonneg_right h' hq0.le
        have e : (KP n : ℝ) * qP n = 1 := by unfold qP; rw [mul_one_div, div_self hK.ne']
        rw [hm]; nlinarith
      rw [hr, hb, Nat.cast_one]
      linarith
    · have hg := deg_forced hL hD hω hb h
      have e1 : dOf M ω.1 v = wdeg Y v := by
        unfold dOf; rw [hr, hg, h, Nat.cast_one]
      rw [e1]
      have hr0 : 0 ≤ wdeg Y v := hD.Y_weight.wdeg_nonneg v
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hr0
  · refine key ?_
    have h0 : deg M v = 0 := by unfold bdem at hb; omega
    have hhole : v ∈ holes M := mem_filter.2 ⟨mem_univ _, h0⟩
    have hx1 := hD.x_hole v hhole
    rw [hr, hb]
    push_cast
    linarith

end Combined.Flow
