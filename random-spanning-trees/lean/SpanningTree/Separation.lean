module

public import SpanningTree.Moments
public import SpanningTree.Typed
public import SpanningTree.BlockPartition
public import SpanningTree.Corollaries

/-!
# Theorem 1: separation of the cost
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal

namespace SpanningTree

universe u

namespace MGraph
variable {V E : Type*} [Fintype V] [Fintype E] {M : MGraph V E}

/-- The difference of the two Kruskal integrals, pointwise. -/
lemma separation_pointwise [Nonempty V] {K : ℕ} (hK : 1 ≤ K) {r : Setoid V} (hr : M.Tight K r)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (A : ℝ) (c : E → ℝ) :
    |(∫ t in (0 : ℝ)..1, ((M.cc (lev c t) : ℝ) - 1))
        - A - ∫ t in (0 : ℝ)..1, ((M.qcc (M.inner r) (lev c t) : ℝ) - 1)|
      ≤ (∫ t in (0 : ℝ)..u, |(M.cc (lev c t) : ℝ) - Ex t fun S => (M.cc S : ℝ)|)
        + (∫ t in u..1, (M.pieces r (lev c t) : ℝ))
        + (|(∫ t in (0 : ℝ)..u, Ex t fun S => (M.cc S : ℝ)) - A| + u * ncl r) := by
  have ic : ∀ (Φ : Finset E → ℝ) (a b : ℝ), IntervalIntegrable (fun t => Φ (lev c t)) volume a b :=
    fun Φ a b => ii_lev (g := fun S _ => Φ S) (fun _ => continuous_const) c a b
  set I := M.inner r
  have h0 : (∫ t in (0 : ℝ)..1, ((M.cc (lev c t) : ℝ) - 1))
        - A - ∫ t in (0 : ℝ)..1, ((M.qcc I (lev c t) : ℝ) - 1)
      = (∫ t in (0 : ℝ)..1, ((M.cc (lev c t) : ℝ) - M.qcc I (lev c t))) - A := by
    have := intervalIntegral.integral_sub (ic (fun S => (M.cc S : ℝ) - 1) 0 1)
      (ic (fun S => (M.qcc I S : ℝ) - 1) 0 1)
    have e : ∫ t in (0 : ℝ)..1, ((M.cc (lev c t) : ℝ) - M.qcc I (lev c t))
        = ∫ t in (0 : ℝ)..1, (((M.cc (lev c t) : ℝ) - 1) - ((M.qcc I (lev c t) : ℝ) - 1)) := by
      congr 1; funext t; ring
    rw [e, this]; ring
  rw [h0, ← intervalIntegral.integral_add_adjacent_intervals
    (ic (fun S => (M.cc S : ℝ) - M.qcc I S) 0 u) (ic (fun S => (M.cc S : ℝ) - M.qcc I S) u 1),
    intervalIntegral.integral_sub (ic (fun S => (M.cc S : ℝ)) 0 u) (ic (fun S => (M.qcc I S : ℝ)) 0 u)]
  set X1 := ∫ t in (0 : ℝ)..u, (M.cc (lev c t) : ℝ) with hX1
  set X3 := ∫ t in (0 : ℝ)..u, (M.qcc I (lev c t) : ℝ) with hX3
  set X4 := ∫ t in u..1, ((M.cc (lev c t) : ℝ) - M.qcc I (lev c t)) with hX4
  set m := ∫ t in (0 : ℝ)..u, Ex t fun S => (M.cc S : ℝ) with hm
  have b1 : |X1 - m| ≤ ∫ t in (0 : ℝ)..u, |(M.cc (lev c t) : ℝ) - Ex t fun S => (M.cc S : ℝ)| := by
    rw [hX1, hm, ← intervalIntegral.integral_sub (ic (fun S => (M.cc S : ℝ)) 0 u) (ii _ 0 u)]
    exact intervalIntegral.abs_integral_le_integral_abs hu
  have b3 : 0 ≤ X3 := intervalIntegral.integral_nonneg hu fun t _ => Nat.cast_nonneg _
  have b3' : X3 ≤ u * ncl r := by
    have h1 : ∀ t ∈ Icc (0 : ℝ) u, (M.qcc I (lev c t) : ℝ) ≤ ncl r := fun t _ => by
      refine Nat.cast_le.2 ?_
      rw [← cc_inner_of_tight hK hr]
      exact cc_anti Finset.subset_union_right
    have := intervalIntegral.integral_mono_on hu (ic (fun S => (M.qcc I S : ℝ)) 0 u)
      intervalIntegrable_const h1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this
  have b4 : 0 ≤ X4 := by
    refine intervalIntegral.integral_nonneg hu1 fun t _ => sub_nonneg.2 (Nat.cast_le.2 ?_)
    exact cc_anti Finset.subset_union_left
  have b4' : X4 ≤ ∫ t in u..1, (M.pieces r (lev c t) : ℝ) := by
    refine intervalIntegral.integral_mono_on hu1 (ic (fun S => (M.cc S : ℝ) - M.qcc I S) u 1)
      (ic (fun S => (M.pieces r S : ℝ)) u 1) fun t _ => ?_
    have h1 := cc_compare hK hr (lev c t)
    have h2 : M.cc (lev c t) ≤ M.qcc (M.inner r) (lev c t) + M.pieces r (lev c t) := by
      unfold pieces qcc; omega
    have : (M.cc (lev c t) : ℝ) ≤ M.qcc I (lev c t) + M.pieces r (lev c t) := by exact_mod_cast h2
    linarith
  obtain ⟨c1, c2⟩ := abs_le.1 b1
  obtain ⟨c3, c4⟩ := abs_le.1 (le_refl |m - A|)
  rw [abs_le]
  constructor <;> linarith

end MGraph

/-- Error in the `L^P` estimate. -/
noncomputable def err4 (P d : ℕ) : ℝ :=
  d * uu P d * (d : ℝ) ^ (-(1 / P : ℝ)) + 40 * P / KK d + err2 P d + 2 * uu P d

lemma tendsto_err4 {P : ℕ} (hP : 1 ≤ P) : Tendsto (err4 P) atTop (𝓝 0) := by
  have hP0 : (0 : ℝ) < 1 / P := by positivity
  have h1 : Tendsto (fun d : ℕ => (d : ℝ) * uu P d * (d : ℝ) ^ (-(1 / P : ℝ))) atTop (𝓝 0) := by
    have a1 := ((isLittleO_log_rpow_atTop hP0).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (4 * P : ℝ)
    rw [mul_zero] at a1
    refine a1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    rw [mul_uu P hd, Real.rpow_neg (Nat.cast_nonneg _)]
    simp only [Function.comp]; ring
  have h2 : Tendsto (fun d => (40 * P : ℝ) / KK d) atTop (𝓝 0) := tendsto_KK.const_div_atTop _
  have h := ((h1.add h2).add (tendsto_err2 hP)).add ((tendsto_uu P).const_mul 2)
  simp only [mul_zero, add_zero] at h
  exact h

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The random variable of Theorem 1, written with Kruskal's integrals. -/
lemma separation_ae (hG : G.Connected) {d : ℕ} (hd : 1 ≤ d) {r : Setoid V}
    (hr : (ofGraph G).Tight (KK d) r) (A : ℝ) :
    (fun c => minTreeCost G c - A - quotientCost G r c) =ᵐ[uniformCosts G]
      fun c => (∫ t in (0 : ℝ)..1, (((ofGraph G).cc (lev c t) : ℝ) - 1)) - A
        - ∫ t in (0 : ℝ)..1, (((ofGraph G).qcc ((ofGraph G).inner r) (lev c t) : ℝ) - 1) := by
  filter_upwards [ae_unif (E := G.edgeSet)] with c hc
  rw [minTreeCost_eq hG (fun e => (hc e).1) (fun e => (hc e).2),
    quotientCost_eq hG (KK_pos hd) hr (fun e => (hc e).1) (fun e => (hc e).2)]
  rfl

lemma measurable_level {E : Type*} [Fintype E] (Φ : Finset E → ℝ) :
    AEStronglyMeasurable (fun c => ∫ t in (0 : ℝ)..1, Φ (lev c t)) (unif E) :=
  (swap_lev (g := fun S _ => Φ S) (fun _ => continuous_const) le_rfl zero_le_one
    le_rfl).1.aestronglyMeasurable

lemma blockData_of_blocks [Nonempty V] {d : ℕ} {r : Setoid V}
    (hr : IsBlockPartition G (KK d) r) : MGraph.BlockData (ofGraph G) d r := by
  refine ⟨tight_of_blocks hr, ?_⟩
  have h : (ofGraph G).nout r + KK d ≤ KK d * MGraph.ncl r := reached_few hr.1
  exact (Nat.le_add_right _ _).trans h

lemma separation_good (hG : G.Connected) {P d : ℕ} (hP : 2 ≤ P) (hg : Good P d)
    (hd : d ≤ G.minDegree) {r : Setoid V} (hr : IsBlockPartition G (KK d) r) :
    eLpNorm (fun c => minTreeCost G c - (Fintype.card V : ℝ) / d * localConstant G d
          - quotientCost G r c) P (uniformCosts G)
      ≤ ENNReal.ofReal (err4 P d * ((Fintype.card V : ℝ) / d)) := by
  have := hG.nonempty
  have hb := blockData_of_blocks hr
  have hdeg : ∀ v, d ≤ (ofGraph G).deg v := fun v => hd.trans (minDegree_le G v)
  have hS := MGraph.smallCut_of_deg ofGraph_simple hdeg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hg.1
  have hcn : (d : ℝ) ≤ Fintype.card V := by exact_mod_cast (MGraph.card_gt hg.1 hS).le
  have hu := uu_nonneg P d
  have hP0 : (0 : ℝ) < P := by positivity
  have hP1 : (1 : ℝ≥0∞) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
  rw [eLpNorm_congr_ae (separation_ae hG hg.1 hb.tight _)]
  set A := (Fintype.card V : ℝ) / d * localConstant G d with hA
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnd : 0 ≤ n / d := by positivity
  set F1 : (G.edgeSet → ℝ) → ℝ := fun c => ∫ t in (0 : ℝ)..uu P d,
    |((ofGraph G).cc (lev c t) : ℝ) - Ex t fun S => ((ofGraph G).cc S : ℝ)| with hF1
  set F2 : (G.edgeSet → ℝ) → ℝ := fun c => ∫ t in uu P d..1,
    ((ofGraph G).pieces r (lev c t) : ℝ) with hF2
  set C : ℝ := |(∫ t in (0 : ℝ)..uu P d, Ex t fun S => ((ofGraph G).cc S : ℝ)) - A|
    + uu P d * MGraph.ncl r with hC
  have hC0 : 0 ≤ C := by positivity
  have hC1 : C ≤ n / d * err2 P d + 2 * uu P d * (n / d) := by
    have h1 := small_typed hg hd
    have h2 := (hb.count hg hS).2.1
    have h3 : (MGraph.ncl r : ℝ) ≤ 2 * (n / d) := by
      rw [← mul_div_assoc, le_div_iff₀ hd0]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hu
    rw [hC]; linarith
  have m1 : AEStronglyMeasurable F1 (unif G.edgeSet) :=
    (swap_lev (g := fun S t => |((ofGraph G).cc S : ℝ) - Ex t fun S => ((ofGraph G).cc S : ℝ)|)
      (fun S => (continuous_const.sub (continuous_Ex _)).abs) le_rfl hu
      hg.2.1.le).1.aestronglyMeasurable
  have m2 : AEStronglyMeasurable F2 (unif G.edgeSet) :=
    (swap_lev (g := fun S _ => ((ofGraph G).pieces r S : ℝ)) (fun _ => continuous_const) hu
      hg.2.1.le le_rfl).1.aestronglyMeasurable
  have m3 : AEStronglyMeasurable (fun _ : G.edgeSet → ℝ => C) (unif G.edgeSet) :=
    aestronglyMeasurable_const
  have n1 : eLpNorm F1 P (unif G.edgeSet)
      ≤ ENNReal.ofReal (d * uu P d * (d : ℝ) ^ (-(1 / P : ℝ)) * (n / d)) := by
    refine (MGraph.fluct_moment hP hu hg.2.1.le).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : n ^ (-(1 / P : ℝ)) ≤ (d : ℝ) ^ (-(1 / P : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hd0 hcn (neg_nonpos.2 (by positivity))
    calc uu P d * (n * n ^ (-(1 / P : ℝ))) ≤ uu P d * (n * (d : ℝ) ^ (-(1 / P : ℝ))) := by gcongr
      _ = _ := by field_simp
  have n2 : eLpNorm F2 P (unif G.edgeSet) ≤ ENNReal.ofReal (40 * P / KK d * (n / d)) := by
    refine (MGraph.pieces_Lp (KK_pos hg.1) hb.tight (by omega) hu hg.2.1
      (Q := 20 * (n / d)) (by positivity)
      (MGraph.pieces_moment (by omega) hg hS hb)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring
  have n3 : eLpNorm (fun _ : G.edgeSet → ℝ => C) P (unif G.edgeSet) ≤ ENNReal.ofReal C := by
    refine eLpNorm_le_of_moment (by omega) m3 hC0 (fun _ => hC0) (integrable_const _) ?_
    simp
  have m0 : AEStronglyMeasurable (fun c => (∫ t in (0 : ℝ)..1, (((ofGraph G).cc (lev c t) : ℝ) - 1))
      - A - ∫ t in (0 : ℝ)..1, (((ofGraph G).qcc ((ofGraph G).inner r) (lev c t) : ℝ) - 1))
      (unif G.edgeSet) :=
    ((measurable_level fun S => ((ofGraph G).cc S : ℝ) - 1).sub aestronglyMeasurable_const).sub
      (measurable_level fun S => ((ofGraph G).qcc ((ofGraph G).inner r) S : ℝ) - 1)
  have step1 : eLpNorm (fun c => (∫ t in (0 : ℝ)..1, (((ofGraph G).cc (lev c t) : ℝ) - 1)) - A
        - ∫ t in (0 : ℝ)..1, (((ofGraph G).qcc ((ofGraph G).inner r) (lev c t) : ℝ) - 1))
        P (uniformCosts G)
      ≤ eLpNorm (F1 + F2 + fun _ => C) P (unif G.edgeSet) := by
    refine eLpNorm_mono_real m0 fun c => ?_
    rw [Real.norm_eq_abs]
    exact MGraph.separation_pointwise (KK_pos hg.1) hb.tight hu hg.2.1.le A c
  refine step1.trans ((eLpNorm_add_le hP1).trans
    ((add_le_add ((eLpNorm_add_le hP1).trans (add_le_add n1 n2)) n3).trans ?_))
  have p1 : 0 ≤ d * uu P d * (d : ℝ) ^ (-(1 / P : ℝ)) * (n / d) := by positivity
  have p2 : 0 ≤ 40 * P / KK d * (n / d) := by positivity
  rw [← ENNReal.ofReal_add p1 p2, ← ENNReal.ofReal_add (add_nonneg p1 p2) hC0]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold err4
  linarith

/-- A crude bound, for the values of `d` which are not covered above. -/
lemma separation_crude (hG : G.Connected) {P d : ℕ} (hP : 1 ≤ P) (hd1 : 1 ≤ d)
    (hd : d ≤ G.minDegree) {r : Setoid V} (hr : IsBlockPartition G (KK d) r) :
    eLpNorm (fun c => minTreeCost G c - (Fintype.card V : ℝ) / d * localConstant G d
          - quotientCost G r c) P (uniformCosts G)
      ≤ ENNReal.ofReal ((2 * d + zeta3) * ((Fintype.card V : ℝ) / d)) := by
  have := hG.nonempty
  have hb := blockData_of_blocks hr
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hz := zeta3_nonneg
  rw [eLpNorm_congr_ae (separation_ae hG hd1 hb.tight _)]
  obtain ⟨-, -, a3, a4⟩ := localConstant_bounds hd1 hd (X := 0) le_rfl
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have key : ∀ (Ψ : Finset G.edgeSet → ℕ), (∀ S, 1 ≤ Ψ S) → (∀ S, Ψ S ≤ Fintype.card V) →
      ∀ c, 0 ≤ ∫ t in (0 : ℝ)..1, ((Ψ (lev c t) : ℝ) - 1) ∧
        ∫ t in (0 : ℝ)..1, ((Ψ (lev c t) : ℝ) - 1) ≤ n := by
    intro Ψ h1 h2 c
    have h1' : ∀ S, (1 : ℝ) ≤ Ψ S := fun S => by exact_mod_cast h1 S
    have h2' : ∀ S, (Ψ S : ℝ) ≤ n := fun S => Nat.cast_le.2 (h2 S)
    refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t _ => sub_nonneg.2 (h1' _), ?_⟩
    have := intervalIntegral.integral_mono_on zero_le_one
      (ii_lev (g := fun S _ => (Ψ S : ℝ) - 1) (fun _ => continuous_const) c 0 1)
      (intervalIntegrable_const (c := n)) fun t _ => by linarith [h2' (lev c t)]
    simpa using this
  have m0 : AEStronglyMeasurable (fun c => (∫ t in (0 : ℝ)..1, (((ofGraph G).cc (lev c t) : ℝ) - 1))
      - n / d * localConstant G d
      - ∫ t in (0 : ℝ)..1, (((ofGraph G).qcc ((ofGraph G).inner r) (lev c t) : ℝ) - 1))
      (unif G.edgeSet) :=
    ((measurable_level fun S => ((ofGraph G).cc S : ℝ) - 1).sub aestronglyMeasurable_const).sub
      (measurable_level fun S => ((ofGraph G).qcc ((ofGraph G).inner r) S : ℝ) - 1)
  have hC0 : 0 ≤ (2 * d + zeta3) * (n / d) := by positivity
  refine le_trans (b := eLpNorm (fun _ => (2 * d + zeta3) * (n / d)) P (unif G.edgeSet)) ?_ ?_
  · refine eLpNorm_mono_real m0 fun c => ?_
    obtain ⟨b1, b2⟩ := key (ofGraph G).cc (fun S => MGraph.cc_pos S) (fun S => MGraph.cc_le_card S) c
    obtain ⟨b3, b4⟩ := key ((ofGraph G).qcc ((ofGraph G).inner r)) (fun S => MGraph.cc_pos _)
      (fun S => MGraph.cc_le_card _) c
    have b5 : 0 ≤ n / d * localConstant G d := by positivity
    have b6 : n / d * localConstant G d ≤ n / d * zeta3 := by gcongr
    have b7 : (2 * d + zeta3) * (n / d) = 2 * n + n / d * zeta3 := by field_simp
    rw [b7, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · refine eLpNorm_le_of_moment hP aestronglyMeasurable_const hC0 (fun _ => hC0)
      (integrable_const _) ?_
    simp

end

/-- **Theorem 1.** -/
theorem separation : Separation.{u} := by
  intro p hp
  let P : ℕ := ⌈p⌉₊ + 1
  have hP2 : 2 ≤ P := by
    have : 1 ≤ ⌈p⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
    show 2 ≤ ⌈p⌉₊ + 1
    omega
  have hpP : ENNReal.ofReal p ≤ (P : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ((Nat.le_ceil p).trans ?_)
    show (⌈p⌉₊ : ℝ) ≤ ((⌈p⌉₊ + 1 : ℕ) : ℝ)
    push_cast; linarith
  have hz := zeta3_nonneg
  refine ⟨fun d => if Good P d then |err4 P d| + 2 * |err3 d| else 2 * d + zeta3, ?_, ?_⟩
  · have h1 : Tendsto (fun d => |err4 P d| + 2 * |err3 d|) atTop (𝓝 0) := by
      simpa using (tendsto_err4 (by omega : 1 ≤ P)).abs.add (tendsto_err3.abs.const_mul 2)
    refine h1.congr' ?_
    filter_upwards [eventually_good P] with d hd
    rw [if_pos hd]
  · intro V _ G d r hG hd1 hd hr
    have := hG.nonempty
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hr : IsBlockPartition G (KK d) r := hr
    have hprob : IsProbabilityMeasure (uniformCosts G) :=
      inferInstanceAs (IsProbabilityMeasure (unif G.edgeSet))
    have hnd : 0 ≤ (Fintype.card V : ℝ) / d := by positivity
    have hncl : (Fintype.card (Quotient r) : ℝ) = MGraph.ncl r := by
      unfold MGraph.ncl; congr 1
    rw [hncl]
    dsimp only
    split_ifs with hg
    · constructor
      · refine ((eLpNorm_le_eLpNorm_of_exponent_le hpP).trans
          (separation_good hG hP2 hg hd hr)).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_right ?_ hnd
        linarith [le_abs_self (err4 P d), abs_nonneg (err3 d)]
      · have hdeg : ∀ v, d ≤ (ofGraph G).deg v := fun v => hd.trans (minDegree_le G v)
        have hS := MGraph.smallCut_of_deg ofGraph_simple hdeg
        have h3 := ((blockData_of_blocks hr).count hg hS).1
        have hK : 4 * (KK d : ℝ) ≤ d := by exact_mod_cast hg.2.2
        have hy : (0 : ℝ) < 1 - 2 * (KK d / d) := by
          have : (KK d : ℝ) / d ≤ 1 / 4 := by rw [div_le_iff₀ hd0]; linarith
          linarith
        have h4 : (MGraph.ncl r : ℝ) ≤ Fintype.card V / d * (1 / (1 - 2 * (KK d / d))) := by
          rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
          have : (d : ℝ) * (1 - 2 * (KK d / d)) = d - 2 * KK d := by field_simp
          rw [this]; linarith
        have h5 : 1 / (1 - 2 * (KK d / d : ℝ)) = 1 + 2 * err3 d := by unfold err3; ring
        rw [h5, mul_comm] at h4
        refine h4.trans (mul_le_mul_of_nonneg_right ?_ hnd)
        linarith [le_abs_self (err3 d), abs_nonneg (err4 P d)]
    · constructor
      · exact (eLpNorm_le_eLpNorm_of_exponent_le hpP).trans
          (separation_crude hG (by omega) hd1 hd hr)
      · have h1 : (MGraph.ncl r : ℝ) ≤ Fintype.card V := by
          refine Nat.cast_le.2 ?_
          exact Fintype.card_le_of_surjective (Quotient.mk r) Quotient.mk_surjective
        have h2 : (Fintype.card V : ℝ) = d * (Fintype.card V / d) := by field_simp
        calc (MGraph.ncl r : ℝ) ≤ Fintype.card V := h1
          _ = d * (Fintype.card V / d) := h2
          _ ≤ (1 + (2 * d + zeta3)) * (Fintype.card V / d) :=
              mul_le_mul_of_nonneg_right (by linarith) hnd

end SpanningTree
