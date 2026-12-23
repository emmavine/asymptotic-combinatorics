module

public import RuskeySavage.Ordering.ActivatingSquares
public import RuskeySavage.Foundations.Brouwer.L1Ball

@[expose] public section

/-!
# A consistent optimum: the fixed point

At fixed `α` the linear program has the variables `x = (z, f, B)`. No lexicographic maximum and no
elimination of variables is used: the feasible set is lower semicontinuous in `α` thanks to the trivial
solution (`shrink`), the objective `∑ z - ε ∑ z²` has a unique optimal `z`, Brouwer gives `z = μ α`, and
`ε → 0` by compactness.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Ranks

open Finset SimpleGraph RuskeySavage Filter Topology

noncomputable section

variable {n : ℕ}

/-- The data of the program. `ρ` is the parameter of the reserve, `τ` the one of the program. -/
structure Prog (n : ℕ) where
  M : Finset (Sym2 (V n))
  hM : IsMaximalMatchingOf (Q n) M
  hn : 3 ≤ n
  ρ : ℝ
  τ : ℝ
  τ_pos : 0 < τ
  τ_le : τ ≤ 1 / 4
  P : Sym2 (V n) → ℝ
  X : Sym2 (V n) → ℝ
  res : ReserveOK M ρ P X

variable (W : Prog n)

abbrev Prog.μ : ℝ := 1 - W.τ

lemma Prog.μ_pos : 0 < W.μ := by unfold Prog.μ; linarith [W.τ_le]

lemma Prog.μ_le : W.μ ≤ 1 := by unfold Prog.μ; linarith [W.τ_pos]

/-- Variables `(z, f, B)`. -/
abbrev Point (n : ℕ) := (Sym2 (V n) → ℝ) × (Sym2 (V n) → ℝ) × (Sym2 (V n) → ℝ)

/-- The constraints of the linear program. -/
structure Feas (a : Sym2 (V n) → ℝ) (x : Point n) : Prop where
  z_nonneg : ∀ e, 0 ≤ x.1 e
  z_le : ∀ e, x.1 e ≤ W.μ * pp W.M e
  f_nonneg : ∀ e, 0 ≤ x.2.1 e
  f_off : ∀ e, e ∉ freeE W.M → x.2.1 e = 0
  B_nonneg : ∀ e, 0 ≤ x.2.2 e
  B_le : ∀ e, x.2.2 e ≤ W.τ * W.P e
  deg : ∀ v, wdeg x.2.1 v + wdeg x.2.2 v + wdeg x.1 v
    = W.μ * wdeg (F W.M a) v + W.τ * wdeg W.X v
  low : ∀ v, W.τ * wdeg W.P v ≤ wdeg x.2.2 v + wdeg x.1 v + W.μ * wdeg (G0 W.M) v

/-- The trivial solution. -/
def triv (a : Sym2 (V n) → ℝ) : Point n :=
  (0, fun e => W.μ * F W.M a e + W.τ * (W.X e - W.P e), fun e => W.τ * W.P e)

/-- A point of `K(a')` moved to `K(a)`. -/
def shrink (a a' : Sym2 (V n) → ℝ) (t : ℝ) (x : Point n) : Point n :=
  (fun e => t * x.1 e,
   fun e => t * x.2.1 e + (1 - t) * (W.τ * (W.X e - W.P e))
     + W.μ * (F W.M a e - t * F W.M a' e),
   fun e => t * x.2.2 e + (1 - t) * (W.τ * W.P e))

lemma wdeg_zero' (v : V n) : wdeg (fun _ : Sym2 (V n) => (0 : ℝ)) v = 0 := by simp [wdeg]

lemma wdeg_sub (Y Z : Sym2 (V n) → ℝ) (v : V n) :
    wdeg (fun e => Y e - Z e) v = wdeg Y v - wdeg Z v := sum_sub_distrib _ _

lemma shrink_feas {a a' : Sym2 (V n) → ℝ} (ha : InBox W.M a) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (ht : ∀ e, t * F W.M a' e ≤ F W.M a e) {x : Point n} (hx : Feas W a' x) :
    Feas W a (shrink W a a' t x) := by
  have μ0 := W.μ_pos.le
  have τ0 := W.τ_pos.le
  have h1t : (0 : ℝ) ≤ 1 - t := by linarith
  refine ⟨fun e => mul_nonneg t0 (hx.z_nonneg e), fun e => ?_, fun e => ?_, fun e he => ?_,
    fun e => ?_, fun e => ?_, fun v => ?_, fun v => ?_⟩
  · exact (mul_le_of_le_one_left (hx.z_nonneg e) t1).trans (hx.z_le e)
  · exact add_nonneg (add_nonneg (mul_nonneg t0 (hx.f_nonneg e))
      (mul_nonneg h1t (mul_nonneg τ0 (sub_nonneg.2 (W.res.le e)))))
      (mul_nonneg μ0 (sub_nonneg.2 (ht e)))
  · simp only [shrink, hx.f_off e he, W.res.X_weight.off e he, W.res.P_weight.off e he,
      F_off W.hM he]
    ring
  · exact add_nonneg (mul_nonneg t0 (hx.B_nonneg e))
      (mul_nonneg h1t (mul_nonneg τ0 (W.res.P_weight.nonneg e)))
  · have := mul_le_mul_of_nonneg_left (hx.B_le e) t0
    simp only [shrink]
    linarith
  · have h := congrArg (t * ·) (hx.deg v)
    simp only [shrink, wdeg_add, wdeg_smul, wdeg_sub] at h ⊢
    linear_combination h
  · have h := mul_le_mul_of_nonneg_left (hx.low v) t0
    have hG : 0 ≤ W.μ * wdeg (G0 W.M) v :=
      mul_nonneg μ0 (sum_nonneg fun _ _ => G0_nonneg W.hn _)
    have h' : W.τ * wdeg W.P v ≤ W.τ * wdeg W.P v + W.μ * wdeg (G0 W.M) v := by linarith
    have h'' := mul_le_mul_of_nonneg_left h' h1t
    simp only [shrink, wdeg_add, wdeg_smul]
    nlinarith [h, h'']

lemma triv_feas {a : Sym2 (V n) → ℝ} (ha : InBox W.M a) : Feas W a (triv W a) := by
  have μ0 := W.μ_pos.le
  have τ0 := W.τ_pos.le
  refine ⟨fun _ => le_rfl, fun e => mul_nonneg μ0 (pp_nonneg W.hn e), fun e => ?_, fun e he => ?_,
    fun e => mul_nonneg τ0 (W.res.P_weight.nonneg e), fun _ => le_rfl, fun v => ?_, fun v => ?_⟩
  · exact add_nonneg (mul_nonneg μ0 (F_nonneg W.hn ha e))
      (mul_nonneg τ0 (sub_nonneg.2 (W.res.le e)))
  · simp only [triv, W.res.X_weight.off e he, W.res.P_weight.off e he, F_off W.hM he]
    ring
  · have h0 : wdeg (triv W a).1 v = 0 := wdeg_zero' v
    rw [h0]
    simp only [triv, wdeg_add, wdeg_smul, wdeg_sub]
    ring
  · have h0 : wdeg (triv W a).1 v = 0 := wdeg_zero' v
    rw [h0]
    simp only [triv, wdeg_smul]
    have hG : 0 ≤ W.μ * wdeg (G0 W.M) v :=
      mul_nonneg μ0 (sum_nonneg fun _ _ => G0_nonneg W.hn _)
    linarith

/-! ## Topology -/

lemma continuous_wdeg {Z : Type*} [TopologicalSpace Z] {g : Z → Sym2 (V n) → ℝ}
    (hg : Continuous g) (v : V n) : Continuous fun z => wdeg (g z) v :=
  continuous_finsetSum _ fun _ _ => (continuous_apply _).comp hg

lemma continuous_F (M : Finset (Sym2 (V n))) (e : Sym2 (V n)) :
    Continuous fun a : Sym2 (V n) → ℝ => F M a e := by
  unfold F beta
  exact continuous_finsetSum _ fun t _ =>
    (continuous_const.sub ((continuous_apply _).div_const _)).mul continuous_const

lemma continuous_Fv (M : Finset (Sym2 (V n))) :
    Continuous fun a : Sym2 (V n) → ℝ => F M a :=
  continuous_pi fun e => continuous_F M e

lemma isClosed_feas :
    IsClosed {q : (Sym2 (V n) → ℝ) × Point n | Feas W q.1 q.2} := by
  have h : {q : (Sym2 (V n) → ℝ) × Point n | Feas W q.1 q.2} =
      (⋂ e, {q | 0 ≤ q.2.1 e}) ∩ (⋂ e, {q | q.2.1 e ≤ W.μ * pp W.M e}) ∩
      (⋂ e, {q | 0 ≤ q.2.2.1 e}) ∩ (⋂ e, ⋂ (_ : e ∉ freeE W.M), {q | q.2.2.1 e = 0}) ∩
      (⋂ e, {q | 0 ≤ q.2.2.2 e}) ∩ (⋂ e, {q | q.2.2.2 e ≤ W.τ * W.P e}) ∩
      (⋂ v, {q | wdeg q.2.2.1 v + wdeg q.2.2.2 v + wdeg q.2.1 v
        = W.μ * wdeg (F W.M q.1) v + W.τ * wdeg W.X v}) ∩
      (⋂ v, {q | W.τ * wdeg W.P v ≤
        wdeg q.2.2.2 v + wdeg q.2.1 v + W.μ * wdeg (G0 W.M) v}) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨⟨⟨h.z_nonneg, h.z_le⟩, h.f_nonneg⟩, h.f_off⟩, h.B_nonneg⟩, h.B_le⟩, h.deg⟩,
        h.low⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have cz : ∀ e : Sym2 (V n), Continuous fun q : (Sym2 (V n) → ℝ) × Point n => q.2.1 e :=
    fun e => (continuous_apply e).comp (continuous_fst.comp continuous_snd)
  have cf : ∀ e : Sym2 (V n), Continuous fun q : (Sym2 (V n) → ℝ) × Point n => q.2.2.1 e :=
    fun e => (continuous_apply e).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have cB : ∀ e : Sym2 (V n), Continuous fun q : (Sym2 (V n) → ℝ) × Point n => q.2.2.2 e :=
    fun e => (continuous_apply e).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have dz : ∀ v : V n, Continuous fun q : (Sym2 (V n) → ℝ) × Point n => wdeg q.2.1 v :=
    fun v => continuous_finsetSum _ fun _ _ => cz _
  have df : ∀ v : V n, Continuous fun q : (Sym2 (V n) → ℝ) × Point n => wdeg q.2.2.1 v :=
    fun v => continuous_finsetSum _ fun _ _ => cf _
  have dB : ∀ v : V n, Continuous fun q : (Sym2 (V n) → ℝ) × Point n => wdeg q.2.2.2 v :=
    fun v => continuous_finsetSum _ fun _ _ => cB _
  have dF : ∀ v : V n, Continuous fun q : (Sym2 (V n) → ℝ) × Point n => wdeg (F W.M q.1) v :=
    fun v => continuous_wdeg ((continuous_Fv W.M).comp continuous_fst) v
  rw [h]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
    (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact isClosed_iInter fun e => isClosed_le continuous_const (cz e)
  · exact isClosed_iInter fun e => isClosed_le (cz e) continuous_const
  · exact isClosed_iInter fun e => isClosed_le continuous_const (cf e)
  · exact isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_eq (cf e) continuous_const
  · exact isClosed_iInter fun e => isClosed_le continuous_const (cB e)
  · exact isClosed_iInter fun e => isClosed_le (cB e) continuous_const
  · exact isClosed_iInter fun v => isClosed_eq (((df v).add (dB v)).add (dz v))
      ((continuous_const.mul (dF v)).add continuous_const)
  · exact isClosed_iInter fun v => isClosed_le continuous_const
      (((dB v).add (dz v)).add continuous_const)

lemma wdeg_X_le (v : V n) : wdeg W.X v ≤ 2 := by
  rw [W.res.deg_eq v]
  have : bdem W.M v ≤ 2 := by unfold bdem; omega
  exact_mod_cast this

lemma wdeg_F0_le (v : V n) : wdeg (F W.M 0) v ≤ 2 := by
  have h := wdeg_base W.hM W.hn v
  have hG : 0 ≤ wdeg (G0 W.M) v := sum_nonneg fun _ _ => G0_nonneg W.hn _
  have : (bdem W.M v : ℝ) ≤ 2 := by
    have : bdem W.M v ≤ 2 := by unfold bdem; omega
    exact_mod_cast this
  linarith

/-- All feasible points are in one box. -/
lemma feas_bound {a : Sym2 (V n) → ℝ} (ha : InBox W.M a) {x : Point n} (hx : Feas W a x) :
    x ∈ Set.Icc (0 : Point n) (fun _ => 4, fun _ => 4, fun _ => 4) := by
  have μ0 := W.μ_pos.le
  have τ0 := W.τ_pos.le
  have τ1 : W.τ ≤ 1 := by linarith [W.τ_le]
  refine ⟨⟨hx.z_nonneg, hx.f_nonneg, hx.B_nonneg⟩, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · refine (hx.z_le e).trans ?_
    have := mul_le_mul W.μ_le (pp_le_one W.hn (M := W.M) e) (pp_nonneg W.hn e) zero_le_one
    linarith
  · induction e using Sym2.ind with
    | h u v =>
      have h1 : x.2.1 s(u, v) ≤ wdeg x.2.1 u :=
        single_le_sum (f := fun w => x.2.1 s(u, w)) (fun _ _ => hx.f_nonneg _) (mem_univ v)
      have h2 : 0 ≤ wdeg x.2.2 u := sum_nonneg fun _ _ => hx.B_nonneg _
      have h3 : 0 ≤ wdeg x.1 u := sum_nonneg fun _ _ => hx.z_nonneg _
      have h4 := hx.deg u
      have h5 : wdeg (F W.M a) u ≤ 2 :=
        (wdeg_le_wdeg (fun e => F_le_zero W.hn ha e) u).trans (wdeg_F0_le W u)
      have h6 : 0 ≤ wdeg (F W.M a) u := sum_nonneg fun _ _ => F_nonneg W.hn ha _
      have h7 := mul_le_mul W.μ_le h5 h6 zero_le_one
      have h8 := mul_le_mul τ1 (wdeg_X_le W u) (W.res.X_weight.wdeg_nonneg u) zero_le_one
      change x.2.1 s(u, v) ≤ 4
      linarith
  · induction e using Sym2.ind with
    | h u v =>
      have h1 := (W.res.X_weight.le_wdeg u v).trans (wdeg_X_le W u)
      have h2 := mul_le_mul τ1 (W.res.le s(u, v)) (W.res.P_weight.nonneg _) zero_le_one
      have h3 := hx.B_le s(u, v)
      change x.2.2 s(u, v) ≤ 4
      linarith

/-! ## The regularized objective -/

/-- `∑ z - ε ∑ z²`. -/
def obj (ε : ℝ) (x : Point n) : ℝ := ∑ e, x.1 e - ε * ∑ e, x.1 e ^ 2

lemma tendsto_obj {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {x : ι → Point n} {e : ℝ} {y : Point n}
    (hε : Tendsto ε l (𝓝 e)) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun k => obj (ε k) (x k)) l (𝓝 (obj e y)) := by
  have cz : ∀ i : Sym2 (V n), Tendsto (fun k => (x k).1 i) l (𝓝 (y.1 i)) := fun i =>
    tendsto_pi_nhds.1 ((continuous_fst.tendsto y).comp hx) i
  unfold obj
  exact (tendsto_finsetSum _ fun i _ => cz i).sub
    (hε.mul (tendsto_finsetSum _ fun i _ => (cz i).pow 2))

lemma continuous_obj (ε : ℝ) : Continuous fun x : Point n => obj ε x :=
  continuous_iff_continuousAt.2 fun _ => tendsto_obj tendsto_const_nhds tendsto_id

def IsOpt (ε : ℝ) (a : Sym2 (V n) → ℝ) (x : Point n) : Prop :=
  Feas W a x ∧ ∀ x', Feas W a x' → obj ε x' ≤ obj ε x

lemma isClosed_box : IsClosed {a : Sym2 (V n) → ℝ | InBox W.M a} := by
  have : {a : Sym2 (V n) → ℝ | InBox W.M a} = Set.Icc 0 (pp W.M) := by
    ext a
    exact ⟨fun h => ⟨fun e => (h e).1, fun e => (h e).2⟩, fun h e => ⟨h.1 e, h.2 e⟩⟩
  rw [this]
  exact isClosed_Icc

/-- The factor of `shrink`. -/
def tf (a a' : Sym2 (V n) → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun e => if F W.M a' e = 0 then 1 else min 1 (F W.M a e / F W.M a' e)

lemma tf_le_one (a a' : Sym2 (V n) → ℝ) : tf W a a' ≤ 1 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (Sym2 (V n)))
  refine (inf'_le _ (mem_univ e)).trans ?_
  split_ifs
  exacts [le_rfl, min_le_left _ _]

lemma tf_nonneg {a a' : Sym2 (V n) → ℝ} (ha : InBox W.M a) (ha' : InBox W.M a') :
    0 ≤ tf W a a' := by
  refine le_inf' _ _ fun e _ => ?_
  split_ifs
  exacts [zero_le_one, le_min zero_le_one (div_nonneg (F_nonneg W.hn ha e) (F_nonneg W.hn ha' e))]

lemma tf_mul {a a' : Sym2 (V n) → ℝ} (ha : InBox W.M a) (ha' : InBox W.M a') (e : Sym2 (V n)) :
    tf W a a' * F W.M a' e ≤ F W.M a e := by
  by_cases h : F W.M a' e = 0
  · rw [h, mul_zero]; exact F_nonneg W.hn ha e
  · have hp : 0 < F W.M a' e := lt_of_le_of_ne (F_nonneg W.hn ha' e) (Ne.symm h)
    have : tf W a a' ≤ F W.M a e / F W.M a' e := by
      refine (inf'_le _ (mem_univ e)).trans ?_
      rw [if_neg h]; exact min_le_right _ _
    exact (le_div_iff₀ hp).1 this

lemma tendsto_tf {a' : Sym2 (V n) → ℝ} {u : ℕ → Sym2 (V n) → ℝ} (hu : Tendsto u atTop (𝓝 a')) :
    Tendsto (fun k => tf W (u k) a') atTop (𝓝 1) := by
  have hc : Continuous fun a => tf W a a' := by
    refine Continuous.finset_inf'_apply univ_nonempty fun e _ => ?_
    split_ifs
    exacts [continuous_const, continuous_const.min ((continuous_F W.M e).div_const _)]
  have h1 : tf W a' a' = 1 := by
    refine le_antisymm (tf_le_one W _ _) (le_inf' _ _ fun e _ => ?_)
    split_ifs with h
    · exact le_rfl
    · rw [div_self h, min_self]
  have := (hc.tendsto a').comp hu
  rwa [h1] at this

/-- Limits of optimal points are optimal. -/
lemma isOpt_limit {ε : ℕ → ℝ} {a : ℕ → Sym2 (V n) → ℝ} {x : ℕ → Point n} {e0 : ℝ}
    {a0 : Sym2 (V n) → ℝ} {x0 : Point n} (hε : Tendsto ε atTop (𝓝 e0))
    (ha : Tendsto a atTop (𝓝 a0)) (hx : Tendsto x atTop (𝓝 x0)) (hbox : ∀ k, InBox W.M (a k))
    (hopt : ∀ k, IsOpt W (ε k) (a k) (x k)) : InBox W.M a0 ∧ IsOpt W e0 a0 x0 := by
  have hbox0 : InBox W.M a0 :=
    (isClosed_box W).mem_of_tendsto ha (Eventually.of_forall hbox)
  have hfeas : Feas W a0 x0 :=
    (isClosed_feas W).mem_of_tendsto (ha.prodMk_nhds hx)
      (Eventually.of_forall fun k => (hopt k).1)
  refine ⟨hbox0, hfeas, fun x' hx' => ?_⟩
  set y : ℕ → Point n := fun k => shrink W (a k) a0 (tf W (a k) a0) x' with hy
  have hyf : ∀ k, Feas W (a k) (y k) := fun k =>
    shrink_feas W (hbox k) (tf_nonneg W (hbox k) hbox0) (tf_le_one W _ _)
      (tf_mul W (hbox k) hbox0) hx'
  have htf := tendsto_tf W ha
  have hylim : Tendsto y atTop (𝓝 x') := by
    have h1t : Tendsto (fun k => 1 - tf W (a k) a0) atTop (𝓝 0) := by
      have := htf.const_sub 1
      rwa [sub_self] at this
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
    · refine tendsto_pi_nhds.2 fun e => ?_
      have := htf.mul_const (x'.1 e)
      rwa [one_mul] at this
    · refine tendsto_pi_nhds.2 fun e => ?_
      have hF : Tendsto (fun k => F W.M (a k) e) atTop (𝓝 (F W.M a0 e)) :=
        ((continuous_F W.M e).tendsto a0).comp ha
      have := ((htf.mul_const (x'.2.1 e)).add (h1t.mul_const (W.τ * (W.X e - W.P e)))).add
        ((hF.sub (htf.mul_const (F W.M a0 e))).const_mul W.μ)
      simpa using this
    · refine tendsto_pi_nhds.2 fun e => ?_
      have := (htf.mul_const (x'.2.2 e)).add (h1t.mul_const (W.τ * W.P e))
      simpa using this
  have l1 : Tendsto (fun k => obj (ε k) (y k)) atTop (𝓝 (obj e0 x')) := tendsto_obj hε hylim
  have l2 : Tendsto (fun k => obj (ε k) (x k)) atTop (𝓝 (obj e0 x0)) := tendsto_obj hε hx
  exact le_of_tendsto_of_tendsto' l1 l2 fun k => (hopt k).2 _ (hyf k)

/-- The graph of the optimal points, for `ε ∈ [0, 1]`. -/
def graph : Set (ℝ × (Sym2 (V n) → ℝ) × Point n) :=
  {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ InBox W.M q.2.1 ∧ IsOpt W q.1 q.2.1 q.2.2}

lemma isCompact_graph : IsCompact (graph W) := by
  have hbig : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : Sym2 (V n) → ℝ) (fun _ => 1) ×ˢ
      Set.Icc (0 : Point n) (fun _ => 4, fun _ => 4, fun _ => 4))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hbig.of_isClosed_subset (IsSeqClosed.isClosed fun u q hu hq => ?_) ?_
  · have h1 := (continuous_fst.tendsto q).comp hq
    have h2 := ((continuous_fst.comp continuous_snd).tendsto q).comp hq
    have h3 := ((continuous_snd.comp continuous_snd).tendsto q).comp hq
    obtain ⟨hb, ho⟩ := isOpt_limit W h1 h2 h3 (fun k => (hu k).2.1) (fun k => (hu k).2.2)
    exact ⟨isClosed_Icc.mem_of_tendsto h1 (Eventually.of_forall fun k => (hu k).1), hb, ho⟩
  · rintro ⟨ε, a, x⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨fun e => (h2 e).1, fun e => (h2 e).2.trans (pp_le_one W.hn e)⟩,
      feas_bound W h2 h3.1⟩

lemma exists_isOpt (ε : ℝ) {a : Sym2 (V n) → ℝ} (ha : InBox W.M a) : ∃ x, IsOpt W ε a x := by
  have hK : IsCompact {x | Feas W a x} := by
    refine (isCompact_Icc (a := (0 : Point n))
      (b := (fun _ => 4, fun _ => 4, fun _ => 4))).of_isClosed_subset ?_
      fun x hx => feas_bound W ha hx
    exact (isClosed_feas W).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨_, triv_feas W ha⟩ (continuous_obj ε).continuousOn
  exact ⟨x, hx, fun x' hx' => hmax hx'⟩

/-- Strict concavity: the optimal `z` is unique. -/
lemma isOpt_unique {ε : ℝ} (hε : 0 < ε) {a : Sym2 (V n) → ℝ} {x y : Point n}
    (hx : IsOpt W ε a x) (hy : IsOpt W ε a y) : x.1 = y.1 := by
  set m : Point n := (fun e => (x.1 e + y.1 e) / 2, fun e => (x.2.1 e + y.2.1 e) / 2,
    fun e => (x.2.2 e + y.2.2 e) / 2) with hm
  have half : ∀ (Y Z : Sym2 (V n) → ℝ) (v : V n),
      wdeg (fun e => (Y e + Z e) / 2) v = (wdeg Y v + wdeg Z v) / 2 := fun Y Z v => by
    unfold wdeg
    rw [← sum_add_distrib, sum_div]
  have hmf : Feas W a m := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e he => ?_, fun e => ?_, fun e => ?_,
      fun v => ?_, fun v => ?_⟩
    all_goals simp only [hm]
    · linarith [hx.1.z_nonneg e, hy.1.z_nonneg e]
    · linarith [hx.1.z_le e, hy.1.z_le e]
    · linarith [hx.1.f_nonneg e, hy.1.f_nonneg e]
    · rw [hx.1.f_off e he, hy.1.f_off e he]; ring
    · linarith [hx.1.B_nonneg e, hy.1.B_nonneg e]
    · linarith [hx.1.B_le e, hy.1.B_le e]
    · simp only [half]; linarith [hx.1.deg v, hy.1.deg v]
    · simp only [half]; linarith [hx.1.low v, hy.1.low v]
  have key : obj ε m = (obj ε x + obj ε y) / 2 + ε / 4 * ∑ e, (x.1 e - y.1 e) ^ 2 := by
    unfold obj
    simp only [hm, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun e _ => by ring
  have h1 := hx.2 m hmf
  have h2 := hy.2 m hmf
  have h3 : ∑ e, (x.1 e - y.1 e) ^ 2 ≤ 0 := by
    by_contra hc
    have := mul_pos (show 0 < ε / 4 by linarith) (not_le.1 hc)
    linarith
  funext e
  have h4 := (sum_eq_zero_iff_of_nonneg fun e _ => sq_nonneg (x.1 e - y.1 e)).1
    (le_antisymm h3 (sum_nonneg fun _ _ => sq_nonneg _)) e (mem_univ _)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4)

/-! ## The fixed point -/

/-- For `ε ∈ (0, 1]` there is an optimum with `z = μ α`. -/
lemma exists_fixed {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ a x, InBox W.M a ∧ IsOpt W ε a x ∧ ∀ e, x.1 e = W.μ * a e := by
  classical
  have μ0 := W.μ_pos
  have hsol : ∀ a : Sym2 (V n) → ℝ, ∃ z : Sym2 (V n) → ℝ,
      InBox W.M a → ∃ x, IsOpt W ε a x ∧ x.1 = z := by
    intro a
    by_cases h : InBox W.M a
    · obtain ⟨x, hx⟩ := exists_isOpt W ε h
      exact ⟨x.1, fun _ => ⟨x, hx, rfl⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz using hsol
  have hcont : ContinuousOn z {a | InBox W.M a} := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    set G : Set ((Sym2 (V n) → ℝ) × (Sym2 (V n) → ℝ)) :=
      (fun q : ℝ × (Sym2 (V n) → ℝ) × Point n => (q.2.1, q.2.2.1)) ''
        (graph W ∩ {q | q.1 = ε ∧ q.2.2.1 ∈ C}) with hG
    have hGc : IsCompact G := by
      refine ((isCompact_graph W).inter_right ?_).image ?_
      · exact (isClosed_eq continuous_fst continuous_const).inter
          (hC.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      · exact (continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
    refine ⟨Prod.fst '' G, (hGc.image continuous_fst).isClosed, ?_⟩
    ext a
    constructor
    · rintro ⟨haC, ha⟩
      obtain ⟨x, hx, hxz⟩ := hz a ha
      refine ⟨⟨(a, x.1), ⟨(ε, a, x), ⟨⟨⟨hε.le, hε1⟩, ha, hx⟩, rfl, ?_⟩, rfl⟩, rfl⟩, ha⟩
      change x.1 ∈ C
      rw [hxz]; exact haC
    · rintro ⟨⟨p, ⟨q, ⟨⟨_, hbox, hopt⟩, hqε, hqC⟩, rfl⟩, rfl⟩, ha⟩
      refine ⟨?_, ha⟩
      obtain ⟨x, hx, hxz⟩ := hz _ ha
      rw [hqε] at hopt
      have := isOpt_unique W hε hx hopt
      change z q.2.1 ∈ C
      rw [← hxz, this]; exact hqC
  set clamp : (Sym2 (V n) → ℝ) → Sym2 (V n) → ℝ := fun a e => max 0 (min (a e) (pp W.M e))
    with hclamp
  have hcl : ∀ a, InBox W.M (clamp a) := fun a e =>
    ⟨le_max_left _ _, max_le (pp_nonneg W.hn e) (min_le_right _ _)⟩
  have hclc : Continuous clamp :=
    continuous_pi fun e => continuous_const.max ((continuous_apply e).min continuous_const)
  set N : ℝ := ∑ e, pp W.M e + 1 with hN
  have hN0 : 0 < N := by
    have := sum_nonneg fun e (_ : e ∈ univ) => pp_nonneg (M := W.M) W.hn e
    linarith
  set Φ : (Sym2 (V n) → ℝ) → Sym2 (V n) → ℝ := fun a e => z (clamp a) e / W.μ with hΦ
  have hΦbox : ∀ a, InBox W.M (Φ a) := fun a e => by
    obtain ⟨x, hx, hxz⟩ := hz _ (hcl a)
    simp only [hΦ, ← hxz]
    refine ⟨div_nonneg (hx.1.z_nonneg e) μ0.le, ?_⟩
    rw [div_le_iff₀ μ0, mul_comm]
    exact hx.1.z_le e
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun a => z (clamp a) := hcont.comp_continuous hclc hcl
    exact continuous_pi fun e => ((continuous_apply e).comp h1).div_const _
  set g : (Sym2 (V n) → ℝ) → Sym2 (V n) → ℝ := fun y e => Φ (fun e' => N * y e') e / N with hg
  have hgc : Continuous g := by
    refine continuous_pi fun e => Continuous.div_const ?_ _
    exact (continuous_apply e).comp (hΦc.comp
      (continuous_pi fun e' => continuous_const.mul (continuous_apply e')))
  have hmaps : ∀ y, ∑ e, |g y e| ≤ 1 := fun y => by
    have h : ∀ e, |g y e| ≤ pp W.M e / N := fun e => by
      have hb := hΦbox (fun e' => N * y e') e
      simp only [hg]
      rw [abs_of_nonneg (div_nonneg hb.1 hN0.le)]
      exact div_le_div_of_nonneg_right hb.2 hN0.le
    refine (sum_le_sum fun e _ => h e).trans ?_
    rw [← sum_div, div_le_one hN0]
    linarith
  obtain ⟨y, _, hy⟩ := RuskeySavage.Brouwer.ball g hgc.continuousOn (fun y _ => hmaps y)
  set a : Sym2 (V n) → ℝ := fun e => N * y e with ha
  have hfix : Φ a = a := by
    funext e
    have h := congrFun hy e
    simp only [hg] at h
    rw [div_eq_iff hN0.ne'] at h
    rw [h, ha]
    ring
  have habox : InBox W.M a := hfix ▸ hΦbox a
  have hcla : clamp a = a := by
    funext e
    simp only [hclamp]
    rw [min_eq_left (habox e).2, max_eq_right (habox e).1]
  obtain ⟨x, hx, hxz⟩ := hz a habox
  refine ⟨a, x, habox, hx, fun e => ?_⟩
  have h := congrFun hfix e
  simp only [hΦ, hcla] at h
  rw [div_eq_iff μ0.ne'] at h
  rw [hxz, h, mul_comm]

/-- **The lemma on a consistent optimum** without the forest: an optimum of the program with `z = μ α`. -/
theorem exists_optimum :
    ∃ a x, InBox W.M a ∧ Feas W a x ∧ (∀ e, x.1 e = W.μ * a e) ∧
      ∀ x', Feas W a x' → ∑ e, x'.1 e ≤ ∑ e, x.1 e := by
  have h : ∀ k : ℕ, ∃ q ∈ graph W, q.1 = 1 / ((k : ℝ) + 1) ∧ ∀ e, q.2.2.1 e = W.μ * q.2.1 e := by
    intro k
    have h0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    obtain ⟨a, x, ha, hx, hz⟩ := exists_fixed W h0 h1
    exact ⟨(_, a, x), ⟨⟨h0.le, h1⟩, ha, hx⟩, rfl, hz⟩
  choose q hq hqε hqz using h
  obtain ⟨l, hl, φ, hφ, hlim⟩ := (isCompact_graph W).tendsto_subseq hq
  have h1 := (continuous_fst.tendsto l).comp hlim
  have h2 := ((continuous_fst.comp continuous_snd).tendsto l).comp hlim
  have h3 := ((continuous_snd.comp continuous_snd).tendsto l).comp hlim
  have h0 : l.1 = 0 := by
    refine tendsto_nhds_unique h1 ?_
    have : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact this.congr fun k => (hqε (φ k)).symm
  refine ⟨l.2.1, l.2.2, hl.2.1, hl.2.2.1, fun e => ?_, fun x' hx' => ?_⟩
  · have cz : Continuous fun q : ℝ × (Sym2 (V n) → ℝ) × Point n => q.2.2.1 e :=
      (continuous_apply e).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have ca : Continuous fun q : ℝ × (Sym2 (V n) → ℝ) × Point n => W.μ * q.2.1 e :=
      continuous_const.mul ((continuous_apply e).comp (continuous_fst.comp continuous_snd))
    refine tendsto_nhds_unique ((cz.tendsto l).comp hlim) (((ca.tendsto l).comp hlim).congr ?_)
    exact fun k => (hqz (φ k) e).symm
  · have := hl.2.2.2 x' hx'
    simpa [obj, h0] using this

end

end Combined.Ranks
