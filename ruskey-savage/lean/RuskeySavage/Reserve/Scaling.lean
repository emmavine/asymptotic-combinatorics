module

public import RuskeySavage.Ordering.ActivatingSquares

@[expose] public section

/-!
# Scaling of a graph with a perfect matching

One potential `a` on the vertices; the weights are limits of `exp (a u + a v)`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Reserve

open Finset SimpleGraph RuskeySavage Filter Topology Combined.Ranks

variable {n : ℕ}

/-- `a u + a v`. -/
def ends (a : V n → ℝ) : Sym2 (V n) → ℝ := Sym2.lift ⟨fun u v => a u + a v, fun _ _ => add_comm _ _⟩

@[simp] lemma ends_mk (a : V n → ℝ) (u v : V n) : ends a s(u, v) = a u + a v := rfl

lemma ends_eq_sum (a : V n → ℝ) {e : Sym2 (V n)} (he : ¬ e.IsDiag) :
    ends a e = ∑ v, if v ∈ e then a v else 0 := by
  induction e using Sym2.ind with
  | h x y =>
    rw [Sym2.mk_isDiag_iff] at he
    have : univ.filter (fun v => v ∈ s(x, y)) = {x, y} := by ext v; simp
    rw [← sum_filter, this, sum_pair he, ends_mk]

theorem exists_scaling (A J : Finset (Sym2 (V n))) (S : Finset (V n)) (hJA : J ⊆ A)
    (hloop : ∀ e ∈ A, ¬ e.IsDiag) (hS : ∀ e ∈ A, ∀ v ∈ e, v ∈ S) (hJ : ∀ v ∈ S, deg J v = 1) :
    ∃ (p : Sym2 (V n) → ℝ) (a : ℕ → V n → ℝ), IsWeight A p ∧
      (∀ v, wdeg p v = if v ∈ S then 1 else 0) ∧
      ∀ u v, s(u, v) ∈ A → Tendsto (fun k => Real.exp (a k u + a k v)) atTop (𝓝 (p s(u, v))) := by
  classical
  set Φ : ℝ → (V n → ℝ) → ℝ := fun g a =>
    (∑ e ∈ A, Real.exp (ends a e)) - (∑ v ∈ S, a v) + g * ∑ v ∈ S, a v ^ 2 with hΦ
  have hends : ∀ e : Sym2 (V n), Continuous fun a : V n → ℝ => ends a e := fun e => by
    induction e using Sym2.ind with
    | h x y => exact (continuous_apply x).add (continuous_apply y)
  have hcont : ∀ g, Continuous (Φ g) := fun g => by
    refine ((continuous_finsetSum _ fun e _ => (hends e).rexp).sub
      (continuous_finsetSum _ fun v _ => continuous_apply v)).add
      (continuous_const.mul (continuous_finsetSum _ fun v _ => (continuous_apply v).pow 2))
  -- the part without penalty is nonnegative
  have hJsum : ∀ a : V n → ℝ, ∑ e ∈ J, ends a e = ∑ v ∈ S, a v := by
    intro a
    rw [sum_congr rfl fun e he => ends_eq_sum a (hloop e (hJA he)), sum_comm]
    have : ∀ v, (∑ e ∈ J, if v ∈ e then a v else 0) = if v ∈ S then a v else 0 := by
      intro v
      rw [← sum_filter, sum_const, show (J.filter fun e => v ∈ e).card = deg J v from rfl]
      split_ifs with hv
      · rw [hJ v hv, one_smul]
      · have : deg J v = 0 := deg_eq_zero_iff.2 fun e he h => hv (hS e (hJA he) v h)
        rw [this, zero_smul]
    rw [sum_congr rfl fun v _ => this v, sum_ite_mem, univ_inter]
  have hpos : ∀ g a, g * ∑ v ∈ S, a v ^ 2 ≤ Φ g a := by
    intro g a
    have h1 : ∑ v ∈ S, a v ≤ ∑ e ∈ A, Real.exp (ends a e) := by
      rw [← hJsum]
      refine (sum_le_sum fun e _ => ?_).trans (sum_le_sum_of_subset_of_nonneg hJA
        fun _ _ _ => (Real.exp_pos _).le)
      have := Real.add_one_le_exp (ends a e)
      linarith
    simp only [hΦ]
    linarith
  have h0 : ∀ g, Φ g 0 = A.card := fun g => by
    have : ∀ e : Sym2 (V n), ends (0 : V n → ℝ) e = 0 := fun e => by
      induction e using Sym2.ind with
      | h x y => simp
    simp [hΦ, this]
  have hmin : ∀ g : ℝ, 0 < g → ∃ a : V n → ℝ, (∀ v, v ∉ S → a v = 0) ∧
      (∀ b : V n → ℝ, (∀ v, v ∉ S → b v = 0) → Φ g a ≤ Φ g b) := by
    intro g hg
    set K : Set (V n → ℝ) := {a | (∀ v, v ∉ S → a v = 0) ∧ g * ∑ v ∈ S, a v ^ 2 ≤ A.card} with hK
    have hclosed : IsClosed K := by
      have : K = (⋂ v, ⋂ (_ : v ∉ S), {a : V n → ℝ | a v = 0}) ∩
          {a | g * ∑ v ∈ S, a v ^ 2 ≤ A.card} := by
        ext a; simp [hK]
      rw [this]
      exact (isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const).inter
        (isClosed_le (continuous_const.mul (continuous_finsetSum _ fun v _ =>
          (continuous_apply v).pow 2)) continuous_const)
    have hbound : K ⊆ Set.Icc (fun _ => -(1 + A.card / g)) (fun _ => 1 + A.card / g) := by
      intro a ha
      have hb : ∀ v, |a v| ≤ 1 + A.card / g := by
        intro v
        have hc : 0 ≤ (A.card : ℝ) / g := div_nonneg (Nat.cast_nonneg _) hg.le
        by_cases hv : v ∈ S
        · have h1 : a v ^ 2 ≤ A.card / g := by
            refine (single_le_sum (f := fun v => a v ^ 2) (fun _ _ => sq_nonneg _) hv).trans ?_
            rw [le_div_iff₀ hg, mul_comm]; exact ha.2
          nlinarith [sq_abs (a v), abs_nonneg (a v), sq_nonneg (|a v| - 1)]
        · rw [ha.1 v hv, abs_zero]; linarith
      exact ⟨fun v => (abs_le.1 (hb v)).1, fun v => (abs_le.1 (hb v)).2⟩
    have hcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed hbound
    have h0K : (0 : V n → ℝ) ∈ K := ⟨fun _ _ => rfl, by simp⟩
    obtain ⟨a, ha, hm⟩ := hcomp.exists_isMinOn ⟨0, h0K⟩ (hcont g).continuousOn
    refine ⟨a, ha.1, fun b hb => ?_⟩
    by_cases hbK : b ∈ K
    · exact hm hbK
    · have h1 : (A.card : ℝ) < g * ∑ v ∈ S, b v ^ 2 := not_le.1 fun h => hbK ⟨hb, h⟩
      have h2 : Φ g a ≤ Φ g 0 := hm h0K
      rw [h0] at h2
      linarith [hpos g b]
  set g : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hgdef
  have hg : ∀ k, 0 < g k := fun k => Nat.one_div_pos_of_nat
  have hg1 : ∀ k, g k ≤ 1 := fun k => by
    simp only [hgdef]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  choose a haS hamin using fun k => hmin (g k) (hg k)
  set p : ℕ → Sym2 (V n) → ℝ := fun k e => if e ∈ A then Real.exp (ends (a k) e) else 0 with hp
  -- the derivative at the minimum
  have hderiv : ∀ k v, v ∈ S → wdeg (p k) v = 1 - 2 * g k * a k v := by
    intro k v hv
    set δ : V n → ℝ := Pi.single v 1 with hδ
    have hline : ∀ e ∈ A, ∀ t : ℝ, ends (a k + t • δ) e
        = ends (a k) e + t * (if v ∈ e then 1 else 0) := by
      intro e he t
      have hnd := hloop e he
      induction e using Sym2.ind with
      | h x y =>
        rw [Sym2.mk_isDiag_iff] at hnd
        simp only [ends_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδ, Pi.single_apply,
          Sym2.mem_iff]
        by_cases h1 : x = v
        · subst h1; simp [Ne.symm hnd]; ring
        · by_cases h2 : y = v
          · subst h2; simp [h1]; ring
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    have hd : HasDerivAt (fun t : ℝ => Φ (g k) (a k + t • δ))
        ((∑ e ∈ A, Real.exp (ends (a k) e) * (if v ∈ e then 1 else 0)) - (∑ u ∈ S, δ u)
          + g k * ∑ u ∈ S, 2 * a k u * δ u) 0 := by
      have hlin : ∀ u : V n, HasDerivAt (fun t : ℝ => a k u + t * δ u) (δ u) 0 := fun u => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ u)).const_add (a k u)
      have h1 : HasDerivAt (fun t : ℝ => ∑ e ∈ A, Real.exp (ends (a k) e
          + t * (if v ∈ e then 1 else 0)))
          (∑ e ∈ A, Real.exp (ends (a k) e) * (if v ∈ e then 1 else 0)) 0 := by
        refine HasDerivAt.fun_sum fun e _ => ?_
        have := (((hasDerivAt_id (0 : ℝ)).mul_const (if v ∈ e then (1 : ℝ) else 0)).const_add
          (ends (a k) e)).exp
        simpa using this
      have h2 : HasDerivAt (fun t : ℝ => ∑ u ∈ S, (a k u + t * δ u)) (∑ u ∈ S, δ u) 0 :=
        HasDerivAt.fun_sum fun u _ => hlin u
      have h3 : HasDerivAt (fun t : ℝ => ∑ u ∈ S, (a k u + t * δ u) ^ 2)
          (∑ u ∈ S, 2 * a k u * δ u) 0 := by
        refine HasDerivAt.fun_sum fun u _ => ?_
        refine ((hlin u).fun_pow 2).congr_deriv ?_
        simp
      refine ((h1.sub h2).add (h3.const_mul (g k))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_)
      simp only [hΦ, Pi.add_apply, Pi.sub_apply]
      rw [sum_congr rfl fun e he => by rw [hline e he t]]
      rfl
    have hloc : IsLocalMin (fun t : ℝ => Φ (g k) (a k + t • δ)) 0 := by
      refine Eventually.of_forall fun t => ?_
      have := hamin k (a k + t • δ) fun u hu => by
        have huv : u ≠ v := fun h => hu (h ▸ hv)
        simp [haS k u hu, hδ, huv]
      simpa using this
    have hz := hloc.hasDerivAt_eq_zero hd
    have s1 : ∑ u ∈ S, δ u = 1 := by
      simp [hδ, Pi.single_apply, hv]
    have s2 : ∑ u ∈ S, 2 * a k u * δ u = 2 * a k v := by
      simp [hδ, Pi.single_apply, hv]
    have s3 : ∑ e ∈ A, Real.exp (ends (a k) e) * (if v ∈ e then 1 else 0) = wdeg (p k) v := by
      rw [wdeg_eq_sum]
      simp only [hp, mul_ite, mul_one, mul_zero]
      rw [← sum_subset (subset_univ A)]
      · exact sum_congr rfl fun e he => by simp [he]
      · intro e _ he; simp [he]
    rw [s1, s2, s3] at hz
    linear_combination hz
  have hp0 : ∀ k e, 0 ≤ p k e := fun k e => by
    simp only [hp]; split_ifs
    exacts [(Real.exp_pos _).le, le_rfl]
  have hoff : ∀ k v, v ∉ S → wdeg (p k) v = 0 := fun k v hv => by
    rw [wdeg_eq_sum]
    refine sum_eq_zero fun e _ => ?_
    split_ifs with h
    · simp only [hp]
      rw [if_neg fun he => hv (hS e he v h)]
    · rfl
  -- the penalty vanishes
  have hsmall : ∀ k v, v ∈ S → |g k * a k v| ≤ Real.sqrt (g k * A.card) := by
    intro k v hv
    have h1 : g k * ∑ u ∈ S, a k u ^ 2 ≤ A.card := by
      refine (hpos (g k) (a k)).trans ?_
      rw [← h0 (g k)]
      exact hamin k 0 fun _ _ => rfl
    have h2 : g k * a k v ^ 2 ≤ A.card :=
      le_trans (mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun u => a k u ^ 2) (fun _ _ => sq_nonneg _) hv) (hg k).le) h1
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    have := mul_le_mul_of_nonneg_left h2 (hg k).le
    linear_combination this
  have hbdd : ∀ k, p k ∈ Set.Icc (0 : Sym2 (V n) → ℝ) (fun _ => 1 + 2 * Real.sqrt A.card) := by
    intro k
    refine ⟨fun e => hp0 k e, fun e => ?_⟩
    have hs : 0 ≤ Real.sqrt A.card := Real.sqrt_nonneg _
    induction e using Sym2.ind with
    | h x y =>
      by_cases he : s(x, y) ∈ A
      · have hx := hS _ he x (Sym2.mem_mk_left _ _)
        have h1 : p k s(x, y) ≤ wdeg (p k) x :=
          single_le_sum (f := fun w => p k s(x, w)) (fun _ _ => hp0 k _) (mem_univ y)
        have h2 := (abs_le.1 (hsmall k x hx)).1
        have h3 : Real.sqrt (g k * A.card) ≤ Real.sqrt A.card :=
          Real.sqrt_le_sqrt (mul_le_of_le_one_left (Nat.cast_nonneg _) (hg1 k))
        rw [hderiv k x hx] at h1
        change p k s(x, y) ≤ 1 + 2 * Real.sqrt A.card
        linarith
      · change p k s(x, y) ≤ 1 + 2 * Real.sqrt A.card
        simp only [hp, if_neg he]
        linarith
  obtain ⟨q, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hbdd
  have hlime : ∀ e, Tendsto (fun k => p (φ k) e) atTop (𝓝 (q e)) := fun e =>
    tendsto_pi_nhds.1 hlim e
  refine ⟨q, fun k => a (φ k), ⟨fun e => ?_, fun e he => ?_⟩, fun v => ?_, fun u v h => ?_⟩
  · exact ge_of_tendsto' (hlime e) fun k => hp0 _ e
  · refine tendsto_nhds_unique (hlime e) ?_
    simp only [hp, if_neg he]
    exact tendsto_const_nhds
  · have h1 : Tendsto (fun k => wdeg (p (φ k)) v) atTop (𝓝 (wdeg q v)) :=
      tendsto_finsetSum _ fun _ _ => hlime _
    refine tendsto_nhds_unique h1 ?_
    split_ifs with hv
    · have hgl : Tendsto (fun k => g (φ k)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      have h2 : Tendsto (fun k => g (φ k) * a (φ k) v) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => hsmall (φ k) v hv) ?_
        have := (hgl.mul_const (A.card : ℝ)).sqrt
        simpa using this
      have h3 := (h2.const_mul 2).const_sub 1
      rw [mul_zero, sub_zero] at h3
      refine h3.congr fun k => ?_
      rw [hderiv (φ k) v hv]; ring
    · exact tendsto_const_nhds.congr fun k => (hoff (φ k) v hv).symm
  · refine (hlime _).congr fun k => ?_
    simp only [hp, if_pos h, ends_mk]

end Combined.Reserve
