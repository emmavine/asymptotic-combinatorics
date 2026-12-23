module

public import RuskeySavage.Ordering.Farkas
public import RuskeySavage.Ordering.Optimum

@[expose] public section

/-!
# The multipliers of the linear program

`lam v` is the multiplier of the degree equation at `v` (that is `σ_v k(v)`), `ups v` the one of the last
inequality of the linear program. A Farkas certificate of infeasibility of the dual system is an improving direction of
the program.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Ranks

open Finset SimpleGraph RuskeySavage Filter Topology

noncomputable section

variable {n : ℕ} (W : Prog n)

/-- Incidence of a vertex in an edge. -/
def inc (e : Sym2 (V n)) (v : V n) : ℝ := if v ∈ e then 1 else 0

lemma sum_inc (y : V n → ℝ) {u v : V n} (h : u ≠ v) : ∑ w, inc s(u, v) w * y w = y u + y v := by
  have : ∀ w, inc s(u, v) w * y w = (if w = u then y w else 0) + (if w = v then y w else 0) := by
    intro w
    unfold inc
    by_cases h1 : w = u
    · subst h1; simp [h]
    · by_cases h2 : w = v
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

lemma sum_inc_mul (Y : Sym2 (V n) → ℝ) (v : V n) : ∑ e, Y e * inc e v = wdeg Y v := by
  rw [wdeg_eq_sum]
  refine sum_congr rfl fun e _ => ?_
  unfold inc
  split_ifs <;> simp

lemma ev_nonneg {c d : ℝ} (hc : 0 ≤ c) (hd : d < 0 → 0 < c) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ c + t * d := by
  rcases le_or_gt 0 d with h | h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_nonneg hc (mul_nonneg (le_of_lt ht) h)
  · have h0 : Tendsto (fun t : ℝ => c + t * d) (𝓝 0) (𝓝 c) := by
      have : Continuous fun t : ℝ => c + t * d := by fun_prop
      simpa using this.tendsto 0
    exact ((h0.mono_left nhdsWithin_le_nhds).eventually_const_lt (hd h)).mono fun t ht => ht.le

/-- The multipliers. -/
structure Mult (a : Sym2 (V n) → ℝ) (x : Point n) (lam ups : V n → ℝ) : Prop where
  free_nonneg : ∀ u v, s(u, v) ∈ freeE W.M → 0 ≤ lam u + lam v
  free_f : ∀ u v, x.2.1 s(u, v) ≠ 0 → lam u + lam v ≤ 0
  nonsat : ∀ u v, s(u, v) ∈ W.M → a s(u, v) < pp W.M s(u, v) →
    1 + ups u + ups v ≤ lam u + lam v
  B_pos : ∀ u v, x.2.2 s(u, v) ≠ 0 → lam u + lam v ≤ ups u + ups v
  ups_nonneg : ∀ v, 0 ≤ ups v
  ups_zero : ∀ v, W.τ * wdeg W.P v < wdeg x.2.2 v + wdeg x.1 v + W.μ * wdeg (G0 W.M) v → ups v = 0

theorem exists_mult {a : Sym2 (V n) → ℝ} {x : Point n} (hx : Feas W a x)
    (hz : ∀ e, x.1 e = W.μ * a e) (hmax : ∀ x', Feas W a x' → ∑ e, x'.1 e ≤ ∑ e, x.1 e) :
    ∃ lam ups, Mult W a x lam ups := by
  classical
  have μ0 := W.μ_pos
  -- the active constraints
  set c1 : Sym2 (V n) → Prop := fun e => e ∈ freeE W.M with hc1
  set c2 : Sym2 (V n) → Prop := fun e => x.2.1 e ≠ 0 with hc2
  set c3 : Sym2 (V n) → Prop := fun e => e ∈ W.M ∧ a e < pp W.M e with hc3
  set c4 : Sym2 (V n) → Prop := fun e => x.2.2 e ≠ 0 with hc4
  set c6 : V n → Prop := fun v =>
    W.τ * wdeg W.P v < wdeg x.2.2 v + wdeg x.1 v + W.μ * wdeg (G0 W.M) v with hc6
  let ind : Prop → ℝ := fun p => if p then 1 else 0
  let J := (Sym2 (V n) ⊕ Sym2 (V n) ⊕ Sym2 (V n) ⊕ Sym2 (V n)) ⊕ (V n ⊕ V n)
  let A : J → V n ⊕ V n → ℝ := fun j => match j with
    | .inl (.inl e) => Sum.elim (fun w => -(ind (c1 e) * inc e w)) (fun _ => 0)
    | .inl (.inr (.inl e)) => Sum.elim (fun w => ind (c2 e) * inc e w) (fun _ => 0)
    | .inl (.inr (.inr (.inl e))) =>
        Sum.elim (fun w => -(ind (c3 e) * inc e w)) (fun w => ind (c3 e) * inc e w)
    | .inl (.inr (.inr (.inr e))) =>
        Sum.elim (fun w => ind (c4 e) * inc e w) (fun w => -(ind (c4 e) * inc e w))
    | .inr (.inl v) => Sum.elim (fun _ => 0) (fun w => -(if w = v then 1 else 0))
    | .inr (.inr v) => Sum.elim (fun _ => 0) (fun w => ind (c6 v) * (if w = v then 1 else 0))
  let b : J → ℝ := fun j => match j with
    | .inl (.inr (.inr (.inl e))) => -ind (c3 e)
    | _ => 0
  have hsys : ∃ y : V n ⊕ V n → ℝ, ∀ j, ∑ i, A j i * y i ≤ b j := by
    refine farkas_affine A b fun w hw heq => ?_
    set w1 : Sym2 (V n) → ℝ := fun e => w (.inl (.inl e)) * ind (c1 e) with hw1
    set w2 : Sym2 (V n) → ℝ := fun e => w (.inl (.inr (.inl e))) * ind (c2 e) with hw2
    set w3 : Sym2 (V n) → ℝ := fun e => w (.inl (.inr (.inr (.inl e)))) * ind (c3 e) with hw3
    set w4 : Sym2 (V n) → ℝ := fun e => w (.inl (.inr (.inr (.inr e)))) * ind (c4 e) with hw4
    set w5 : V n → ℝ := fun v => w (.inr (.inl v)) with hw5
    set w6 : V n → ℝ := fun v => w (.inr (.inr v)) * ind (c6 v) with hw6
    have ind0 : ∀ p, 0 ≤ ind p := fun p => by simp only [ind]; split_ifs <;> norm_num
    have hn1 : ∀ e, 0 ≤ w1 e := fun e => mul_nonneg (hw _) (ind0 _)
    have hn2 : ∀ e, 0 ≤ w2 e := fun e => mul_nonneg (hw _) (ind0 _)
    have hn3 : ∀ e, 0 ≤ w3 e := fun e => mul_nonneg (hw _) (ind0 _)
    have hn4 : ∀ e, 0 ≤ w4 e := fun e => mul_nonneg (hw _) (ind0 _)
    have off : ∀ (p : Prop) (t : ℝ), ¬ p → t * ind p = 0 := fun p t h => by
      simp only [ind, if_neg h, mul_zero]
    -- stationarity
    have eq1 : ∀ v, wdeg w1 v + wdeg w3 v = wdeg w2 v + wdeg w4 v := by
      intro v
      have h := heq (.inl v)
      simp only [J, Fintype.sum_sum_type, A, Sum.elim_inl, mul_neg, sum_neg_distrib, mul_zero,
        sum_const_zero, add_zero, ← mul_assoc] at h
      simp only [← sum_inc_mul, hw1, hw2, hw3, hw4]
      linarith
    have eq2 : ∀ v, wdeg w3 v + w6 v = wdeg w4 v + w5 v := by
      intro v
      have h := heq (.inr v)
      have s5 : ∑ u, w (.inr (.inl u)) * -(if v = u then (1 : ℝ) else 0) = -w5 v := by
        simp [hw5]
      have s6 : ∑ u, w (.inr (.inr u)) * (ind (c6 u) * if v = u then (1 : ℝ) else 0) = w6 v := by
        simp [hw6]
      simp only [J, Fintype.sum_sum_type, A, Sum.elim_inr, mul_neg, sum_neg_distrib, mul_zero,
        sum_const_zero, zero_add, add_zero, ← mul_assoc] at h
      simp only [mul_neg, sum_neg_distrib, ← mul_assoc] at s5 s6
      simp only [← sum_inc_mul, hw1, hw2, hw3, hw4]
      linarith
    have hsum : ∑ j, w j * b j = -∑ e, w3 e := by
      simp only [J, Fintype.sum_sum_type, b, mul_zero, sum_const_zero, zero_add, add_zero, mul_neg,
        sum_neg_distrib, hw3]
    -- the direction
    set x' : ℝ → Point n := fun t =>
      (fun e => x.1 e + t * w3 e, fun e => x.2.1 e + t * (w1 e - w2 e),
        fun e => x.2.2 e + t * -w4 e) with hx'
    have ev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e, 0 ≤ (W.μ * pp W.M e - x.1 e) + t * -w3 e := by
      refine eventually_all.2 fun e => ev_nonneg (sub_nonneg.2 (hx.z_le e)) fun h => ?_
      have hc : c3 e := by
        by_contra hc
        rw [show w3 e = 0 from off _ _ hc, neg_zero] at h
        exact lt_irrefl _ h
      have := mul_lt_mul_of_pos_left hc.2 μ0
      rw [hz]; linarith
    have ev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e, 0 ≤ x.2.1 e + t * (w1 e - w2 e) := by
      refine eventually_all.2 fun e => ev_nonneg (hx.f_nonneg e) fun h => ?_
      have hc : c2 e := by
        apply Classical.byContradiction
        intro hc
        rw [show w2 e = 0 from off _ _ hc, sub_zero] at h
        exact absurd (hn1 e) (not_le.2 h)
      exact lt_of_le_of_ne (hx.f_nonneg e) (Ne.symm hc)
    have ev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e, 0 ≤ x.2.2 e + t * -w4 e := by
      refine eventually_all.2 fun e => ev_nonneg (hx.B_nonneg e) fun h => ?_
      have hc : c4 e := by
        apply Classical.byContradiction
        intro hc
        rw [show w4 e = 0 from off _ _ hc, neg_zero] at h
        exact lt_irrefl _ h
      exact lt_of_le_of_ne (hx.B_nonneg e) (Ne.symm hc)
    have ev4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v, 0 ≤ (wdeg x.2.2 v + wdeg x.1 v
        + W.μ * wdeg (G0 W.M) v - W.τ * wdeg W.P v) + t * (w5 v - w6 v) := by
      refine eventually_all.2 fun v => ev_nonneg (sub_nonneg.2 (hx.low v)) fun h => ?_
      have hc : c6 v := by
        by_contra hc
        rw [show w6 v = 0 from off _ _ hc, sub_zero] at h
        exact absurd (hw (.inr (.inl v))) (not_le.2 h)
      exact sub_pos.2 hc
    have ev0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, t0, h1, h2, h3, h4⟩ := (ev0.and (ev1.and (ev2.and (ev3.and ev4)))).exists
    have lin : ∀ (Y Z : Sym2 (V n) → ℝ) (v : V n),
        wdeg (fun e => Y e + t * Z e) v = wdeg Y v + t * wdeg Z v := fun Y Z v => by
      rw [wdeg_add Y (fun e => t * Z e), wdeg_smul]
    have hfeas : Feas W a (x' t) := by
      refine ⟨fun e => ?_, fun e => ?_, h2, fun e he => ?_, h3, fun e => ?_, fun v => ?_,
        fun v => ?_⟩
      · exact add_nonneg (hx.z_nonneg e) (mul_nonneg t0.le (hn3 e))
      · have := h1 e
        simp only [hx']
        linarith
      · have a1 : w1 e = 0 := off _ _ he
        have a2 : w2 e = 0 := off _ _ (not_not_intro (hx.f_off e he))
        simp only [hx', a1, a2, hx.f_off e he]
        ring
      · have := mul_nonneg t0.le (hn4 e)
        have := hx.B_le e
        simp only [hx']
        linarith
      · have e1 := hx.deg v
        have e2 := congrArg (t * ·) (eq1 v)
        have n1 : wdeg (fun e => -w4 e) v = -wdeg w4 v := by unfold wdeg; rw [sum_neg_distrib]
        simp only [hx', lin, wdeg_sub, n1]
        linear_combination e1 + e2
      · have e1 := h4 v
        have e2 := congrArg (t * ·) (eq2 v)
        have n1 : wdeg (fun e => -w4 e) v = -wdeg w4 v := by unfold wdeg; rw [sum_neg_distrib]
        simp only [hx', lin, n1]
        nlinarith [e1, e2]
    have h := hmax _ hfeas
    simp only [hx', sum_add_distrib, ← mul_sum] at h
    rw [hsum]
    have : ∑ e, w3 e ≤ 0 := by
      by_contra hc
      have := mul_pos t0 (not_le.1 hc)
      linarith
    linarith
  obtain ⟨y, hy⟩ := hsys
  have hne : ∀ u v, s(u, v) ∈ freeE W.M → u ≠ v := fun u v h => (show (Q n).Adj u v from (mem_freeE.1 h).1).ne
  refine ⟨fun v => y (.inl v), fun v => y (.inr v), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    have := hy (.inl (.inl s(u, v)))
    have i1 : ind (c1 s(u, v)) = 1 := if_pos h
    simp only [A, b, i1, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
      sum_neg_distrib, zero_mul, sum_const_zero, add_zero, sum_inc _ (hne u v h)] at this
    linarith
  · intro u v h
    have hfree : s(u, v) ∈ freeE W.M := by
      by_contra hc; exact h (hx.f_off _ hc)
    have := hy (.inl (.inr (.inl s(u, v))))
    have i1 : ind (c2 s(u, v)) = 1 := if_pos h
    simp only [A, b, i1, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      zero_mul, sum_const_zero, add_zero, sum_inc _ (hne u v hfree)] at this
    exact this
  · intro u v hM h
    have huv : u ≠ v := (show (Q n).Adj u v from W.hM.1.1 _ hM).ne
    have := hy (.inl (.inr (.inr (.inl s(u, v)))))
    have i1 : ind (c3 s(u, v)) = 1 := if_pos ⟨hM, h⟩
    simp only [A, b, i1, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
      sum_neg_distrib, sum_inc _ huv] at this
    linarith
  · intro u v h
    have hfree : s(u, v) ∈ freeE W.M := by
      by_contra hc
      have h1 := hx.B_le s(u, v)
      rw [W.res.P_weight.off _ hc, mul_zero] at h1
      exact h (le_antisymm h1 (hx.B_nonneg _))
    have := hy (.inl (.inr (.inr (.inr s(u, v)))))
    have i1 : ind (c4 s(u, v)) = 1 := if_pos h
    simp only [A, b, i1, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_mul,
      sum_neg_distrib, sum_inc _ (hne u v hfree)] at this
    linarith
  · intro v
    have := hy (.inr (.inl v))
    simp only [A, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero,
      zero_add, neg_mul, sum_neg_distrib, ite_mul, one_mul, sum_ite_eq', mem_univ, if_true] at this
    linarith
  · intro v h
    have h0 := hy (.inr (.inl v))
    have h1 := hy (.inr (.inr v))
    have i1 : ind (c6 v) = 1 := if_pos h
    simp only [A, b, i1, one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      sum_const_zero, zero_add, neg_mul, sum_neg_distrib, ite_mul, sum_ite_eq', mem_univ,
      if_true] at h0 h1
    change y (.inr v) = 0
    linarith

end

end Combined.Ranks
