module

public import RuskeySavage.Selection.IntervalEntropy
public import RuskeySavage.Selection.UnresolvedVertices

@[expose] public section

/-!
# Reduction of the selection theorem to the readings of one level

`Readings` gathers what is needed for one selection datum: a system of readings (`IData`, with the hypotheses of the
interval theorem), the map from the letters to `(G, 𝒯)`, bounds inside each level, and (T4) and (T6). `interfaceT_of` deduces
`InterfaceT`: (T1), (T2), (T3) through the interval theorem and the product inequality, and (T5) through the product
inequality and the lemma on unresolved vertices.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Draw

open Finset SimpleGraph RuskeySavage Filter Topology Combined

variable {n : ℕ}

/-- The sign `σ_v`, flipped on the odd vertices outside `A` (`σ_v Â_v` of the boundary concentration lemma). -/
noncomputable def balCoeff (A : Finset (V n)) (v : V n) : ℝ :=
  if IsEvenV v then (if v ∈ A then 1 else 0) else (if v ∈ A then 0 else -1)

open Classical in
/-- What is needed for one datum. -/
structure Readings (c C K : ℝ) (M : Finset (Sym2 (V n))) (k : V n → ℝ) (x Y : Sym2 (V n) → ℝ)
    (BB : Finset (Sym2 (V n))) where
  N : ℕ
  A : Type
  fin : Fintype A
  dec : DecidableEq A
  zero : Zero A
  /-- the positions, their levels, the rank laws and the forbidden pairs -/
  D : IData N A
  good : D.Good
  /-- the selection `G` and the set of late doubles -/
  out : (Fin N → A) → DrawState n
  /-- the level of a vertex -/
  lv : V n → ℕ
  lv_mem : ∀ v, lv v ∈ univ.image D.blk
  dep_deg : ∀ v, Dep (univ.filter fun p => D.blk p = lv v) (fun ω => deg (out ω).1 v)
  dep_late : ∀ v, Dep (univ.filter fun p => D.blk p = lv v) (fun ω => v ∈ (out ω).2)
  dep_edge : ∀ e, ∃ r ∈ univ.image D.blk,
    Dep (univ.filter fun p => D.blk p = r) (fun ω => e ∈ (out ω).1)
  /-- (T1), pointwise -/
  sub : ∀ ω, D.Possible ω → (out ω).1 ⊆ wsupp x
  deg_le : ∀ ω, D.Possible ω → ∀ v, deg (out ω).1 v ≤ bdem M v
  late_pos : ∀ ω, D.Possible ω → (out ω).2 ⊆ holes M ∪ specialEnds M k
  late : ∀ ω, D.Possible ω → ∀ t ∈ (out ω).2, deg (M ∪ (out ω).1) t = 2 ∧ 0 < deg (out ω).1 t
  marginal : ∀ e ∈ freeE M, ∑ ω, D.Pi ω * (if e ∈ (out ω).1 then (1 : ℝ) else 0) = x e
  /-- The concentration lemma for one rank, one level -/
  mgf : ∀ (a : V n → ℝ) (r : ℕ),
    ∑ ω, D.Pi ω * Real.exp (∑ v ∈ univ.filter (fun v => lv v = r),
        a v * ((deg (out ω).1 v : ℝ) - wdeg x v)) ≤
      Real.exp (∑ v ∈ univ.filter (fun v => lv v = r), a v ^ 2)
  /-- The boundary concentration lemma, one level: the variance is bounded by the number of boundary edges `nb A r` -/
  nb : Finset (V n) → ℕ → ℕ
  nb_le : ∀ A : Finset (V n), ∑ r ∈ univ.image D.blk, nb A r ≤ innerCount M A
  bal : ∀ (A : Finset (V n)) (t : ℝ) (r : ℕ),
    ∑ ω, D.Pi ω * Real.exp (t * ∑ v ∈ univ.filter (fun v => lv v = r),
        balCoeff A v * ((deg (out ω).1 v : ℝ) - wdeg x v)) ≤ Real.exp (t ^ 2 * nb A r)
  /-- The reading proposition with one hole -/
  late_marg : ∀ v, ∑ ω, D.Pi ω * (if v ∈ (out ω).2 then (1 : ℝ) else 0) ≤ lateP n
  /-- The reading proposition in one level, Cauchy-Schwarz between the two parities -/
  late_mgf : ∀ (U : Finset (V n)) (r : ℕ),
    ∑ ω, D.Pi ω * Real.exp (2 * (((out ω).2 ∩ U.filter (fun v => lv v = r)).card : ℝ)) ≤
      Real.exp (K * (U.filter (fun v => lv v = r)).card * lateP n)
  /-- (T4) -/
  cycles : ∀ ω, 0 < D.law ω → CyclesHit (M ∪ (out ω).1) (out ω).2
  /-- (T6) -/
  lists : ∀ L ⊆ freeE M, (∀ v, deg L v ≤ 1) → L.Nonempty →
    ∀ y : Sym2 (V n) → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → ∀ z : ℝ, 0 < z →
      ∑ ω, D.law ω * (if ∑ e ∈ L \ (chords M (out ω).1 (out ω).2 ∩ BB),
            y e * prodEnds (ellOf M (out ω).1 Y) e < (1 - C * zetaP n) * ∑ e ∈ L, y e - z
          then (1 : ℝ) else 0) ≤
        C * Real.exp (-c * qP n ^ 4 * z ^ 2 / L.card)

/-- Every selection datum has a system of readings. -/
def ReadingsExist : Prop :=
  ∀ B₀ : ℝ, 0 < B₀ → ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 < K ∧ ∃ n₁ : ℕ,
    ∀ n ≥ n₁, ∀ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (k : V n → ℝ)
      (x Y : Sym2 (V n) → ℝ) (BB : Finset (Sym2 (V n))), DrawData B₀ M o k x Y BB →
      Nonempty (Readings c C K M k x Y BB)

/-! ## Balance -/

/-- `Y[B]` as half of a double sum, for a weight that vanishes on the diagonal. -/
lemma two_mul_massIn_aux (Y : Sym2 (V n) → ℝ) (hd : ∀ v, Y s(v, v) = 0) (B : Finset (V n)) :
    2 * massIn Y B = ∑ u ∈ B, ∑ v ∈ B, Y s(u, v) := by
  have h1 := sum_sum_mk (f := restrictTo Y B) (fun v => by rw [restrictTo_mk]; simp [hd])
  have m : massIn Y B = ∑ e, restrictTo Y B e := by
    unfold massIn restrictTo
    rw [sum_filter]
  rw [m, ← h1]
  have : ∀ u v, restrictTo Y B s(u, v) = if u ∈ B then (if v ∈ B then Y s(u, v) else 0) else 0 :=
    fun u v => by rw [restrictTo_mk, ite_and]
  simp only [this]
  have h2 : ∀ u, (∑ v, if u ∈ B then (if v ∈ B then Y s(u, v) else 0) else 0) =
      if u ∈ B then ∑ v ∈ B, Y s(u, v) else 0 := by
    intro u
    split_ifs with hu
    · rw [sum_ite_mem, univ_inter]
    · simp
  simp only [h2]
  rw [sum_ite_mem, univ_inter]

lemma massIn_diff (Y : Sym2 (V n) → ℝ) (hd : ∀ v, Y s(v, v) = 0) (A : Finset (V n)) :
    ∑ v ∈ A, wdeg Y v - ∑ v ∈ Aᶜ, wdeg Y v = 2 * (massIn Y A - massIn Y Aᶜ) := by
  have h1 : ∀ B : Finset (V n), ∑ v ∈ B, wdeg Y v =
      2 * massIn Y B + ∑ u ∈ B, ∑ v ∈ Bᶜ, Y s(u, v) := by
    intro B
    rw [two_mul_massIn_aux Y hd, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => (sum_add_sum_compl B _).symm
  have h2 : ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜᶜ, Y s(u, v) = ∑ u ∈ A, ∑ v ∈ Aᶜ, Y s(u, v) := by
    rw [compl_compl, sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [Sym2.eq_swap]
  rw [h1 A, h1 Aᶜ, h2]; ring

/-- `μ_d(A) - μ_r(A)` as a signed sum of the deviations of the degrees. -/
lemma balance_identity {B₀ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
    {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))} (hD : DrawData B₀ M o k x Y BB)
    {G : Finset (Sym2 (V n))} (hG : G ⊆ wsupp x) (A : Finset (V n)) :
    muOf (dOf M G) A - (massIn Y A - massIn Y Aᶜ) =
      -wP n * ∑ v, balCoeff A v * ((deg G v : ℝ) - wdeg x v) := by
  have Gfree : G ⊆ freeE M := fun e he => hD.x_weight.mem_of_ne (mem_wsupp.1 (hG he))
  have hind : IsWeight (freeE M) (indic G) :=
    ⟨fun e => by unfold indic; split_ifs <;> norm_num,
      fun e he => by unfold indic; rw [if_neg fun h => he (Gfree h)]⟩
  have hσ : ∀ u v : V n, s(u, v) ∈ freeE M → sgn u = -sgn v := fun u v h =>
    Combined.sgn_adj (mem_freeE.1 h).1
  have bG := signed_sum_wdeg hind hσ
  have bx := signed_sum_wdeg hD.x_weight hσ
  simp only [wdeg_indic] at bG
  set δ : V n → ℝ := fun v => (deg G v : ℝ) - wdeg x v with hδ
  have bδ : ∑ v, sgn v * δ v = 0 := by
    simp only [hδ, mul_sub, sum_sub_distrib]; rw [bG, bx, sub_zero]
  have Yd : ∀ v, Y s(v, v) = 0 := fun v => hD.Y_weight.off _ fun h => by
    have := (mem_freeE.1 h).1
    exact (Q n).loopless.irrefl v this
  have dr : ∀ v, dOf M G v = wdeg Y v - wP n * δ v := by
    intro v
    unfold dOf
    rw [hD.Y_deg v, hδ]; ring
  -- `μ` of a function as half a signed sum
  have mu : ∀ f : V n → ℝ, muOf f A = (∑ v ∈ A, f v - ∑ v ∈ Aᶜ, f v) / 2 := by
    intro f
    unfold muOf
    rw [← sum_add_sum_compl A f]; ring
  have bY : ∑ v, wdeg Y v * sgn v = 0 := by
    have := signed_sum_wdeg hD.Y_weight hσ
    simpa only [mul_comm] using this
  have r : muOf (wdeg Y) A = massIn Y A - massIn Y Aᶜ := by
    rw [mu, massIn_diff Y Yd]; ring
  have d : muOf (dOf M G) A = muOf (wdeg Y) A - wP n * muOf δ A := by
    simp only [mu]
    simp_rw [dr, sum_sub_distrib, ← mul_sum]; ring
  have coeff : muOf δ A = ∑ v, balCoeff A v * δ v := by
    have e : ∀ v, balCoeff A v * δ v =
        (sgn v * δ v) / 2 + (if v ∈ A then δ v else -δ v) / 2 := by
      intro v
      unfold balCoeff sgn
      split_ifs <;> ring
    simp_rw [e]
    rw [sum_add_distrib, ← sum_div, ← sum_div, bδ, zero_div, zero_add, mu]
    congr 1
    rw [sum_ite, sum_neg_distrib, ← sub_eq_add_neg]
    congr 1
    · exact sum_congr (by ext; simp) fun _ _ => rfl
    · exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [d, r, coeff]; ring

/-! ## Push-forward -/

section Push

variable {Ω β : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq β] (p : Ω → ℝ) (f : Ω → β)

/-- Law of `f` under the mass function `p`, restricted to the values of positive mass. -/
noncomputable def pushLaw (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) : FinDist β where
  supp := (univ.filter fun ω => 0 < p ω).image f
  w b := ∑ ω ∈ univ.filter (fun ω => f ω = b), p ω
  w_nonneg _ _ := sum_nonneg fun ω _ => hp ω
  w_sum := by
    have h : ∑ ω ∈ univ.filter (fun ω => 0 < p ω), p ω = 1 := by
      rw [sum_filter_of_ne fun ω _ h => (hp ω).lt_of_ne' h, hs]
    rw [← h, ← sum_fiberwise_of_maps_to (s := univ.filter fun ω => 0 < p ω)
      (t := (univ.filter fun ω => 0 < p ω).image f) (g := f) (fun ω hω => mem_image_of_mem f hω)]
    refine sum_congr rfl fun b _ => ?_
    rw [filter_filter]
    symm
    refine sum_subset (fun ω hω => ?_) fun ω hω hn => ?_
    · rw [mem_filter] at hω ⊢; exact ⟨mem_univ _, hω.2.2⟩
    · rw [mem_filter] at hω hn
      exact le_antisymm (not_lt.1 fun h => hn ⟨mem_univ _, h, hω.2⟩) (hp ω)

variable (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)

lemma push_supp {b : β} (hb : b ∈ (pushLaw p f hp hs).supp) : ∃ ω, 0 < p ω ∧ f ω = b := by
  obtain ⟨ω, hω, rfl⟩ := mem_image.1 hb
  exact ⟨ω, (mem_filter.1 hω).2, rfl⟩

lemma push_wpos {b : β} (hb : b ∈ (pushLaw p f hp hs).supp) : 0 < (pushLaw p f hp hs).w b := by
  obtain ⟨ω, h, e⟩ := push_supp p f hp hs hb
  exact h.trans_le (single_le_sum (f := p) (fun ω _ => hp ω)
    (mem_filter.2 ⟨mem_univ _, e⟩))

lemma push_expec (g : β → ℝ) : expec (pushLaw p f hp hs) g = ∑ ω, p ω * g (f ω) := by
  have h : ∑ ω ∈ univ.filter (fun ω => 0 < p ω), p ω * g (f ω) = ∑ ω, p ω * g (f ω) := by
    refine sum_filter_of_ne fun ω _ h => (hp ω).lt_of_ne' fun e => h ?_
    rw [e, zero_mul]
  unfold expec pushLaw
  rw [← h, ← sum_fiberwise_of_maps_to (s := univ.filter fun ω => 0 < p ω)
      (t := (univ.filter fun ω => 0 < p ω).image f) (g := f) (fun ω hω => mem_image_of_mem f hω)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul, filter_filter]
  symm
  refine sum_subset_zero_on_sdiff (fun ω hω => ?_) (fun ω hω => ?_) fun ω hω => ?_
  · rw [mem_filter] at hω ⊢; exact ⟨mem_univ _, hω.2.2⟩
  · simp only [Finset.mem_sdiff, mem_filter] at hω
    have : p ω = 0 := le_antisymm (not_lt.1 fun h => hω.2 ⟨mem_univ _, h, hω.1.2⟩) (hp ω)
    rw [this, zero_mul]
  · rw [(mem_filter.1 hω).2.2]

lemma push_prob (A : β → Prop) [DecidablePred A] :
    (pushLaw p f hp hs).prob A = ∑ ω, p ω * (if A (f ω) then 1 else 0) := by
  rw [prob_eq_expec, push_expec p f hp hs]

end Push

/-! ## The reduction -/

lemma tendsto_lateP_mul (p : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p * lateP n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ (300000 * p : ℝ) * Real.exp (-1 * y)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ 1 one_pos
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 300000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (Real.exp_pos _).le)
    ?_ (h1.comp h2)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hq := qP_pos n
  have hz : 0 < zetaP n := Real.rpow_pos_of_pos hq _
  have h4 : zetaP n ≤ (n : ℝ) ^ (-(1 / 300000) : ℝ) := by
    unfold zetaP
    calc qP n ^ (1 / 3 : ℝ) ≤ ((n : ℝ) ^ (-(1 / 100000 : ℝ))) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hq.le (qP_bounds hn).1 (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hnp.le]; norm_num
  have hL : (n : ℝ) ^ (1 / 300000 : ℝ) ≤ (zetaP n)⁻¹ := by
    calc (n : ℝ) ^ (1 / 300000 : ℝ) = ((n : ℝ) ^ (-(1 / 300000) : ℝ))⁻¹ := by
          rw [Real.rpow_neg hnp.le, inv_inv]
      _ ≤ _ := inv_anti₀ hz h4
  have e : (n : ℝ) ^ p = ((n : ℝ) ^ (1 / 300000 : ℝ)) ^ (300000 * p : ℝ) := by
    rw [← Real.rpow_mul hnp.le, show (1 / 300000 : ℝ) * (300000 * p) = (p : ℕ) by ring,
      Real.rpow_natCast]
  simp only [Function.comp]
  rw [← e]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

lemma tendsto_cube_exp :
    Tendsto (fun n : ℕ => 2 ^ (n + 1) * Real.exp (-(n : ℝ) ^ 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ^ n ≤ Real.exp n := by
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1; linarith
    calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h3 n
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  calc (2 : ℝ) ^ (n + 1) * Real.exp (-(n : ℝ) ^ 2)
      = 2 * (2 ^ n * Real.exp (-(n : ℝ) ^ 2)) := by rw [pow_succ]; ring
    _ ≤ 2 * (Real.exp n * Real.exp (-(n : ℝ) ^ 2)) := by gcongr
    _ ≤ 2 * Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by norm_num)

/-- A product of functions of the separate levels, under the global law. -/
lemma expect_levels {N : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A] {D : IData N A}
    (h : D.Good) (f : ℕ → (Fin N → A) → ℝ) (B : ℕ → ℝ)
    (hdep : ∀ r, Dep (univ.filter fun p => D.blk p = r) (f r))
    (hb : ∀ r, ∑ ω, D.Pi ω * Real.exp (2 * f r ω) ≤ Real.exp (2 * B r)) :
    ∑ ω, D.law ω * Real.exp (∑ r ∈ univ.image D.blk, f r ω) ≤
      Real.exp (∑ r ∈ univ.image D.blk, B r) := by
  have key := IData.product_le h (fun r ω => Real.exp (f r ω)) (fun _ _ => (Real.exp_pos _).le)
    (fun r ω ω' e => by change Real.exp (f r ω) = Real.exp (f r ω'); rw [hdep r ω ω' e])
  simp_rw [← Real.exp_sum] at key
  refine key.trans ?_
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun r _ => ?_
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have e1 : ∀ ω, Real.exp (f r ω) ^ 2 = Real.exp (2 * f r ω) := fun ω => by
    rw [sq, ← Real.exp_add, two_mul]
  have e2 : Real.exp (B r) ^ 2 = Real.exp (2 * B r) := by rw [sq, ← Real.exp_add, two_mul]
  simp_rw [e1]
  rw [e2]
  exact hb r

/-- **Reduction of `InterfaceT`.** Conditional on `ReadingsExist`. -/
theorem interfaceT_of (H : ReadingsExist) : InterfaceT := by
  classical
  intro B₀ hB₀
  obtain ⟨c, C, K, hc, hC, hK, n₁, hR⟩ := H B₀ hB₀
  -- thresholds
  obtain ⟨n₂, hδ⟩ : ∃ n₂ : ℕ, ∀ n ≥ n₂, 10 * deltaP n ≤ 1 := by
    have : Tendsto (fun n : ℕ => deltaP n) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 6 / 1000 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact h.congr fun n => (deltaP_eq).symm
    have := (this.const_mul 10).eventually_le_const (show (10 : ℝ) * 0 < 1 by norm_num)
    exact eventually_atTop.1 this
  have late := fun H => toolLate_proved (K / 2) (by linarith) H
  choose n₀ h₀ using late
  set u : ℕ → ℕ → ℕ → ℝ := fun H p n =>
    if n₀ H ≤ n then 2 ^ (n + 1) * Real.exp (-(n : ℝ) ^ 2) + 2 * (n : ℝ) ^ p * lateP n else 1
    with hu
  refine ⟨c, max 2 C, hc, lt_of_lt_of_le two_pos (le_max_left _ _), max n₁ n₂, u, ?_, ?_⟩
  · intro H p
    have h := tendsto_cube_exp.add ((tendsto_lateP_mul p).const_mul 2)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (n₀ H)] with n hn
    simp only [hu, if_pos hn]; ring
  intro n hn M o k x Y BB hD
  obtain ⟨R⟩ := hR n (le_trans (le_max_left _ _) hn) M o k x Y BB hD
  have hδn : 10 * deltaP n ≤ 1 := hδ n (le_trans (le_max_right _ _) hn)
  letI := R.fin
  letI := R.dec
  letI := R.zero
  set D := R.D with hDD
  have good : D.Good := R.good
  set μ := pushLaw D.law R.out (IData.law_nonneg good) (IData.law_sum good) with hμ
  have supp : ∀ b ∈ μ.supp, ∃ ω, 0 < D.law ω ∧ D.Possible ω ∧ R.out ω = b := by
    intro b hb
    obtain ⟨ω, h, e⟩ := push_supp _ _ _ _ hb
    exact ⟨ω, h, IData.possible_of_law good h, e⟩
  set Rs := univ.image D.blk with hRs
  -- expectations of functions of one level
  have one : ∀ (r : ℕ) (hr : r ∈ Rs) (g : (Fin R.N → R.A) → ℝ),
      Dep (univ.filter fun p => D.blk p = r) g →
      ∑ ω, D.law ω * g ω = ∑ ω, D.Pi ω * g ω := by
    intro r hr g hg
    have key : ∀ f : (Fin R.N → R.A) → ℝ, ∑ ω, f ω * g ω =
        ∑ ω, marg (univ.filter fun p => D.blk p = r) f ω * g ω /
          (univ.filter fun σ : Fin R.N → R.A =>
            ∀ i ∈ univ.filter (fun p => D.blk p = r), σ i = ω i).card := by
      intro f
      set S := univ.filter fun p => D.blk p = r with hS
      set F : (Fin R.N → R.A) → Finset (Fin R.N → R.A) :=
        fun ω => univ.filter fun σ => ∀ i ∈ S, σ i = ω i with hF
      have mF : ∀ σ ω : Fin R.N → R.A, σ ∈ F ω ↔ ∀ i ∈ S, σ i = ω i := fun σ ω => by
        simp [hF]
      have Fc : ∀ σ ω, σ ∈ F ω → F σ = F ω := fun σ ω h => by
        ext τ
        rw [mF, mF]
        exact ⟨fun e i hi => (e i hi).trans ((mF _ _).1 h i hi),
          fun e i hi => (e i hi).trans ((mF _ _).1 h i hi).symm⟩
      have e1 : ∀ ω, marg S f ω * g ω / (F ω).card = ∑ σ ∈ F ω, f σ * g σ / (F σ).card := by
        intro ω
        unfold marg
        rw [← sum_filter, sum_mul, sum_div]
        refine sum_congr rfl fun σ hσ => ?_
        rw [Fc σ ω hσ, hg σ ω ((mF _ _).1 hσ)]
      change _ = ∑ ω, marg S f ω * g ω / (F ω).card
      simp_rw [e1]
      rw [sum_comm' (t' := univ) (s' := F) (h := fun ω σ => by
        simp only [mem_univ, true_and, and_true]
        rw [mF, mF]
        exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩)]
      refine sum_congr rfl fun σ _ => ?_
      have : ((F σ).card : ℝ) ≠ 0 := by
        have : σ ∈ F σ := (mF _ _).2 fun _ _ => rfl
        exact_mod_cast (card_pos.2 ⟨σ, this⟩).ne'
      rw [sum_const, nsmul_eq_mul]
      field_simp
    rw [key D.law, key D.Pi]
    refine sum_congr rfl fun ω _ => ?_
    rw [IData.block_marg good r hr]
  -- splitting a sum over the vertices into levels
  have split : ∀ (s : Finset (V n)) (f : V n → ℝ),
      ∑ v ∈ s, f v = ∑ r ∈ Rs, ∑ v ∈ s.filter (fun v => R.lv v = r), f v := fun s f =>
    (sum_fiberwise_of_maps_to (s := s) (t := Rs) (g := R.lv) (fun v _ => R.lv_mem v) f).symm
  have devDep : ∀ (r : ℕ) (a : V n → ℝ),
      Dep (univ.filter fun p => D.blk p = r) (fun ω => ∑ v ∈ univ.filter (fun v => R.lv v = r),
        a v * ((deg (R.out ω).1 v : ℝ) - wdeg x v)) := by
    intro r a ω ω' e
    refine sum_congr rfl fun v hv => ?_
    have hr := (mem_filter.1 hv).2
    have := R.dep_deg v ω ω' (by rw [hr]; exact e)
    simp only at this
    rw [this]
  -- the late doubles
  have lateDep : ∀ (U : Finset (V n)) (r : ℕ), Dep (univ.filter fun p => D.blk p = r)
      (fun ω => (((R.out ω).2 ∩ U.filter (fun v => R.lv v = r)).card : ℝ)) := by
    intro U r ω ω' e
    have : (R.out ω).2 ∩ U.filter (fun v => R.lv v = r) =
        (R.out ω').2 ∩ U.filter (fun v => R.lv v = r) := by
      ext v
      simp only [mem_inter, mem_filter]
      refine and_congr_left fun hv => ?_
      have := R.dep_late v ω ω' (by rw [hv.2]; exact e)
      exact Iff.of_eq this
    change (((R.out ω).2 ∩ U.filter (fun v => R.lv v = r)).card : ℝ) = _
    rw [this]
  have lateMarg : ∀ v, μ.prob (fun ω => v ∈ ω.2) ≤ lateP n := by
    intro v
    rw [hμ, push_prob]
    have d : Dep (univ.filter fun p => D.blk p = R.lv v)
        (fun ω => if v ∈ (R.out ω).2 then (1 : ℝ) else 0) := by
      intro ω ω' e
      have := R.dep_late v ω ω' e
      simp only at this ⊢
      simp only [this]
    rw [one _ (R.lv_mem v) _ d]
    exact R.late_marg v
  have lateExp : ∀ U' : Finset (V n), expec μ (fun ω => Real.exp ((ω.2 ∩ U').card)) ≤
      Real.exp (K / 2 * U'.card * lateP n) := by
    intro U'
    rw [hμ, push_expec]
    have cardsplit : ∀ ω, (((R.out ω).2 ∩ U').card : ℝ) =
        ∑ r ∈ Rs, (((R.out ω).2 ∩ U'.filter (fun v => R.lv v = r)).card : ℝ) := by
      intro ω
      have := split ((R.out ω).2 ∩ U') (fun _ => 1)
      simp only [sum_const, nsmul_eq_mul, mul_one] at this
      rw [this]
      refine sum_congr rfl fun r _ => ?_
      congr 2
      ext v; simp [and_assoc]
    simp_rw [cardsplit]
    have := expect_levels good
      (fun r ω => (((R.out ω).2 ∩ U'.filter (fun v => R.lv v = r)).card : ℝ))
      (fun r => K / 2 * (U'.filter (fun v => R.lv v = r)).card * lateP n)
      (lateDep U') (fun r => by
        refine (R.late_mgf U' r).trans (le_of_eq ?_)
        congr 1; ring)
    refine this.trans (le_of_eq ?_)
    congr 1
    have total := split U' (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at total
    rw [total, mul_sum, sum_mul]
  have core : LawCore c (max 2 C) M k x Y BB μ := by
    refine ⟨fun b hb => push_wpos _ _ _ _ hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨ω, -, hp, rfl⟩ := supp b hb
      exact R.sub ω hp
    · intro b hb v
      obtain ⟨ω, -, hp, rfl⟩ := supp b hb
      exact R.deg_le ω hp v
    · intro e he
      rw [hμ, push_prob]
      obtain ⟨r, hr, d⟩ := R.dep_edge e
      have d' : Dep (univ.filter fun p => D.blk p = r)
          (fun ω => if e ∈ (R.out ω).1 then (1 : ℝ) else 0) := by
        intro ω ω' a
        have := d ω ω' a
        simp only at this ⊢
        simp only [this]
      rw [one r hr _ d']
      exact R.marginal e he
    · intro b hb
      obtain ⟨ω, -, hp, rfl⟩ := supp b hb
      exact R.late_pos ω hp
    · intro b hb
      obtain ⟨ω, -, hp, rfl⟩ := supp b hb
      exact R.late ω hp
    · -- (T2)
      intro a
      rw [hμ, push_expec]
      simp_rw [split univ (fun v => a v * ((deg (R.out _).1 v : ℝ) - wdeg x v))]
      have := expect_levels good
        (fun r ω => ∑ v ∈ univ.filter (fun v => R.lv v = r),
          a v * ((deg (R.out ω).1 v : ℝ) - wdeg x v))
        (fun r => 2 * ∑ v ∈ univ.filter (fun v => R.lv v = r), a v ^ 2)
        (fun r => devDep r a) (fun r => by
          have := R.mgf (fun v => 2 * a v) r
          have e1 : ∀ ω, 2 * ∑ v ∈ univ.filter (fun v => R.lv v = r),
              a v * ((deg (R.out ω).1 v : ℝ) - wdeg x v) =
              ∑ v ∈ univ.filter (fun v => R.lv v = r),
                2 * a v * ((deg (R.out ω).1 v : ℝ) - wdeg x v) := fun ω => by
            rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
          have e2 : 2 * (2 * ∑ v ∈ univ.filter (fun v => R.lv v = r), a v ^ 2) =
              ∑ v ∈ univ.filter (fun v => R.lv v = r), (2 * a v) ^ 2 := by
            rw [← mul_assoc, mul_sum]; exact sum_congr rfl fun v _ => by ring
          simp_rw [e1]
          rw [e2]
          exact this)
      refine this.trans (le_of_eq ?_)
      rw [← mul_sum, ← split univ (fun v => a v ^ 2)]
    · -- (T3)
      intro A l
      rw [hμ, push_expec]
      set t := -l * wP n with ht
      have eq : ∀ ω, D.law ω * Real.exp (l * (muOf (dOf M (R.out ω).1) A -
            (massIn Y A - massIn Y Aᶜ))) =
          D.law ω * Real.exp (∑ r ∈ Rs, t * ∑ v ∈ univ.filter (fun v => R.lv v = r),
            balCoeff A v * ((deg (R.out ω).1 v : ℝ) - wdeg x v)) := by
        intro ω
        rcases (IData.law_nonneg good ω).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        congr 2
        rw [balance_identity hD (R.sub ω (IData.possible_of_law good h0)) A, ← mul_sum,
          ← split univ (fun v => balCoeff A v * ((deg (R.out ω).1 v : ℝ) - wdeg x v)), ht]
        ring
      simp_rw [eq]
      have := expect_levels good
        (fun r ω => t * ∑ v ∈ univ.filter (fun v => R.lv v = r),
          balCoeff A v * ((deg (R.out ω).1 v : ℝ) - wdeg x v))
        (fun r => 2 * t ^ 2 * R.nb A r)
        (fun r ω ω' e => by
          have := devDep r (balCoeff A) ω ω' e
          simp only at this ⊢
          rw [this])
        (fun r => by
          have := R.bal A (2 * t) r
          simp_rw [← mul_assoc]
          refine this.trans (le_of_eq ?_)
          congr 1; ring)
      refine this.trans (Real.exp_le_exp.2 ?_)
      have w0 : 0 ≤ wP n := by unfold wP; linarith
      have w1 : wP n ≤ 1 := by
        unfold wP
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h
          have : 0 ≤ deltaP 0 := by unfold deltaP; positivity
          linarith
        · have := deltaP_pos h; linarith
      have t2 : t ^ 2 ≤ l ^ 2 := by
        rw [ht, mul_pow, neg_sq]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ w0 w1)
      have nbs : (∑ r ∈ Rs, (R.nb A r : ℝ)) ≤ innerCount M A := by
        exact_mod_cast R.nb_le A
      rw [← mul_sum]
      calc 2 * t ^ 2 * ∑ r ∈ Rs, (R.nb A r : ℝ) ≤ 2 * l ^ 2 * innerCount M A :=
            mul_le_mul (by linarith) nbs (sum_nonneg fun _ _ => Nat.cast_nonneg _)
              (by positivity)
        _ ≤ max 2 C * l ^ 2 * innerCount M A := by
            gcongr
            exact le_max_left _ _
    · -- (T6)
      intro L hL hL1 hLne y hy z hz
      rw [hμ, push_prob]
      have hz0 : 0 ≤ zetaP n := (Real.rpow_pos_of_pos (qP_pos n) _).le
      refine le_trans ?_ (le_trans (R.lists L hL hL1 hLne y hy z hz)
        (mul_le_mul_of_nonneg_right (le_max_right 2 C) (Real.exp_pos _).le))
      refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (IData.law_nonneg good ω)
      split_ifs with h1 h2
      · exact le_rfl
      · refine absurd (h1.trans_le ?_) h2
        have : (1 - max 2 C * zetaP n) * ∑ e ∈ L, y e ≤ (1 - C * zetaP n) * ∑ e ∈ L, y e := by
          refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun e _ => (hy e).1)
          have := mul_le_mul_of_nonneg_right (le_max_right 2 C) hz0
          linarith
        linarith
      · exact zero_le_one
      · exact le_rfl
  refine ⟨μ, ⟨core, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨ω, h, -, rfl⟩ := supp b hb
    exact R.cycles ω h
  · intro H p _ hp
    simp only [hu]
    split_ifs with h
    · exact h₀ H n h M o (holes M ∪ specialEnds M k) μ hD.inCase core.late_pos
        (fun v _ => lateMarg v) (fun U' _ => lateExp U') p hp
    · rw [prob_eq_expec]
      have : expec μ (fun b => if ¬ LateSparse M o H p b.2 then (1 : ℝ) else 0) ≤
          expec μ (fun _ => 1) :=
        sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (by dsimp only; split_ifs <;> norm_num)
          (μ.w_nonneg b hb)
      refine this.trans (le_of_eq ?_)
      unfold expec
      simp [μ.w_sum]

end Combined.Draw
