module

public import RuskeySavage.Statements.ForestReserveGrid
public import RuskeySavage.Basic.Asymptotics

@[expose] public section

/-!
# Existence of selection data

The scaling `x = f / w`, the hypotheses of the grid theorem with `a = s/2` and `ε = 10 δ`, and the properties (D1) to
(D4).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ}

lemma wdeg_add (X Y : Sym2 (V n) → ℝ) (v : V n) :
    wdeg (fun e => X e + Y e) v = wdeg X v + wdeg Y v := by
  unfold wdeg; rw [← sum_add_distrib]

lemma wdeg_sub (X Y : Sym2 (V n) → ℝ) (v : V n) :
    wdeg (fun e => X e - Y e) v = wdeg X v - wdeg Y v := by
  unfold wdeg; rw [← sum_sub_distrib]

lemma mem_levelEnds {M : Finset (Sym2 (V n))} {k : V n → ℝ} {v : V n} :
    v ∈ levelEnds M k ↔ ∃ w, s(v, w) ∈ M ∧ k v = k w := by
  classical
  unfold levelEnds; rw [mem_filter]; simp

lemma mem_specialEnds {M : Finset (Sym2 (V n))} {k : V n → ℝ} {v : V n} :
    v ∈ specialEnds M k ↔
      ∃ a b, s(a, b) ∈ M ∧ IsEvenV a ∧ ¬ IsEvenV b ∧ k a < k b ∧ (v = a ∨ v = b) := by
  classical
  unfold specialEnds; rw [mem_filter]; simp

/-- Orient an edge of the cube from its even end to its odd end. -/
lemma orient {e : Sym2 (V n)} (he : e ∈ (Q n).edgeSet) :
    ∃ u v, e = s(u, v) ∧ IsEvenV u ∧ ¬ IsEvenV v := by
  induction e using Sym2.ind with
  | h u v =>
    have := CubeParity.even_of_adj (show (Q n).Adj u v from he)
    by_cases hu : IsEvenV u
    · exact ⟨u, v, rfl, hu, fun h => this.1 h hu⟩
    · exact ⟨v, u, Sym2.eq_swap, this.2 hu, hu⟩

section

variable {c C : ℝ} {M : Finset (Sym2 (V n))} {f G₀ B : Sym2 (V n) → ℝ} {Sat : Finset (V n)}
  {k : V n → ℝ}

lemma movedW_nonneg (hf : IsWeight (freeE M) f) (e : Sym2 (V n)) : 0 ≤ movedW M k f e := by
  unfold movedW; split_ifs <;> [exact hf.nonneg e; exact le_rfl]

lemma movedW_le (hf : IsWeight (freeE M) f) (e : Sym2 (V n)) : movedW M k f e ≤ f e := by
  unfold movedW; split_ifs <;> [exact le_rfl; exact hf.nonneg e]

/-- A pair whose even end does not have a rank larger by at least `1` is saturated. -/
lemma sat_of_rank (hD : RankData c C M f G₀ B Sat k) {u v : V n} (h : s(u, v) ∈ M)
    (hu : IsEvenV u) (hv : ¬ IsEvenV v) (hk : k u ≤ k v) : u ∈ Sat ∧ v ∈ Sat := by
  have : u ∈ Sat := by
    by_contra hn
    linarith [hD.rank_pair u v h hu hv hn]
  exact ⟨this, hD.Sat_pair u v h this⟩

lemma level_sat (hM : IsMatchingOf (Q n) M) (hD : RankData c C M f G₀ B Sat k) {v : V n}
    (hv : v ∈ levelEnds M k) : v ∈ Sat := by
  obtain ⟨w, hw, hk⟩ := mem_levelEnds.1 hv
  obtain ⟨a, b, he, ha, hb⟩ := orient (hM.1 _ hw)
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (sat_of_rank hD hw ha hb hk.le).1
  · exact (sat_of_rank hD (by rwa [Sym2.eq_swap]) ha hb hk.ge).2

lemma special_sat (hD : RankData c C M f G₀ B Sat k) {v : V n} (hv : v ∈ specialEnds M k) :
    v ∈ Sat := by
  obtain ⟨a, b, h, ha, hb, hk, rfl | rfl⟩ := mem_specialEnds.1 hv
  · exact (sat_of_rank hD h ha hb hk.le).1
  · exact (sat_of_rank hD h ha hb hk.le).2

/-- The ends of a transferred edge are saturated or holes, and one of them is saturated. -/
lemma moved_sat (hM : IsMatchingOf (Q n) M) (hD : RankData c C M f G₀ B Sat k) {u v : V n}
    (h : IsMoved M k s(u, v)) :
    (u ∈ Sat ∨ v ∈ Sat) ∧ u ∈ holes M ∪ Sat ∧ v ∈ holes M ∪ Sat := by
  obtain ⟨a, b, he, ha, hb⟩ := h
  have ha' := level_sat hM hD ha
  have hb' : b ∈ holes M ∪ Sat := by
    rcases hb with hb | hb
    · exact mem_union_right _ (level_sat hM hD hb)
    · exact mem_union_left _ hb
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Or.inl ha', mem_union_right _ ha', hb'⟩
  · exact ⟨Or.inr ha', hb', mem_union_right _ ha'⟩

end

/-- Comparisons of constants used below: `τ, δ` against `q`, `q^50`, `n^{-1/2}`. -/
theorem draw_constants {c C C₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hC₁0 : 0 < C₁) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      (η n ≤ 1 ∧ tauP n ≤ 1 / 2 ∧ 10 * deltaP n < 1 / 10 ∧ (n : ℝ) ^ (-1 : ℝ) ≤ 10 * deltaP n) ∧
      (20 * deltaP n ≤ c * tauP n ^ 5 ∧ C₁ * tauP n ≤ (n : ℝ) ^ (-(1 / 2000) : ℝ) ∧
        2 * (C₁ * tauP n) ≤ qP n ^ 50) ∧
      (2 * (C / c ^ 2 * (n : ℝ) ^ (-(99 / 100) : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
        (n : ℝ) ^ (-3 : ℝ) ≤ c / (n : ℝ) ^ 2) ∧
      (4 ≤ KP n ∧ (KP n : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) ∧
        1 + tauP n ≤ (1 - 10 * deltaP n) * (1 + qP n) ∧
        tauP n ≤ (1 - 10 * deltaP n) * qP n) ∧ 2 ≤ n := by
  have p1 := hη.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  have p2 := eventually_rpow_le (show (0 : ℝ) < min (1 / 2) (c / 20) by positivity)
    (show (-(1 / 1000) : ℝ) < 0 by norm_num)
  have p3 := eventually_rpow_le (show (0 : ℝ) < 1 / 200 by norm_num)
    (show (-(6 / 1000) : ℝ) < 0 by norm_num)
  have p4 := eventually_rpow_le (show (0 : ℝ) < 10 by norm_num)
    (show (-1 : ℝ) < -(6 / 1000) by norm_num)
  have p5 := eventually_rpow_le (show (0 : ℝ) < (1 / 2) ^ 50 / (2 * C₁) by positivity)
    (show (-(1 / 1000) : ℝ) < -(1 / 2000) by norm_num)
  have p6 := eventually_rpow_le (show (0 : ℝ) < 1 / (2 * (C / c ^ 2)) by positivity)
    (show (-(99 / 100) : ℝ) < -(1 / 2) by norm_num)
  have p7 := eventually_rpow_le hc (show (-3 : ℝ) < -2 by norm_num)
  have p8 := eventually_rpow_le (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (0 : ℝ) < 1 / 100000 by norm_num)
  have p9 := eventually_rpow_le (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 100000 : ℝ) < 1 by norm_num)
  have p10 := eventually_rpow_le (show (0 : ℝ) < 1 / 8 by norm_num)
    (show (-(1 / 1000) : ℝ) < -(1 / 100000) by norm_num)
  have p11 := eventually_rpow_le (show (0 : ℝ) < 1 / 80 by norm_num)
    (show (-(6 / 1000) : ℝ) < -(1 / 100000) by norm_num)
  filter_upwards [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, eventually_ge_atTop 2]
    with n q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12
  have hn1 : 1 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [← deltaP_eq] at q3 q4 q11
  rw [Real.rpow_zero, mul_one] at q2 q3
  rw [Real.rpow_zero] at q8
  change tauP n ≤ _ at q2 q5 q10
  have hτ0 := tauP_pos hn1
  have hδ0 := deltaP_pos hn1
  have hq0 := qP_pos n
  obtain ⟨b1, b2⟩ := qP_bounds hn1
  obtain ⟨b3, b4⟩ := KP_bounds hn1
  have r1 : tauP n ≤ 1 / 2 := q2.trans (min_le_left _ _)
  have r2 : tauP n ≤ c / 20 := q2.trans (min_le_right _ _)
  have r3 : tauP n ≤ qP n / 4 := by
    have : tauP n ≤ 1 / 8 * (n : ℝ) ^ (-(1 / 100000) : ℝ) := q10
    have b2' : (n : ℝ) ^ (-(1 / 100000) : ℝ) < 2 * qP n := b2
    linarith
  have r4 : 10 * deltaP n ≤ qP n / 4 := by
    have : deltaP n ≤ 1 / 80 * (n : ℝ) ^ (-(1 / 100000) : ℝ) := q11
    have b2' : (n : ℝ) ^ (-(1 / 100000) : ℝ) < 2 * qP n := b2
    linarith
  have r5 : 10 * deltaP n ≤ 1 / 20 := by linarith
  have hP0 : 0 < (n : ℝ) ^ (-(1 / 2000) : ℝ) := Real.rpow_pos_of_pos hnp _
  have r6 : C₁ * tauP n ≤ (1 / 2) ^ 50 / 2 * (n : ℝ) ^ (-(1 / 2000) : ℝ) := by
    calc C₁ * tauP n ≤ C₁ * ((1 / 2) ^ 50 / (2 * C₁) * (n : ℝ) ^ (-(1 / 2000) : ℝ)) :=
          mul_le_mul_of_nonneg_left q5 hC₁0.le
      _ = _ := by field_simp
  have r7 : (1 / 2 : ℝ) ^ 50 * (n : ℝ) ^ (-(1 / 2000) : ℝ) ≤ qP n ^ 50 := by
    have e2 : ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 100000) : ℝ)) ^ 50 ≤ qP n ^ 50 :=
      pow_le_pow_left₀ (by positivity) (by
        have b2' : (n : ℝ) ^ (-(1 / 100000) : ℝ) < 2 * qP n := b2
        linarith) 50
    have e3 : ((n : ℝ) ^ (-(1 / 100000) : ℝ)) ^ 50 = (n : ℝ) ^ (-(1 / 2000) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnp.le]; norm_num
    rwa [mul_pow, e3] at e2
  refine ⟨⟨q1, r1, by linarith, q4⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, q12⟩
  · have : deltaP n = tauP n * tauP n ^ 5 := by unfold deltaP; ring
    rw [this]
    have h5 : 0 < tauP n ^ 5 := pow_pos hτ0 5
    nlinarith
  · refine r6.trans ?_
    have : ((1 / 2 : ℝ) ^ 50 / 2) ≤ 1 := by norm_num
    nlinarith
  · linarith
  · have hcc : 0 < C / c ^ 2 := by positivity
    calc 2 * (C / c ^ 2 * (n : ℝ) ^ (-(99 / 100) : ℝ))
        ≤ 2 * (C / c ^ 2 * (1 / (2 * (C / c ^ 2)) * (n : ℝ) ^ (-(1 / 2) : ℝ))) := by gcongr
      _ = (n : ℝ) ^ (-(1 / 2) : ℝ) := by field_simp
  · refine q7.trans (le_of_eq ?_)
    rw [Real.rpow_neg hnp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_eq_mul_inv]
  · have : (4 : ℝ) ≤ KP n := by linarith
    exact_mod_cast this
  · have b4' : (KP n : ℝ) < 2 * (n : ℝ) ^ (1 / 100000 : ℝ) := b4
    linarith
  · nlinarith
  · nlinarith

/-- The reserve theorem and the ordering of the vertices give `StepRanks`: the reserve is taken for `ρ = τ²`, which
lies between
`n^{-1/3}` and `1/2` for `n` large. -/
theorem stepRanks_of (hR : StepReserve) (hO : StepOptimum) : StepRanks := by
  obtain ⟨c, C, hc, hC, n₁, hO⟩ := hO
  have ev : ∀ᶠ n : ℕ in atTop, tauP n ^ 2 ≤ 1 / 2 := by
    filter_upwards [eventually_rpow_le (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (-(1 / 500) : ℝ) < 0 by norm_num), eventually_ge_atTop 1] with n h h1
    rw [Real.rpow_zero, mul_one] at h
    have hnp : (0 : ℝ) < n := by exact_mod_cast h1
    have : tauP n ^ 2 = (n : ℝ) ^ (-(1 / 500) : ℝ) := by
      rw [tauP, ← Real.rpow_natCast, ← Real.rpow_mul hnp.le]; norm_num
    rw [this]; exact h
  obtain ⟨n₂, h₂⟩ := exists_forall_ge ev
  refine ⟨c, C, hc, hC, max 3 (max n₁ n₂), fun n hn M o hM ho => ?_⟩
  have h3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlow : (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ tauP n ^ 2 := by
    have : tauP n ^ 2 = (n : ℝ) ^ (-(1 / 500) : ℝ) := by
      rw [tauP, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [this]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  obtain ⟨P, X, hPX⟩ := hR n h3 M (tauP n ^ 2) hM hlow
    (h₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  exact hO n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) M o P X hM ho hPX

/-- **The existence of selection data**. -/
theorem stepDrawData_of (hR : StepRanks) (hG : StepGrid) (hX : StepExtremes) : StepDrawData := by
  classical
  obtain ⟨c, C, hc, hC, n₁, hR⟩ := hR
  obtain ⟨n₄, hX⟩ := hX c C hc hC
  obtain ⟨η, hη, n₂, hG⟩ := hG (1 / 2000) 1 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  set C₁ := C / c ^ 2 + C + 4 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have ev := draw_constants hc hC hC₁0 hη
  obtain ⟨n₃, h₃⟩ := exists_forall_ge ev
  refine ⟨max n₄ (max n₁ (max n₂ n₃)), fun n hn M o hM ho => ?_⟩
  have hn4 : n₄ ≤ n := (le_max_left _ _).trans hn
  replace hn : max n₁ (max n₂ n₃) ≤ n := (le_max_right _ _).trans hn
  obtain ⟨⟨hη1, hτ2, hε1, hε2⟩, ⟨hδ, hQa, hQ50⟩, ⟨hoff, hfl⟩, ⟨hK4, hKn, hhole, hspec⟩, hn2⟩ :=
    h₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨f, G₀, B, Sat, k, hD⟩ := hR n ((le_max_left _ _).trans hn) M o hM ho
  have hn1 : 1 ≤ n := by omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn1
  have hτ0 := tauP_pos hn1
  have hδ0 := deltaP_pos hn1
  -- the forest after the transfer, and the reserve
  set J := movedW M k f with hJ
  set f' : Sym2 (V n) → ℝ := fun e => f e - J e with hf'
  set Y : Sym2 (V n) → ℝ := fun e => (G₀ e + B e) + J e with hY
  have hJ0 : ∀ e, 0 ≤ J e := movedW_nonneg hD.f_weight
  have hJf : ∀ e, J e ≤ f e := movedW_le hD.f_weight
  have hJoff : ∀ e, e ∉ freeE M → J e = 0 := fun e he =>
    le_antisymm ((hJf e).trans (hD.f_weight.off e he).le) (hJ0 e)
  have hf'w : IsWeight (freeE M) f' := ⟨fun e => sub_nonneg.2 (hJf e), fun e he => by
    simp only [hf']; rw [hD.f_weight.off e he, hJoff e he, sub_self]⟩
  have hYw : IsWeight (freeE M) Y := ⟨fun e => add_nonneg
      (add_nonneg (hD.G_weight.nonneg e) (hD.B_weight.nonneg e)) (hJ0 e), fun e he => by
    simp only [hY]; rw [hD.G_weight.off e he, hD.B_weight.off e he, hJoff e he]; norm_num⟩
  have hsub : wsupp f' ⊆ wsupp f := by
    intro e he
    rw [mem_wsupp] at he ⊢
    intro h0
    exact he (by simp only [hf']; linarith [hJ0 e, hJf e])
  have hJdeg : ∀ v, 0 ≤ wdeg J v := fun v => sum_nonneg fun _ _ => hJ0 _
  have hYdeg : ∀ v, wdeg Y v = (wdeg G₀ v + wdeg B v) + wdeg J v := fun v => by
    rw [hY, wdeg_add (fun e => G₀ e + B e) J, wdeg_add]
  have hf'deg : ∀ v, wdeg f' v = wdeg f v - wdeg J v := fun v => wdeg_sub f J v
  have hf'le : ∀ v, wdeg f' v ≤ wdeg f v := fun v => by rw [hf'deg]; linarith [hJdeg v]
  set r : V n → ℝ := fun v => wdeg G₀ v + wdeg B v with hr
  have hrY : ∀ v, r v ≤ wdeg Y v := fun v => by rw [hYdeg]; linarith [hJdeg v]
  have hr0 : ∀ v, 0 < r v := fun v => (by positivity : 0 < c * tauP n ^ 5).trans_le (hD.r_low v)
  have hrr : ∀ u v, r u * r v ≤ wdeg Y u * wdeg Y v := fun u v =>
    mul_le_mul (hrY u) (hrY v) (hr0 v).le ((hr0 u).le.trans (hrY u))
  -- quotient of the three parts
  have hGq : ∀ u v, G₀ s(u, v) ≤ C / c ^ 2 * (n : ℝ) ^ (-(99 / 100) : ℝ) * (r u * r v) := by
    intro u v
    have h1 : (c * tauP n ^ 5) * (c * tauP n ^ 5) ≤ r u * r v :=
      mul_le_mul (hD.r_low u) (hD.r_low v) (by positivity) (hr0 u).le
    have h2 : tauP n ^ 10 = (n : ℝ) ^ (-(1 / 100) : ℝ) := by
      rw [tauP, ← Real.rpow_natCast, ← Real.rpow_mul hnp.le]; norm_num
    have h3 : (n : ℝ) ^ (-(99 / 100) : ℝ) * (n : ℝ) ^ (-(1 / 100) : ℝ) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_add hnp, ← Real.rpow_neg_one]; norm_num
    calc G₀ s(u, v) ≤ C / n := hD.G_high _
      _ = C / c ^ 2 * (n : ℝ) ^ (-(99 / 100) : ℝ) * ((c * tauP n ^ 5) * (c * tauP n ^ 5)) := by
          have : (c * tauP n ^ 5) * (c * tauP n ^ 5) = c ^ 2 * tauP n ^ 10 := by ring
          rw [this, h2, div_eq_mul_inv C (n : ℝ), ← h3]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hJq : ∀ u v, J s(u, v) ≤ 4 * tauP n * (wdeg Y u * wdeg Y v) := by
    intro u v
    by_cases hm : IsMoved M k s(u, v)
    · obtain ⟨h1, h2, h3⟩ := moved_sat hM.1 hD hm
      have e1 := (hD.r_sat u h2).trans (hrY u)
      have e2 := (hD.r_sat v h3).trans (hrY v)
      have e3 : f s(u, v) ≤ tauP n := by
        rcases h1 with h1 | h1
        · exact (hD.f_weight.le_wdeg u v).trans (hD.f_sat u h1)
        · rw [Sym2.eq_swap]; exact (hD.f_weight.le_wdeg v u).trans (hD.f_sat v h1)
      have e4 : (1 / 2 : ℝ) * (1 / 2) ≤ wdeg Y u * wdeg Y v :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      calc J s(u, v) ≤ tauP n := (hJf _).trans e3
        _ = 4 * tauP n * (1 / 2 * (1 / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by positivity)
    · have : J s(u, v) = 0 := by rw [hJ]; unfold movedW; rw [if_neg hm]
      rw [this]
      exact mul_nonneg (by positivity) (mul_nonneg (hYw.wdeg_nonneg u) (hYw.wdeg_nonneg v))
  have hpow99 : (n : ℝ) ^ (-(99 / 100) : ℝ) ≤ tauP n :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
  have hYq : QuotLe Y (C₁ * tauP n) := by
    intro u v
    have h0 : 0 ≤ wdeg Y u * wdeg Y v := mul_nonneg (hYw.wdeg_nonneg u) (hYw.wdeg_nonneg v)
    have e1 : G₀ s(u, v) ≤ C / c ^ 2 * tauP n * (wdeg Y u * wdeg Y v) :=
      (hGq u v).trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow99 (by positivity)) (hrr u v)
        (mul_nonneg (hr0 u).le (hr0 v).le) (by positivity))
    have e2 : B s(u, v) ≤ C * tauP n * (wdeg Y u * wdeg Y v) :=
      (hD.B_quot u v).trans (mul_le_mul_of_nonneg_left (hrr u v) (by positivity))
    have e3 := hJq u v
    calc Y s(u, v) = G₀ s(u, v) + B s(u, v) + J s(u, v) := rfl
      _ ≤ _ := by rw [hC₁]; linarith
  -- application of the grid
  have hKq : 1 / (KP n : ℝ) = qP n := rfl
  obtain ⟨x, W, hxw, hxs, hxg, hxS, hxh, hxc, hWw, hWd, hWl, hWf, hWq⟩ :=
    hG n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) (10 * deltaP n) (KP n)
      (by positivity) hε1 hε2 ⟨_, rfl⟩ hK4 hKn M o f' Y (specialEnds M k) hM ho hf'w hYw
      (hD.f_forest.mono hsub)
      (fun v => by rw [hf'deg, hYdeg]; linarith [hD.total v])
      (fun v => by linarith [hD.r_low v, hrY v])
      (fun e he => by
        have := hD.G_low e he
        have h1 : G₀ e ≤ Y e := by
          simp only [hY]; linarith [hD.B_weight.nonneg e, hJ0 e]
        exact hfl.trans (this.trans h1))
      (fun u v => (hYq u v).trans (mul_le_mul_of_nonneg_right hQa
        (mul_nonneg (hYw.wdeg_nonneg u) (hYw.wdeg_nonneg v))))
      (fun v hv => (hf'le v).trans ((hD.f_hole v hv).trans (by rw [hKq]; exact hhole)))
      (fun v hv => ⟨hD.Sat_covered v (special_sat hD hv),
        (hf'le v).trans ((hD.f_sat v (special_sat hD hv)).trans (by rw [hKq]; exact hspec))⟩)
  have hYpos : ∀ v, 0 < wdeg Y v := fun v => (hr0 v).trans_le (hrY v)
  -- from the quotient of `Y` to that of `W`
  have hquot : ∀ (θ : ℝ) (u v : V n), 0 ≤ θ → Y s(u, v) ≤ θ * (wdeg Y u * wdeg Y v) →
      W s(u, v) ≤ 2 * θ * (wdeg W u * wdeg W v) := by
    intro θ u v hθ h
    have hp : 0 < wdeg Y u * wdeg Y v := mul_pos (hYpos u) (hYpos v)
    have hWn : 0 ≤ wdeg W u * wdeg W v := mul_nonneg (hWw.wdeg_nonneg u) (hWw.wdeg_nonneg v)
    refine le_of_mul_le_mul_right ?_ hp
    calc W s(u, v) * (wdeg Y u * wdeg Y v) ≤ (1 + η n) * Y s(u, v) * (wdeg W u * wdeg W v) :=
          hWq u v
      _ ≤ 2 * (θ * (wdeg Y u * wdeg Y v)) * (wdeg W u * wdeg W v) := by
          refine mul_le_mul_of_nonneg_right ?_ hWn
          exact mul_le_mul (by linarith) h (hYw.nonneg _) (by norm_num)
      _ = _ := by ring
  refine ⟨k, x, W, wsupp fun e => B e + J e, ?_⟩
  exact
    { maximal := hM
      inCase := ho
      BB_sub := fun e he => by
        by_contra hn
        rw [mem_wsupp] at he
        exact he (by rw [hD.B_weight.off e hn, hJoff e hn, add_zero])
      order := fun u v he hu hv => (hD.rank_free u v he hu hv).1
      x_weight := hxw
      x_grid := hxg
      x_forest := hD.f_forest.mono (hxs.trans hsub)
      x_rank := fun u v he => by
        have hfe := mem_wsupp.1 (hsub (hxs he))
        have hfree := hD.f_weight.mem_of_ne hfe
        obtain ⟨a, b, hab, ha, hb⟩ := orient (mem_freeE.1 hfree).1
        rw [hab] at hfe hfree
        have := (hD.rank_free a b hfree ha hb).2 hfe
        rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this.symm
        · exact this
      x_special := hxS
      x_hole := hxh
      x_covered := hxc
      x_level := fun u v he hu => by
        have hfe := mem_wsupp.1 (hxs he)
        have hnm : ¬ IsMoved M k s(u, v) := fun hm => hfe (by
          simp only [hf', hJ]; unfold movedW; rw [if_pos hm, sub_self])
        exact ⟨fun hv => hnm ⟨u, v, rfl, hu, Or.inl hv⟩, fun hv => hnm ⟨u, v, rfl, hu, Or.inr hv⟩⟩
      Y_weight := hWw
      Y_deg := hWd
      Y_low := hWl
      Y_high := fun v => by
        rw [hWd]
        have h1 : (bdem M v : ℝ) ≤ 2 := by exact_mod_cast Nat.sub_le 2 _
        have h2 := hxw.wdeg_nonneg v
        nlinarith
      -- `33 = 6·3 + 4·1 + 11`
      Y_floor := fun e he => by have := hWf e he; norm_num at this ⊢; exact this
      Y_quot := fun u v => (hquot _ u v (by positivity) (hYq u v)).trans
        (mul_le_mul_of_nonneg_right hQ50 (mul_nonneg (hWw.wdeg_nonneg u) (hWw.wdeg_nonneg v)))
      Y_quot_off := fun u v he hb => by
        have h0 : B s(u, v) + J s(u, v) = 0 := by
          by_contra h; exact hb (mem_wsupp.2 h)
        have hB0 : B s(u, v) = 0 := by
          linarith [hD.B_weight.nonneg s(u, v), hJ0 s(u, v)]
        have hY0 : Y s(u, v) = G₀ s(u, v) := by
          simp only [hY]; linarith
        refine (hquot (C / c ^ 2 * (n : ℝ) ^ (-(99 / 100) : ℝ)) u v (by positivity) ?_).trans
          (mul_le_mul_of_nonneg_right hoff
            (mul_nonneg (hWw.wdeg_nonneg u) (hWw.wdeg_nonneg v)))
        rw [hY0]
        exact (hGq u v).trans (mul_le_mul_of_nonneg_left (hrr u v) (by positivity))
      extremes := fun G hG hd => hX n hn4 M f G₀ B Sat k hM hD G (hG.trans hxs) hd }

end Combined
