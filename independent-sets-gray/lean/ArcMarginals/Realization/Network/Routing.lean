module

public import ArcMarginals.Toolbox.Paths.Select
public import ArcMarginals.Realization.Statement

@[expose] public section

/-!
# The routing lemma, abstract core, as a law
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Realization.Network

open Finset ArcMarginals Toolbox Toolbox.Proofs Toolbox.Paths
open Classical

theorem select_law (Pr : FinProd) {bad₁ : Pr.ι → Pr.Outcome → Prop} {bad₂ : Pr.ι → Pr.ι → Pr.Outcome → Prop}
    {σ : ℝ} (hσ : 48 * σ ≤ 1) (h₁ : ∀ i, Pr.prob (bad₁ i) ≤ σ)
    (h₂ : ∀ i, ∑ j, Pr.prob (bad₂ i j) ≤ σ) (h₃ : ∀ j, ∑ i, Pr.prob (bad₂ i j) ≤ σ)
    (hd₁ : ∀ i, Pr.DependsOn (bad₁ i) ({i} : Finset Pr.ι))
    (hd₂ : ∀ i j, Pr.DependsOn (bad₂ i j) ({i, j} : Finset Pr.ι)) {ρ : Type} [Fintype ρ]
    (X : ρ → Pr.ι → Pr.Outcome → ℝ) (hX : ∀ r i, Pr.DependsOn (X r i) {i}) {m₀ μ θ : ℝ} (hm₀ : 0 < m₀)
    (hX0 : ∀ r i ω, 0 ≤ X r i ω) (hX1 : ∀ r i ω, X r i ω ≤ m₀) (hμ : ∀ r, ∑ i, Pr.expect (X r i) ≤ μ)
    (hθ : Fintype.card ρ * Real.exp ((4 * μ - θ) / m₀) ≤ 1 / 2) :
    ∃ q : Pr.Outcome → ℝ, (∀ ω, 0 ≤ q ω) ∧ ∑ ω, q ω = 1 ∧
      (∀ ω, q ω ≠ 0 → Pr.weight ω ≠ 0 ∧ (∀ i, ¬ bad₁ i ω) ∧ (∀ i j, ¬ bad₂ i j ω) ∧ ∀ r, ∑ i, X r i ω ≤ θ) ∧
      ∀ (i : Pr.ι) (E : Pr.Outcome → Prop), Pr.DependsOn E ({i} : Finset Pr.ι) →
        Realization.prob q E ≤ 4 * Pr.prob E := by
  set x := par Pr bad₁ bad₂ with hx
  have hx0 : ∀ e, 0 ≤ x e := par_nonneg Pr
  have hx8 : ∀ e, x e ≤ 1 / 8 := par_lt Pr hσ h₁ h₂ h₃
  have hx1 : ∀ e, x e ∈ Set.Ico (0 : ℝ) 1 := fun e => ⟨hx0 e, by linarith [hx8 e]⟩
  have ha : ∀ e, Pr.DependsOn (ev Pr bad₁ bad₂ e) (dp Pr e) := by
    rintro (i | ⟨i, j⟩)
    · exact hd₁ i
    · exact hd₂ i j
  have hp : ∀ e, Pr.prob (ev Pr bad₁ bad₂ e) ≤
      x e * ∏ f ∈ LocalLemma.neighbors Pr (dp Pr) e, (1 - x f) := by
    intro e
    have h1 : ∑ f ∈ LocalLemma.neighbors Pr (dp Pr) e, x f ≤ 1 / 4 := by
      have h2 : LocalLemma.neighbors Pr (dp Pr) e ⊆ univ.filter fun f => ¬ Disjoint (dp Pr e) (dp Pr f) :=
        fun f hf => mem_filter.2 ⟨mem_univ f, (mem_filter.1 hf).2.2⟩
      refine (sum_le_sum_of_subset_of_nonneg h2 fun f _ _ => hx0 f).trans
        ((par_set Pr hσ h₁ h₂ h₃ (dp Pr e)).trans ?_)
      have h3 : (dp Pr e).card ≤ 2 := by
        rcases e with i | p
        · simp [dp]
        · exact card_le_two
      have h4 : ((dp Pr e).card : ℝ) ≤ 2 := by exact_mod_cast h3
      linarith
    have h2 := one_sub_sum_le (LocalLemma.neighbors Pr (dp Pr) e) x hx0 fun e => by linarith [hx8 e]
    have h3 : x e = 2 * Pr.prob (ev Pr bad₁ bad₂ e) := rfl
    have h4 := Pr.prob_nonneg (ev Pr bad₁ bad₂ e)
    have h5 : x e * (1 / 2) ≤ x e * ∏ f ∈ LocalLemma.neighbors Pr (dp Pr) e, (1 - x f) :=
      mul_le_mul_of_nonneg_left (by linarith) (hx0 e)
    linarith
  set G : Pr.Outcome → Prop := fun ω => ∀ e, ¬ ev Pr bad₁ bad₂ e ω with hG
  have hGpos : 0 < Pr.prob G := localLemma_pos Pr _ (dp Pr) ha x hx1 hp
  -- exponential moment of one test, on the event of success
  have hmom : ∀ r, Pr.expect (fun ω => if G ω then Real.exp ((∑ i, X r i ω) / m₀) else 0) ≤
      Real.exp (4 * μ / m₀) * Pr.prob G := by
    intro r
    let Z : Pr.ι → Pr.Outcome → ℝ := fun i ω => Real.exp (X r i ω / m₀) - 1
    have hu0 : ∀ i ω, 0 ≤ X r i ω / m₀ := fun i ω => div_nonneg (hX0 r i ω) hm₀.le
    have hZ0 : ∀ i ω, 0 ≤ Z i ω := fun i ω => sub_nonneg.2 (Real.one_le_exp (hu0 i ω))
    have hZ1 : ∀ i ω, Z i ω ≤ 2 / m₀ * X r i ω := fun i ω => by
      refine (exp_sub_one_le (hu0 i ω) ((div_le_one hm₀).2 (hX1 r i ω))).trans (le_of_eq (by ring))
    have hZd : ∀ i, Pr.DependsOn (Z i) (({i} : Finset Pr.ι) : Set Pr.ι) := fun i ω η he => by
      simp only [Z]; rw [hX r i ω η (by simpa using he)]
    have h := expect_prod_cond_le Pr _ (dp Pr) ha x hx1 hp univ Z hZ0 (fun i => {i}) hZd
    have e1 : ∀ ω, ∏ i, (1 + Z i ω) = Real.exp ((∑ i, X r i ω) / m₀) := fun ω => by
      rw [sum_div, Real.exp_sum]; exact prod_congr rfl fun i _ => by simp only [Z]; ring
    have e2 : Pr.expect (fun ω => if G ω then Real.exp ((∑ i, X r i ω) / m₀) else 0) =
        Pr.expect (fun ω => if ∀ e, ¬ ev Pr bad₁ bad₂ e ω then ∏ i, (1 + Z i ω) else 0) :=
      Pr.expect_congr fun ω => by rw [e1]
    rw [e2]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Pr.prob_nonneg _))
    -- the factors are at most two
    set Δ : Pr.ι → ℝ := fun i => ∏ e ∈ univ.filter (fun e => ¬ Disjoint ({i} : Finset Pr.ι) (dp Pr e)),
      (1 - x e)⁻¹ with hΔ
    have hΔ2 : ∀ i, Δ i ≤ 2 := by
      intro i
      have h3 := par_set Pr hσ h₁ h₂ h₃ {i}
      rw [card_singleton, Nat.cast_one, one_mul] at h3
      have h4 := one_sub_sum_le (univ.filter fun e => ¬ Disjoint ({i} : Finset Pr.ι) (dp Pr e)) x hx0
        fun e => by linarith [hx8 e]
      simp only [hΔ]
      rw [prod_inv_distrib]
      refine (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans (by norm_num)
    have hΔ0 : ∀ i, 0 ≤ Δ i := fun i => prod_nonneg fun e _ => inv_nonneg.2 (by linarith [hx8 e])
    have h5 : Pr.expect (fun ω => ∏ i, (1 + Δ i * Z i ω)) = ∏ i, Pr.expect (fun ω => 1 + Δ i * Z i ω) :=
      expect_prod Pr univ (fun i ω => 1 + Δ i * Z i ω) fun i _ ω η he => by
        simp only [hZd i ω η (by simpa using he)]
    rw [h5]
    calc ∏ i, Pr.expect (fun ω => 1 + Δ i * Z i ω) ≤ ∏ i, Real.exp (4 / m₀ * Pr.expect (X r i)) := by
          refine prod_le_prod₀ (fun i _ => expect_nonneg Pr fun ω => by
            have := mul_nonneg (hΔ0 i) (hZ0 i ω); linarith) fun i _ => ?_
          calc Pr.expect (fun ω => 1 + Δ i * Z i ω) ≤ Pr.expect (fun ω => 1 + 4 / m₀ * X r i ω) := by
                refine expect_mono Pr fun ω => ?_
                have h6 : Δ i * Z i ω ≤ 2 * (2 / m₀ * X r i ω) :=
                  mul_le_mul (hΔ2 i) (hZ1 i ω) (hZ0 i ω) (by norm_num)
                have h7 : 2 * (2 / m₀ * X r i ω) = 4 / m₀ * X r i ω := by ring
                linarith
            _ = 1 + 4 / m₀ * Pr.expect (X r i) := by rw [expect_add, Pr.expect_const, expect_smul]
            _ ≤ _ := by linarith [Real.add_one_le_exp (4 / m₀ * Pr.expect (X r i))]
      _ = Real.exp (4 / m₀ * ∑ i, Pr.expect (X r i)) := by rw [← Real.exp_sum, mul_sum]
      _ ≤ Real.exp (4 * μ / m₀) := by
          rw [Real.exp_le_exp, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hμ r) (by norm_num)) hm₀.le
  -- one test fails with small probability
  have hfail : ∀ r, Pr.prob (fun ω => G ω ∧ θ < ∑ i, X r i ω) ≤
      Real.exp ((4 * μ - θ) / m₀) * Pr.prob G := by
    intro r
    rw [Pr.prob_eq_expect]
    calc _ ≤ Pr.expect (fun ω => Real.exp (-(θ / m₀)) *
          if G ω then Real.exp ((∑ i, X r i ω) / m₀) else 0) := by
          refine expect_mono Pr fun ω => ?_
          by_cases h : G ω ∧ θ < ∑ i, X r i ω
          · rw [if_pos h, if_pos h.1, ← Real.exp_add]
            refine Real.one_le_exp ?_
            have := div_le_div_of_nonneg_right h.2.le hm₀.le
            linarith
          · rw [if_neg h]
            split_ifs <;> positivity
      _ ≤ Real.exp (-(θ / m₀)) * (Real.exp (4 * μ / m₀) * Pr.prob G) := by
          rw [expect_smul]
          exact mul_le_mul_of_nonneg_left (hmom r) (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  -- an event of one demand, on the event of success
  have hev : ∀ (i : Pr.ι) (E : Pr.Outcome → Prop), Pr.DependsOn E ({i} : Finset Pr.ι) →
      Pr.prob (fun ω => G ω ∧ E ω) ≤ 2 * Pr.prob E * Pr.prob G := by
    intro i E hE
    set Z : Pr.ι → Pr.Outcome → ℝ := fun j ω => if j = i ∧ E ω then 1 else 0 with hZ
    have hZd : ∀ j, Pr.DependsOn (Z j) (({j} : Finset Pr.ι) : Set Pr.ι) := fun j ω η he => by
      by_cases c : j = i
      · subst c
        have : E ω = E η := hE ω η he
        simp only [hZ, this]
      · simp only [hZ, c, false_and, if_false]
    have h := expect_prod_cond_le Pr _ (dp Pr) ha x hx1 hp {i} Z
      (fun _ ω => by simp only [hZ]; split_ifs <;> norm_num) (fun j => {j}) hZd
    simp only [prod_singleton] at h
    set Δ : ℝ := ∏ e ∈ univ.filter (fun e => ¬ Disjoint ({i} : Finset Pr.ι) (dp Pr e)), (1 - x e)⁻¹ with hΔ
    have hΔ2 : Δ ≤ 2 := by
      have h3 := par_set Pr hσ h₁ h₂ h₃ {i}
      rw [card_singleton, Nat.cast_one, one_mul] at h3
      have h4 := one_sub_sum_le (univ.filter fun e => ¬ Disjoint ({i} : Finset Pr.ι) (dp Pr e)) x hx0
        fun e => by linarith [hx8 e]
      rw [hΔ, prod_inv_distrib]
      refine (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans (by norm_num)
    have eZ : Pr.expect (Z i) = Pr.prob E := by
      rw [Pr.prob_eq_expect]
      exact Pr.expect_congr fun ω => by simp [hZ]
    have e1 : Pr.expect (fun ω => if ∀ e, ¬ ev Pr bad₁ bad₂ e ω then 1 + Z i ω else 0) =
        Pr.prob G + Pr.prob (fun ω => G ω ∧ E ω) := by
      rw [Pr.prob_eq_expect, Pr.prob_eq_expect, ← expect_add]
      refine Pr.expect_congr fun ω => ?_
      by_cases g : G ω
      · have g' : ∀ e, ¬ ev Pr bad₁ bad₂ e ω := g
        by_cases c : E ω <;> simp [hZ, g', c, if_pos g]
      · have g' : ¬ ∀ e, ¬ ev Pr bad₁ bad₂ e ω := g
        rw [if_neg g', if_neg g, if_neg (fun c => g c.1), add_zero]
    have e2 : Pr.expect (fun ω => 1 + Δ * Z i ω) = 1 + Δ * Pr.prob E := by
      rw [expect_add, Pr.expect_const, expect_smul, eZ]
    rw [e1, e2] at h
    have h5 : Δ * Pr.prob E * Pr.prob G ≤ 2 * Pr.prob E * Pr.prob G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΔ2 (Pr.prob_nonneg _)) (Pr.prob_nonneg _)
    change Pr.prob G + _ ≤ (1 + Δ * Pr.prob E) * Pr.prob G at h
    linarith
  -- the successful outcomes
  set T : Pr.Outcome → Prop := fun ω => G ω ∧ ∀ r, ∑ i, X r i ω ≤ θ with hT
  have hTG : Pr.prob G / 2 ≤ Pr.prob T := by
    have cov : Pr.prob G ≤ Pr.prob T + ∑ r, Pr.prob (fun ω => G ω ∧ θ < ∑ i, X r i ω) := by
      have u : Pr.prob G ≤ Pr.prob T + Pr.prob (fun ω => G ω ∧ ∃ r, θ < ∑ i, X r i ω) := by
        rw [Pr.prob_eq_expect, Pr.prob_eq_expect T, Pr.prob_eq_expect (fun ω => G ω ∧ ∃ r, θ < ∑ i, X r i ω),
          ← expect_add]
        refine expect_mono Pr fun ω => ?_
        by_cases g : G ω
        · by_cases c : ∀ r, ∑ i, X r i ω ≤ θ
          · rw [if_pos g, if_pos (show T ω from ⟨g, c⟩)]
            split_ifs <;> norm_num
          · have c' : ∃ r, θ < ∑ i, X r i ω := by
              push Not at c; exact c
            rw [if_pos g, if_neg (show ¬ T ω from fun h => c h.2), if_pos ⟨g, c'⟩, zero_add]
        · rw [if_neg g]
          split_ifs <;> norm_num
      refine u.trans (add_le_add_right ?_ _)
      refine le_trans (ProbTools.prob_mono_ae (P := Pr) fun ω _ h => ?_)
        (ProbTools.prob_exists_le (P := Pr) univ fun r ω => G ω ∧ θ < ∑ i, X r i ω)
      obtain ⟨g, r, hr⟩ := h
      exact ⟨r, mem_univ r, g, hr⟩
    have s : ∑ r, Pr.prob (fun ω => G ω ∧ θ < ∑ i, X r i ω) ≤ (1 / 2) * Pr.prob G := by
      refine (sum_le_sum fun r _ => hfail r).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hθ (Pr.prob_nonneg _)
    linarith
  have hT0 : 0 < Pr.prob T := by linarith
  have mass : ∀ E : Pr.Outcome → Prop, Realization.prob (fun ω => if T ω then Pr.weight ω / Pr.prob T else 0) E =
      Pr.prob (fun ω => T ω ∧ E ω) / Pr.prob T := by
    intro E
    rw [Pr.prob_eq_expect (fun ω => T ω ∧ E ω)]
    unfold Realization.prob FinProd.expect
    rw [sum_div]
    refine sum_congr rfl fun ω _ => ?_
    by_cases c : E ω <;> by_cases t : T ω <;> simp [c, t]
  have w0 : ∀ ω, 0 ≤ Pr.weight ω := fun ω => Pr.weight_nonneg ω
  refine ⟨fun ω => if T ω then Pr.weight ω / Pr.prob T else 0, fun ω => ?_, ?_, fun ω h => ?_, fun i E hE => ?_⟩
  · change 0 ≤ if T ω then Pr.weight ω / Pr.prob T else 0
    split_ifs
    exacts [div_nonneg (w0 ω) hT0.le, le_rfl]
  · have h := mass (fun _ => True)
    have e : (fun ω => T ω ∧ True) = T := by simp
    rw [e, div_self hT0.ne'] at h
    rw [← h]
    exact sum_congr rfl fun ω _ => (if_pos trivial).symm
  · change (if T ω then Pr.weight ω / Pr.prob T else 0) ≠ 0 at h
    split_ifs at h with t
    · exact ⟨fun c => h (by rw [c, zero_div]), fun i => t.1 (Sum.inl i), fun i j => t.1 (Sum.inr (i, j)), t.2⟩
    · exact absurd rfl h
  · rw [mass, div_le_iff₀ hT0]
    have mono : Pr.prob (fun ω => T ω ∧ E ω) ≤ Pr.prob (fun ω => G ω ∧ E ω) := by
      rw [Pr.prob_eq_expect (fun ω => T ω ∧ E ω), Pr.prob_eq_expect (fun ω => G ω ∧ E ω)]
      refine expect_mono Pr fun ω => ?_
      by_cases c : T ω ∧ E ω
      · rw [if_pos c, if_pos ⟨c.1.1, c.2⟩]
      · rw [if_neg c]; split_ifs <;> norm_num
    refine (mono.trans (hev i E hE)).trans ?_
    have h := mul_le_mul_of_nonneg_left hTG (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Pr.prob_nonneg E))
    linarith

end Realization.Network
