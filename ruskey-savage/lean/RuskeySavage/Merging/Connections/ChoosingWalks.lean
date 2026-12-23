module

public import RuskeySavage.Tools.Choice.SmallSums

@[expose] public section

/-!
# The lemma on disjoint connections: choosing the walks (local lemma, and masses after conditioning)

Abstract form. Independent variables `i`; failures `bad₁ i` that read the variable `i`; conflicts `bad₂ i j` that
read `i` and `j`; for each test `r`, a sum of terms `X r i` that read `i`. If the failures and the conflicts met
by one variable have a small total probability, some outcome of positive probability avoids all of them and passes
all the tests. The failures of one demand are treated as events of the local lemma; the article conditions each
demand on its own successes instead.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Paths

open Finset RuskeySavage Combined Combined.Proofs
open Classical

/-- `1 - ∑ x ≤ ∏ (1 - x)`. -/
lemma one_sub_sum_le {T : Type} (S : Finset T) (x : T → ℝ) (h0 : ∀ e, 0 ≤ x e) (h1 : ∀ e, x e ≤ 1) :
    1 - ∑ e ∈ S, x e ≤ ∏ e ∈ S, (1 - x e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [sum_insert he, prod_insert he]
    have h2 : ∏ e ∈ S, (1 - x e) ≤ 1 :=
      prod_le_one₀ (fun e _ => sub_nonneg.2 (h1 e)) fun e _ => by linarith [h0 e]
    have h3 : 0 ≤ ∏ e ∈ S, (1 - x e) := prod_nonneg fun e _ => sub_nonneg.2 (h1 e)
    nlinarith [h0 e, h1 e]

lemma exp_sub_one_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Real.exp u - 1 ≤ 2 * u := by
  have h := Real.abs_exp_sub_one_le (x := u) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h
  exact (le_abs_self _).trans h

/-- A sum over a union is at most the sum of the sums. -/
lemma sum_biUnion_le {κ T : Type} [DecidableEq T] (S : Finset κ) (U : κ → Finset T) {f : T → ℝ}
    (hf : ∀ y, 0 ≤ f y) : ∑ y ∈ S.biUnion U, f y ≤ ∑ i ∈ S, ∑ y ∈ U i, f y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := U i) (s₂ := S.biUnion U) (f := f)
    have h0 : 0 ≤ ∑ y ∈ U i ∩ S.biUnion U, f y := sum_nonneg fun y _ => hf y
    linarith

/-- Union bound, for the outcomes of nonzero weight. -/
lemma prob_cover (Pr : FinProd) {ρ : Type} [Fintype ρ] {G : Pr.Outcome → Prop} {B : ρ → Pr.Outcome → Prop}
    (h : ∀ ω, Pr.weight ω ≠ 0 → G ω → ∃ r, B r ω) : Pr.prob G ≤ ∑ r, Pr.prob (fun ω => G ω ∧ B r ω) := by
  refine le_trans ?_ (UnionBounds.prob_exists_le (P := Pr) univ fun r ω => G ω ∧ B r ω)
  refine UnionBounds.prob_mono_ae (P := Pr) fun ω hw hG => ?_
  obtain ⟨r, hr⟩ := h ω hw hG
  exact ⟨r, mem_univ r, hG, hr⟩

section

variable (Pr : FinProd) (bad₁ : Pr.ι → Pr.Outcome → Prop) (bad₂ : Pr.ι → Pr.ι → Pr.Outcome → Prop)

/-- All the events. -/
def ev : Pr.ι ⊕ (Pr.ι × Pr.ι) → Pr.Outcome → Prop := Sum.elim bad₁ fun p => bad₂ p.1 p.2

/-- The variables read by an event. -/
def dp : Pr.ι ⊕ (Pr.ι × Pr.ι) → Finset Pr.ι := Sum.elim (fun i => {i}) fun p => {p.1, p.2}

/-- The parameter of an event: twice its probability. -/
noncomputable def par (e : Pr.ι ⊕ (Pr.ι × Pr.ι)) : ℝ := 2 * Pr.prob (ev Pr bad₁ bad₂ e)

variable {bad₁ bad₂} {σ : ℝ} (hσ : 48 * σ ≤ 1) (h₁ : ∀ i, Pr.prob (bad₁ i) ≤ σ)
  (h₂ : ∀ i, ∑ j, Pr.prob (bad₂ i j) ≤ σ) (h₃ : ∀ j, ∑ i, Pr.prob (bad₂ i j) ≤ σ)

lemma par_nonneg (e : Pr.ι ⊕ (Pr.ι × Pr.ι)) : 0 ≤ par Pr bad₁ bad₂ e :=
  mul_nonneg (by norm_num) (Pr.prob_nonneg _)

include hσ h₁ h₂ h₃

/-- The parameters met by one variable. -/
lemma par_var (i : Pr.ι) : ∑ e ∈ univ.filter (fun e => i ∈ dp Pr e), par Pr bad₁ bad₂ e ≤ 1 / 8 := by
  rw [sum_filter, Fintype.sum_sum_type]
  have e1 : ∑ i', (if i ∈ dp Pr (Sum.inl i') then par Pr bad₁ bad₂ (Sum.inl i') else 0) ≤ 2 * σ := by
    rw [sum_eq_single i]
    · rw [if_pos (by simp [dp])]
      exact mul_le_mul_of_nonneg_left (h₁ i) (by norm_num)
    · intro j _ hj
      exact if_neg (by simpa [dp] using hj.symm)
    · exact fun h => absurd (mem_univ _) h
  have e2 : ∑ p : Pr.ι × Pr.ι, (if i ∈ dp Pr (Sum.inr p) then par Pr bad₁ bad₂ (Sum.inr p) else 0) ≤
      2 * σ + 2 * σ := by
    calc _ ≤ ∑ p : Pr.ι × Pr.ι, ((if p.1 = i then 2 * Pr.prob (bad₂ p.1 p.2) else 0) +
          if p.2 = i then 2 * Pr.prob (bad₂ p.1 p.2) else 0) := by
          refine sum_le_sum fun p _ => ?_
          have h0 : 0 ≤ 2 * Pr.prob (bad₂ p.1 p.2) := mul_nonneg (by norm_num) (Pr.prob_nonneg _)
          have h4 : par Pr bad₁ bad₂ (Sum.inr p) = 2 * Pr.prob (bad₂ p.1 p.2) := rfl
          rw [h4]
          by_cases hp : i ∈ dp Pr (Sum.inr p)
          · rw [if_pos hp]
            have h5 : i = p.1 ∨ i = p.2 := by simpa [dp] using hp
            rcases h5 with h5 | h5
            · rw [if_pos h5.symm]; split_ifs <;> linarith
            · rw [if_pos h5.symm]; split_ifs <;> linarith
          · rw [if_neg hp]; split_ifs <;> linarith
      _ = 2 * ∑ j, Pr.prob (bad₂ i j) + 2 * ∑ j, Pr.prob (bad₂ j i) := by
          rw [sum_add_distrib]
          congr 1
          · rw [Fintype.sum_prod_type, sum_eq_single i]
            · simp [mul_sum]
            · intro j _ hj; exact sum_eq_zero fun j' _ => if_neg hj
            · exact fun h => absurd (mem_univ _) h
          · rw [Fintype.sum_prod_type_right, sum_eq_single i]
            · simp [mul_sum]
            · intro j _ hj; exact sum_eq_zero fun j' _ => if_neg hj
            · exact fun h => absurd (mem_univ _) h
      _ ≤ 2 * σ + 2 * σ := by linarith [h₂ i, h₃ i]
  linarith

/-- The parameters met by a set of variables. -/
lemma par_set (S : Finset Pr.ι) : ∑ e ∈ univ.filter (fun e => ¬ Disjoint S (dp Pr e)),
    par Pr bad₁ bad₂ e ≤ S.card * (1 / 8) := by
  have h : (univ.filter fun e => ¬ Disjoint S (dp Pr e)) ⊆
      S.biUnion fun i => univ.filter fun e => i ∈ dp Pr e := by
    intro e he
    obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.1 (mem_filter.1 he).2
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, hi'⟩⟩
  calc _ ≤ ∑ e ∈ S.biUnion fun i => univ.filter fun e => i ∈ dp Pr e, par Pr bad₁ bad₂ e :=
        sum_le_sum_of_subset_of_nonneg h fun e _ _ => par_nonneg Pr e
    _ ≤ ∑ i ∈ S, ∑ e ∈ univ.filter (fun e => i ∈ dp Pr e), par Pr bad₁ bad₂ e := by
        exact sum_biUnion_le _ _ (f := par Pr bad₁ bad₂) fun e => par_nonneg Pr e
    _ ≤ ∑ _i ∈ S, (1 / 8 : ℝ) := sum_le_sum fun i _ => par_var Pr hσ h₁ h₂ h₃ i
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma par_lt (e : Pr.ι ⊕ (Pr.ι × Pr.ι)) : par Pr bad₁ bad₂ e ≤ 1 / 8 := by
  obtain ⟨i, hi⟩ : ∃ i, i ∈ dp Pr e := by
    rcases e with i | p
    · exact ⟨i, by simp [dp]⟩
    · exact ⟨p.1, by simp [dp]⟩
  refine le_trans ?_ (par_var Pr hσ h₁ h₂ h₃ i)
  exact single_le_sum (f := par Pr bad₁ bad₂) (fun e _ => par_nonneg Pr e) (mem_filter.2 ⟨mem_univ e, hi⟩)

/-- **Choice of the outcome.** -/
theorem select (hd₁ : ∀ i, Pr.DependsOn (bad₁ i) ({i} : Finset Pr.ι))
    (hd₂ : ∀ i j, Pr.DependsOn (bad₂ i j) ({i, j} : Finset Pr.ι)) {ρ : Type} [Fintype ρ]
    (X : ρ → Pr.ι → Pr.Outcome → ℝ) (hX : ∀ r i, Pr.DependsOn (X r i) {i}) {m₀ μ θ : ℝ} (hm₀ : 0 < m₀)
    (hX0 : ∀ r i ω, 0 ≤ X r i ω) (hX1 : ∀ r i ω, X r i ω ≤ m₀) (hμ : ∀ r, ∑ i, Pr.expect (X r i) ≤ μ)
    (hθ : Fintype.card ρ * Real.exp ((4 * μ - θ) / m₀) < 1) :
    ∃ ω, Pr.weight ω ≠ 0 ∧ (∀ i, ¬ bad₁ i ω) ∧ (∀ i j, ¬ bad₂ i j ω) ∧ ∀ r, ∑ i, X r i ω ≤ θ := by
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
  -- some outcome of positive weight passes everything
  by_contra hno
  push Not at hno
  have h6 : Pr.prob G ≤ ∑ r, Pr.prob (fun ω => G ω ∧ θ < ∑ i, X r i ω) :=
    prob_cover Pr fun ω hw hω => hno ω hw (fun i => hω (Sum.inl i)) fun i j => hω (Sum.inr (i, j))
  have h7 : Pr.prob G ≤ (Fintype.card ρ * Real.exp ((4 * μ - θ) / m₀)) * Pr.prob G := by
    refine h6.trans ((sum_le_sum fun r _ => hfail r).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  nlinarith

end

end Combined.Paths
