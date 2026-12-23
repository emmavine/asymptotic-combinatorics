module

public import ArcMarginals.Toolbox.Tests

@[expose] public section

/-!
# Sums of independent variables: moments and Chernoff bounds, also after conditioning
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Proofs

open Finset ArcMarginals

variable (P : FinProd)

/-! ## Elementary facts -/

lemma expect_mono {f g : P.Outcome → ℝ} (h : ∀ ω, f ω ≤ g ω) : P.expect f ≤ P.expect g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.weight_nonneg ω)

lemma expect_nonneg {f : P.Outcome → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ P.expect f :=
  sum_nonneg fun ω _ => mul_nonneg (P.weight_nonneg ω) (h ω)

lemma expect_add (f g : P.Outcome → ℝ) :
    P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  unfold FinProd.expect; rw [← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring

lemma expect_prod (S : Finset P.ι) (f : P.ι → P.Outcome → ℝ)
    (hf : ∀ i ∈ S, P.DependsOn (f i) {i}) :
    P.expect (fun ω => ∏ i ∈ S, f i ω) = ∏ i ∈ S, P.expect (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using P.expect_const 1
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    rw [← ih fun k hk => hf k (mem_insert_of_mem hk)]
    refine P.expect_independent (S := {i}) (T := S) ?_ ?_ (by simpa using hi)
    · simpa using hf i (mem_insert_self i S)
    · intro ω η he
      exact prod_congr rfl fun k hk => hf k (mem_insert_of_mem hk) ω η fun l hl => by
        rw [Set.mem_singleton_iff.1 hl]; exact he k (mem_coe.2 hk)

section LLL

variable {T : Type} [Fintype T] [DecidableEq T] (A : T → P.Outcome → Prop) (dep : T → Finset P.ι)

open Classical in
/-- The local lemma for a nonnegative function instead of an event: conditioning on "no `A_e` occurs" costs at
most the product of the `(1 - x_e)⁻¹` over the `e` that share a variable with `f`. -/
theorem expect_cond_le (ha : ∀ e, P.DependsOn (A e) (dep e)) (x : T → ℝ)
    (hx : ∀ e, x e ∈ Set.Ico (0 : ℝ) 1)
    (hp : ∀ e, P.prob (A e) ≤ x e * ∏ f ∈ LocalLemma.neighbors P dep e, (1 - x f))
    (f : P.Outcome → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (S : Finset P.ι) (hf : P.DependsOn f S) :
    P.expect (fun ω => if ∀ e, ¬ A e ω then f ω else 0) ≤
      P.expect f * (∏ e ∈ univ.filter (fun e => ¬ Disjoint S (dep e)), (1 - x e)⁻¹) *
        P.prob (fun ω => ∀ e, ¬ A e ω) := by
  set R := (univ : Finset P.Outcome).image f with hR
  set Δ := (∏ e ∈ univ.filter (fun e => ¬ Disjoint S (dep e)), (1 - x e)⁻¹) with hΔ
  set G := P.prob (fun ω => ∀ e, ¬ A e ω) with hG
  have hlayer : ∀ ω, ∑ c ∈ R, (if f ω = c then c else 0) = f ω := fun ω => by
    rw [sum_ite_eq, if_pos (mem_image_of_mem f (mem_univ ω))]
  have h1 : P.expect (fun ω => if ∀ e, ¬ A e ω then f ω else 0) =
      ∑ c ∈ R, c * P.prob (fun ω => f ω = c ∧ ∀ e, ¬ A e ω) := by
    have : ∀ c, c * P.prob (fun ω => f ω = c ∧ ∀ e, ¬ A e ω) =
        P.expect (fun ω => c * if (f ω = c ∧ ∀ e, ¬ A e ω) then 1 else 0) := fun c => by
      rw [P.prob_eq_expect, expect_smul]
    simp only [this]
    rw [← expect_sum]
    refine P.expect_congr fun ω => ?_
    by_cases hω : ∀ e, ¬ A e ω
    · rw [if_pos hω]
      refine (hlayer ω).symm.trans (sum_congr rfl fun c _ => ?_)
      by_cases hc : f ω = c
      · rw [if_pos hc, if_pos ⟨hc, hω⟩, mul_one]
      · rw [if_neg hc, if_neg fun h => hc h.1, mul_zero]
    · rw [if_neg hω]
      exact (sum_eq_zero fun c _ => by rw [if_neg fun h => hω h.2, mul_zero]).symm
  have h2 : P.expect f = ∑ c ∈ R, c * P.prob (fun ω => f ω = c) := by
    have : ∀ c, c * P.prob (fun ω => f ω = c) =
        P.expect (fun ω => if f ω = c then c else 0) := fun c => by
      rw [P.prob_eq_expect, ← expect_smul]
      exact P.expect_congr fun ω => by split_ifs <;> simp
    simp only [this]
    rw [← expect_sum]
    exact (P.expect_congr hlayer).symm
  rw [h1, h2, sum_mul, sum_mul]
  refine sum_le_sum fun c hc => ?_
  have hc0 : 0 ≤ c := by obtain ⟨ω, -, rfl⟩ := mem_image.1 hc; exact hf0 ω
  have h3 := localLemma_cond P A dep ha x hx hp (fun ω => f ω = c) S fun ω η he => by
    simp only [hf ω η he]
  calc c * P.prob (fun ω => f ω = c ∧ ∀ e, ¬ A e ω)
      ≤ c * (P.prob (fun ω => f ω = c) * Δ * G) := mul_le_mul_of_nonneg_left (by convert h3) hc0
    _ = _ := by ring

open Classical in
/-- `E[∏ (1 + Z_i) | 𝒢] ≤ E ∏ (1 + Δ_i Z_i)`, written as
`E[1_𝒢 ∏ (1 + Z_i)] ≤ E[∏ (1 + Δ_i Z_i)] Pr(𝒢)`. `S i` is the set of variables read by `Z_i`, and `Δ_i` the
product of the `(1 - x_e)⁻¹` over the events sharing a variable with `S i`. -/
theorem expect_prod_cond_le (ha : ∀ e, P.DependsOn (A e) (dep e)) (x : T → ℝ)
    (hx : ∀ e, x e ∈ Set.Ico (0 : ℝ) 1)
    (hp : ∀ e, P.prob (A e) ≤ x e * ∏ f ∈ LocalLemma.neighbors P dep e, (1 - x f))
    {I : Type*} (s : Finset I) (Z : I → P.Outcome → ℝ) (hZ0 : ∀ i ω, 0 ≤ Z i ω)
    (S : I → Finset P.ι) (hZ : ∀ i, P.DependsOn (Z i) (S i)) :
    P.expect (fun ω => if ∀ e, ¬ A e ω then ∏ i ∈ s, (1 + Z i ω) else 0) ≤
      P.expect (fun ω => ∏ i ∈ s,
        (1 + (∏ e ∈ univ.filter (fun e => ¬ Disjoint (S i) (dep e)), (1 - x e)⁻¹) * Z i ω)) *
        P.prob (fun ω => ∀ e, ¬ A e ω) := by
  set Δ : I → ℝ := fun i => ∏ e ∈ univ.filter (fun e => ¬ Disjoint (S i) (dep e)), (1 - x e)⁻¹ with hΔ
  set G := P.prob (fun ω => ∀ e, ¬ A e ω) with hG
  have hG0 : 0 ≤ G := P.prob_nonneg _
  have hinv : ∀ e, 1 ≤ (1 - x e)⁻¹ := fun e =>
    (one_le_inv₀ (sub_pos.2 (hx e).2)).2 (by linarith [(hx e).1])
  have hexp : ∀ (c : I → ℝ) ω, ∏ i ∈ s, (1 + c i * Z i ω) =
      ∑ J ∈ s.powerset, (∏ i ∈ J, c i) * ∏ i ∈ J, Z i ω := fun c ω => by
    rw [prod_one_add]; exact sum_congr rfl fun J _ => prod_mul_distrib
  have h1 : P.expect (fun ω => if ∀ e, ¬ A e ω then ∏ i ∈ s, (1 + Z i ω) else 0) =
      ∑ J ∈ s.powerset, P.expect (fun ω => if ∀ e, ¬ A e ω then ∏ i ∈ J, Z i ω else 0) := by
    rw [← expect_sum]
    refine P.expect_congr fun ω => ?_
    split_ifs
    · have := hexp (fun _ => 1) ω
      simpa using this
    · simp
  have h2 : P.expect (fun ω => ∏ i ∈ s, (1 + Δ i * Z i ω)) =
      ∑ J ∈ s.powerset, (∏ i ∈ J, Δ i) * P.expect (fun ω => ∏ i ∈ J, Z i ω) := by
    simp only [hexp Δ]
    rw [expect_sum]
    exact sum_congr rfl fun J _ => expect_smul P _ _
  -- the factor of a union is at most the product of the factors
  have h4 : ∀ J : Finset I, (∏ e ∈ univ.filter (fun e => ¬ Disjoint (J.biUnion S) (dep e)), (1 - x e)⁻¹) ≤
      ∏ i ∈ J, Δ i := fun J => by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      rw [prod_insert hi]
      have hsub : (univ.filter fun e => ¬ Disjoint ((insert i J).biUnion S) (dep e)) ⊆
          (univ.filter fun e => ¬ Disjoint (S i) (dep e)) ∪
            univ.filter fun e => ¬ Disjoint (J.biUnion S) (dep e) := by
        intro e he
        have h5 := (mem_filter.1 he).2
        rw [biUnion_insert, disjoint_union_left, not_and_or] at h5
        exact h5.elim (fun h6 => mem_union_left _ (mem_filter.2 ⟨mem_univ _, h6⟩))
          fun h6 => mem_union_right _ (mem_filter.2 ⟨mem_univ _, h6⟩)
      have hone : ∀ U : Finset T, 1 ≤ ∏ e ∈ U, (1 - x e)⁻¹ := fun U =>
        one_le_prod₀ fun e _ => hinv e
      set U := univ.filter fun e => ¬ Disjoint (S i) (dep e)
      set U' := univ.filter fun e => ¬ Disjoint (J.biUnion S) (dep e)
      calc _ ≤ ∏ e ∈ U ∪ U', (1 - x e)⁻¹ :=
            prod_le_prod_of_subset_of_one_le₀ hsub (fun e _ => (zero_le_one.trans (hinv e)))
              fun e _ _ => hinv e
        _ ≤ (∏ e ∈ U, (1 - x e)⁻¹) * ∏ e ∈ U', (1 - x e)⁻¹ := by
            rw [← prod_union_inter]
            exact le_mul_of_one_le_right (zero_le_one.trans (hone _)) (hone _)
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (zero_le_one.trans (hone _))
  rw [h1, h2, sum_mul]
  refine sum_le_sum fun J _ => ?_
  have h3 := expect_cond_le P A dep ha x hx hp (fun ω => ∏ i ∈ J, Z i ω)
    (fun ω => prod_nonneg fun i _ => hZ0 i ω) (J.biUnion S) fun ω η he =>
      prod_congr rfl fun i hi => hZ i ω η fun k hk =>
        he k (mem_coe.2 (mem_biUnion.2 ⟨i, hi, mem_coe.1 hk⟩))
  have h5 : 0 ≤ P.expect (fun ω => ∏ i ∈ J, Z i ω) :=
    expect_nonneg P fun ω => prod_nonneg fun i _ => hZ0 i ω
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ hG0)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h4 J) h5

end LLL

end Toolbox.Proofs
