module

public import Mathlib
public import RS.LocalLemma

/-!
# Probability tools for Section 5

A form of the local lemma in which the parameters are controlled variable by variable, and an exponential bound for the number of
events that occur among independent events.
-/

@[expose] public section

open Finset
open RuskeySavage
open scoped Classical

noncomputable section

namespace GrayFine.Sat

variable (P : FinProd)

/-- The local lemma, with a bound for the sum of the parameters of the events that depend on one variable. -/
theorem local_lemma {E : Type} [Fintype E] [DecidableEq E] (A : E → P.Outcome → Prop)
    (dep : E → Finset P.ι) (ha : ∀ e, P.DependsOn (A e) (dep e)) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (hx' : ∀ e, x e ≤ 1 / 2)
    {Θ : ℝ} (hΘ : ∀ s : P.ι, ∑ f ∈ univ.filter (fun f => s ∈ dep f), x f ≤ Θ)
    (hp : ∀ e, P.prob (A e) ≤ x e * Real.exp (-(2 * ((dep e).card * Θ)))) :
    Real.exp (-(2 * ∑ e, x e)) ≤ P.prob fun ω => ∀ e, ¬ A e ω := by
  have hexp : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → Real.exp (-(2 * y)) ≤ 1 - y := by
    intro y h0 h1
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (2 * y)]
  have hprod (S : Finset E) : Real.exp (-(2 * ∑ e ∈ S, x e)) ≤ ∏ e ∈ S, (1 - x e) := by
    rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun e _ => (Real.exp_pos _).le) fun e _ => hexp _ (hx e) (hx' e)
  have h1 : ∀ e, P.prob (A e) ≤ x e * ∏ f ∈ LocalLemma.neighbors P dep e, (1 - x f) := by
    intro e
    refine (hp e).trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ?_).trans (hprod _)) (hx e))
    have h2 : ∑ f ∈ LocalLemma.neighbors P dep e, x f ≤ (dep e).card * Θ := by
      have h3 : LocalLemma.neighbors P dep e ⊆ (dep e).biUnion fun s => univ.filter fun f => s ∈ dep f := by
        intro f hf
        obtain ⟨s, hs, hs'⟩ := not_disjoint_iff.mp (mem_filter.mp hf).2.2
        exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, hs'⟩⟩
      refine (sum_le_sum_of_subset_of_nonneg h3 fun f _ _ => hx f).trans ?_
      have h4 : ∀ T : Finset P.ι, ∑ f ∈ T.biUnion (fun s => univ.filter fun f => s ∈ dep f), x f ≤
          ∑ s ∈ T, ∑ f ∈ univ.filter (fun f => s ∈ dep f), x f := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert s T hs ih =>
          rw [biUnion_insert, sum_insert hs]
          have := sum_union_inter (s₁ := univ.filter fun f => s ∈ dep f)
            (s₂ := T.biUnion fun s => univ.filter fun f => s ∈ dep f) (f := x)
          have h5 : 0 ≤ ∑ f ∈ (univ.filter fun f => s ∈ dep f) ∩ T.biUnion (fun s => univ.filter fun f => s ∈ dep f), x f :=
            sum_nonneg fun f _ => hx f
          linarith
      refine (h4 _).trans ((sum_le_card_nsmul _ _ Θ fun s _ => hΘ s).trans_eq (nsmul_eq_mul _ _))
    linarith
  have h2 := LocalLemma.asymmetric P A dep ha x (fun e => ⟨hx e, by linarith [hx' e]⟩) h1 univ
  simp only [mem_univ, forall_const] at h2
  exact (hprod univ).trans h2

/-- The expectation of a product of functions of single variables. -/
lemma expect_prod (g : ∀ i, P.Ω i → ℝ) : P.expect (fun ω => ∏ i, g i (ω i)) = ∏ i, ∑ a, P.p i a * g i a := by
  unfold FinProd.expect FinProd.weight
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun ω _ => prod_mul_distrib.symm

/-- The probability of a set of values of one variable. -/
def pr (i : P.ι) (E : Finset (P.Ω i)) : ℝ := ∑ a ∈ E, P.p i a

lemma pr_nonneg (i : P.ι) (E : Finset (P.Ω i)) : 0 ≤ pr P i E := sum_nonneg fun a _ => P.p_nonneg i a

/-- The number of the events `ω i ∈ E i` that occur. -/
theorem count_tail (E : ∀ i, Finset (P.Ω i)) (lam : ℝ) :
    P.prob (fun ω => lam ≤ ((univ.filter fun i => ω i ∈ E i).card : ℝ)) ≤ Real.exp (-lam + 2 * ∑ i, pr P i (E i)) := by
  let g : ∀ i, P.Ω i → ℝ := fun i a => if a ∈ E i then Real.exp 1 else 1
  have hg (ω : P.Outcome) : ∏ i, g i (ω i) = Real.exp ((univ.filter fun i => ω i ∈ E i).card : ℝ) := by
    simp only [g]
    rw [← prod_filter, prod_const, ← Real.exp_nat_mul, mul_one]
  have h1 : P.prob (fun ω => lam ≤ ((univ.filter fun i => ω i ∈ E i).card : ℝ)) ≤
      Real.exp (-lam) * P.expect (fun ω => ∏ i, g i (ω i)) := by
    unfold FinProd.prob FinProd.expect
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have hw := P.weight_nonneg ω
    dsimp only
    rw [hg, mul_left_comm, ← Real.exp_add]
    split
    · next h => exact le_mul_of_one_le_right hw (Real.one_le_exp (by linarith))
    · positivity
  refine h1.trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [expect_prod, mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => ?_) fun i _ => ?_
  · simp only [g]
    have := P.p_nonneg i a
    split <;> positivity
  · have h2 : ∑ a, P.p i a * g i a = 1 + (Real.exp 1 - 1) * pr P i (E i) := by
      have h3 (a : P.Ω i) : P.p i a * g i a = P.p i a + (Real.exp 1 - 1) * (if a ∈ E i then P.p i a else 0) := by
        simp only [g]
        split <;> ring
      simp_rw [h3]
      rw [sum_add_distrib, P.p_sum, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rfl
    rw [h2]
    have h4 := Real.add_one_le_exp (2 * pr P i (E i))
    have h5 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    have h6 := mul_le_mul_of_nonneg_right h5 (pr_nonneg P i (E i))
    linarith

/-- The same bound for any set of indices whose events occur. -/
theorem count_tail' (E : ∀ i, Finset (P.Ω i)) (lam : ℝ) (N : P.Outcome → Finset P.ι) (hN : ∀ ω, ∀ s ∈ N ω, ω s ∈ E s) :
    P.prob (fun ω => lam ≤ ((N ω).card : ℝ)) ≤ Real.exp (-lam + 2 * ∑ i, pr P i (E i)) := by
  refine (P.prob_mono fun ω h => ?_).trans (count_tail P E lam)
  exact h.trans (Nat.cast_le.mpr (card_le_card fun s hs => mem_filter.mpr ⟨mem_univ _, hN ω s hs⟩))

/-- An event on one variable. -/
lemma prob_one (i : P.ι) (E : Finset (P.Ω i)) : P.prob (fun ω => ω i ∈ E) = pr P i E := by
  let g : ∀ k, P.Ω k → ℝ := Function.update (fun _ _ => 1) i fun a => if a ∈ E then 1 else 0
  have hgi : g i = fun a => if a ∈ E then 1 else 0 := Function.update_self _ _ _
  have hgk (k : P.ι) (hk : k ≠ i) : g k = fun _ => 1 := Function.update_of_ne hk _ _
  have h1 : P.prob (fun ω => ω i ∈ E) = P.expect (fun ω => ∏ k, g k (ω k)) := by
    unfold FinProd.prob FinProd.expect
    refine sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [← mul_prod_erase univ _ (mem_univ i), prod_eq_one fun k hk => by rw [hgk k (ne_of_mem_erase hk)], hgi]
    by_cases h : ω i ∈ E <;> simp [h]
  rw [h1, expect_prod, ← mul_prod_erase univ _ (mem_univ i), prod_eq_one fun k hk => ?_, mul_one, hgi, pr]
  · simp_rw [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  · rw [hgk k (ne_of_mem_erase hk)]
    simp [P.p_sum]

/-- Two independent variables. -/
lemma prob_two {i j : P.ι} (hij : i ≠ j) (E : Finset (P.Ω i)) (F : Finset (P.Ω j)) :
    P.prob (fun ω => ω i ∈ E ∧ ω j ∈ F) = pr P i E * pr P j F := by
  have h := P.prob_independent (A := fun ω => ω i ∈ E) (B := fun ω => ω j ∈ F) (S := {i}) (T := {j})
    (fun ω ω' h => by simp only [h i (by simp)]) (fun ω ω' h => by simp only [h j (by simp)])
    (by simpa using hij)
  rw [h, prob_one, prob_one]

/-- The union bound. -/
lemma prob_union {κ : Type} (S : Finset κ) (A : κ → P.Outcome → Prop) :
    P.prob (fun ω => ∃ a ∈ S, A a ω) ≤ ∑ a ∈ S, P.prob (A a) := by
  unfold FinProd.prob
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have hw := P.weight_nonneg ω
  split
  · next h =>
    obtain ⟨a, ha, h⟩ := h
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun a => if A a ω then P.weight ω else 0)
      (fun a _ => by split <;> simp [hw]) ha)
    simp [h]
  · exact sum_nonneg fun a _ => by split <;> simp [hw]

end GrayFine.Sat
