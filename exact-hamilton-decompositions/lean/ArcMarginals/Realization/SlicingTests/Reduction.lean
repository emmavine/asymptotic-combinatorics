module

public import ArcMarginals.Realization.Slicing.Transport
public import ArcMarginals.Realization.Witness.Condition

@[expose] public section

/-!
# The tests of the slicing from estimates on a product space
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Filter Topology ArcMarginals Realization.Witness

noncomputable section

/-- The product space with an extra uniform colour on each variable. -/
def coloured (P : FinProd) : FinProd where
  ι := P.ι
  Ω := fun i => P.Ω i × Bool
  p := fun i x => P.p i x.1 / 2
  p_nonneg := fun i x => div_nonneg (P.p_nonneg i x.1) zero_le_two
  p_sum := fun i => by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, add_halves, P.p_sum]

/-- Forgetting the colours. -/
def uncolour {P : FinProd} (ω : (coloured P).Outcome) : P.Outcome := fun i => (ω i).1

/-- The fibres of `uncolour` have the weights of `P`. -/
lemma weight_fibre (P : FinProd) (x : P.Outcome) :
    ∑ ω ∈ univ.filter (fun ω : (coloured P).Outcome => uncolour ω = x), (coloured P).weight ω
      = P.weight x := by
  classical
  have e : univ.filter (fun ω : (coloured P).Outcome => uncolour ω = x)
      = Fintype.piFinset fun i => ({x i} : Finset (P.Ω i)) ×ˢ (univ : Finset Bool) := by
    ext ω
    rw [mem_filter]
    constructor
    · rintro ⟨_, h⟩
      refine Fintype.mem_piFinset.2 fun i => ?_
      exact mem_product.2 ⟨mem_singleton.2 (congrFun h i), mem_univ _⟩
    · intro h
      exact ⟨mem_univ _, funext fun i =>
        mem_singleton.1 (mem_product.1 (Fintype.mem_piFinset.1 h i)).1⟩
  rw [e]
  unfold FinProd.weight
  refine (prod_univ_sum (fun i => ({x i} : Finset (P.Ω i)) ×ˢ (univ : Finset Bool))
    (fun i y => P.p i y.1 / 2)).symm.trans (prod_congr rfl fun i _ => ?_)
  rw [sum_product, sum_singleton]
  simp only [Fintype.sum_bool, add_halves]

/-- **What remains**: tests and a global event on the coloured space. -/
def SlicingEstimates : Prop :=
  ∀ (a B D C cd p : ℝ) (k : ℕ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → 0 < p → p ≤ 1 →
  ∀ nn : ℕ → ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∃ J : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ nv : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (W : α → β → ℝ)
      (P : FinProd) (grp : α ⊕ β → P.ι) (act : P.Outcome → Fin k → α ⊕ β → Bool),
      Bistochastic₂ W → Dispersed a D cd nn n W → HasBlockGap W univ univ ((n : ℝ) ^ (-B) / 2) →
      Real.log (Fintype.card α) ≤ (n : ℝ) ^ D →
      (∀ g, ((univ.filter fun z => grp z = g).card : ℝ) ≤ (Real.log n) ^ C) →
      (∀ x y, W x y ≠ 0 → grp (Sum.inl x) ≠ grp (Sum.inr y)) →
      (∀ ω ω' j z, ω (grp z) = ω' (grp z) → act ω j z = act ω' j z) →
      (∀ j z, P.prob (fun ω => act ω j z = true) = p) →
      (∀ ω j, (activeSet act ω j Sum.inl).card = (activeSet act ω j Sum.inr).card) →
      ∃ (Te : Tests (coloured P)) (s Δ : ℕ) (θ η : ℝ)
        (E : (coloured P).Outcome × (coloured P).Outcome × Finset P.ι → Prop) (U : Finset P.ι),
        0 < s ∧ 0 ≤ θ ∧ θ < 1 ∧ η < 1 ∧
        (∀ t, (Te.vars t).card ≤ s) ∧
        (∀ i : P.ι, (@Finset.filter Te.T (fun t => i ∈ Te.vars t) (Classical.decPred _) univ).card
          ≤ Δ) ∧
        (∀ t, (coloured P).prob (Te.fails t) ≤ θ) ∧
        16 * (s : ℝ) * ((Δ : ℝ) * θ) ≤ 1 ∧
        -- the global event is likely under the resampled law
        (∀ Jt, ResampleLaw (coloured P) Te s ((Δ : ℝ) * θ) Jt →
          prob Jt (fun o => ¬ E o) ≤ η) ∧
        -- tests and global event give the tests of every copy
        (∀ x y T, (coloured P).weight y ≠ 0 → (∀ t, ¬ Te.fails t y) → E (x, y, T) → ∀ j : Fin k,
          CopyTests W (activeSet act (uncolour y) j Sum.inl) (activeSet act (uncolour y) j Sum.inr)
            a B D p K J n) ∧
        -- numerical conditions for the density and the total variation
        (∀ t, Te.vars t ⊆ U) ∧
        2 * ((Δ : ℝ) * θ) * U.card - Real.log (1 - η)
          ≤ ε n * (k * (Fintype.card α + Fintype.card β)) ∧
        (∀ e L : ℝ, nv e L ≤ n → 4 * ((Δ : ℝ) * θ) * (n : ℝ) ^ e + η ≤ (n : ℝ) ^ (-L))

/-- **`SlicingTests`** follows from the estimates. -/
theorem slicingTests_of_estimates (h : SlicingEstimates) : SlicingTests := by
  classical
  intro a B D C cd p k ha ha1 hB hD hcd hp hp1 nn
  obtain ⟨K, hK, J, ε, hε, nv, n₀, h⟩ := h a B D C cd p k ha ha1 hB hD hcd hp hp1 nn
  refine ⟨K, hK, J, ε, hε, nv, n₀, fun n hn => ?_⟩
  intro α β _ _ _ _ W P grp act hW hdisp hgap hsize hgrp hedge hdet hprob hbal
  obtain ⟨Te, s, Δ, θ, η, E, U, s0, θ0, θ1, η1, hcard, hdeg, hθ, small, hE, himp, hU, hdens, hnv⟩ :=
    h n hn α β W P grp act hW hdisp hgap hsize hgrp hedge hdet hprob hbal
  have hdeg' : ∀ i : (coloured P).ι, (univ.filter fun t => i ∈ Te.vars t).card ≤ Δ := by
    intro i
    convert hdeg i
  obtain ⟨Jt, Wt⟩ := tests_law (coloured P) Te s Δ θ θ0 θ1 hcard hdeg' hθ small
  have hE' : (∑ o, if E o then 0 else Jt o) ≤ η := by
    refine le_trans (le_of_eq ?_) (hE Jt Wt)
    exact sum_congr rfl fun o _ => by
      by_cases c : E o
      · rw [if_pos c, if_neg (not_not_intro c)]
      · rw [if_neg c, if_pos c]
  obtain ⟨q, q0, q1, qsupp, qdens, qtv⟩ :=
    @condition (coloured P) Te s _ Jt Wt s0 E (Classical.decPred E) η η1 hE'
  set q' : P.Outcome → ℝ := fun x => ∑ ω ∈ univ.filter (fun ω => uncolour ω = x), q ω with hq'
  have push : ∀ A : P.Outcome → Prop,
      prob q' A = ∑ ω, if A (uncolour ω) then q ω else 0 := by
    intro A
    unfold prob
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (coloured P).Outcome))
      (t := (univ : Finset P.Outcome)) (g := uncolour) fun _ _ => mem_univ _]
    refine sum_congr rfl fun x _ => ?_
    simp only [hq']
    split_ifs with hx
    · exact sum_congr rfl fun ω hω => by
        have h : A (uncolour ω) := by rw [(mem_filter.1 hω).2]; exact hx
        rw [if_pos h]
    · exact (sum_eq_zero fun ω hω => by
        have h : ¬ A (uncolour ω) := by rw [(mem_filter.1 hω).2]; exact hx
        rw [if_neg h]).symm
  have pushP : ∀ A : P.Outcome → Prop,
      (coloured P).prob (fun ω => A (uncolour ω)) = P.prob A := by
    intro A
    unfold FinProd.prob
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (coloured P).Outcome))
      (t := (univ : Finset P.Outcome)) (g := uncolour) fun _ _ => mem_univ _]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [← weight_fibre P x]
      exact sum_congr rfl fun ω hω => by
        have h : A (uncolour ω) := by rw [(mem_filter.1 hω).2]; exact hx
        rw [if_pos h]
    · exact sum_eq_zero fun ω hω => by
        have h : ¬ A (uncolour ω) := by rw [(mem_filter.1 hω).2]; exact hx
        rw [if_neg h]
  refine ⟨q', fun x => sum_nonneg fun ω _ => q0 ω, ?_, ?_, ?_, ?_⟩
  · rw [← q1]
    exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  · intro x hx j
    obtain ⟨ω, hω, ne⟩ := exists_ne_zero_of_sum_ne_zero hx
    have e := (mem_filter.1 hω).2
    obtain ⟨w1, w2, z, T, hz, _⟩ := qsupp ω ne
    exact e ▸ himp z ω T w1 w2 hz j
  · intro x
    have h1 : q' x ≤ P.weight x * Real.exp (2 * ((Δ : ℝ) * θ) * U.card) / (1 - η) := by
      rw [← weight_fibre P x, sum_mul, sum_div]
      exact sum_le_sum fun ω _ => qdens U hU ω
    refine h1.trans ?_
    have pos : 0 < 1 - η := by linarith
    have e : P.weight x * Real.exp (2 * ((Δ : ℝ) * θ) * U.card) / (1 - η)
        = Real.exp (2 * ((Δ : ℝ) * θ) * U.card - Real.log (1 - η)) * P.weight x := by
      rw [Real.exp_sub, Real.exp_log pos]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hdens) (P.weight_nonneg x)
  · intro e L hL F A hF hA
    rw [push, ← pushP]
    refine (qtv F (fun ω => A (uncolour ω)) fun ω ω' hag => hA _ _ fun i hi => ?_).trans ?_
    · exact congrArg Prod.fst (hag i hi)
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hF ?_) le_rfl) (hnv e L hL)
    exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) θ0)

/-- **`StepSlicing`** from the estimates. -/
theorem stepSlicing_of_estimates (h : SlicingEstimates) : StepSlicing :=
  stepSlicing_of_tests (slicingTests_of_estimates h)

end

end Realization.Slicing
