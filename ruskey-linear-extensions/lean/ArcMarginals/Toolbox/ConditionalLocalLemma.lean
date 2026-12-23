module

public import ArcMarginals.Common.Concentration
public import ArcMarginals.Common.EdgeIsoperimetry
public import ArcMarginals.Common.FiniteProbability
public import ArcMarginals.Common.Hypercube
public import ArcMarginals.Common.LocalLemma
public import Mathlib
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# Local lemma with conditioning

Under the asymmetric condition, avoiding all the events has positive probability, and conditioning on this avoidance
multiplies the probability of an event by a controlled factor.
-/

namespace Toolbox

open Finset ArcMarginals ArcMarginals.LocalLemma

variable (P : FinProd) {E : Type} [Fintype E] [DecidableEq E] (A : E → P.Outcome → Prop)
  (dep : E → Finset P.ι)

/-- With positive probability, no event occurs (asymmetric form). -/
theorem localLemma_pos (ha : ∀ e, P.DependsOn (A e) (dep e)) (x : E → ℝ)
    (hx : ∀ e, x e ∈ Set.Ico (0 : ℝ) 1)
    (hp : ∀ e, P.prob (A e) ≤ x e * ∏ f ∈ neighbors P dep e, (1 - x f)) :
    0 < P.prob (fun ω => ∀ e, ¬ A e ω) := by
  have h := asymmetric P A dep ha x hx hp univ
  have h0 : 0 < ∏ e : E, (1 - x e) := prod_pos fun e _ => sub_pos.2 (hx e).2
  simpa using h0.trans_le h

/-- **Local lemma with conditioning.** `Pr(C and no A_e) ≤ Pr(C) ∏ (1 - x_e)⁻¹ Pr(no A_e)`, the product
being over the `e` whose variables meet those of `C`. -/
theorem localLemma_cond (ha : ∀ e, P.DependsOn (A e) (dep e)) (x : E → ℝ)
    (hx : ∀ e, x e ∈ Set.Ico (0 : ℝ) 1)
    (hp : ∀ e, P.prob (A e) ≤ x e * ∏ f ∈ neighbors P dep e, (1 - x f))
    (C : P.Outcome → Prop) (S : Finset P.ι) (hC : P.DependsOn C S) :
    P.prob (fun ω => C ω ∧ ∀ e, ¬ A e ω) ≤
      P.prob C * (∏ e ∈ univ.filter (fun e => ¬ Disjoint S (dep e)), (1 - x e)⁻¹) *
        P.prob (fun ω => ∀ e, ¬ A e ω) := by
  classical
  set I := univ.filter (fun e => ¬ Disjoint S (dep e)) with hI
  set T := univ \ I with hT
  have hprod : 0 < ∏ e ∈ I, (1 - x e) := prod_pos fun e _ => sub_pos.2 (hx e).2
  -- the events outside `I` share no variable with `C`
  have hdisj : Disjoint S (T.biUnion dep) := by
    rw [disjoint_biUnion_right]
    intro e he
    by_contra h
    exact (mem_sdiff.1 he).2 (mem_filter.2 ⟨mem_univ e, h⟩)
  have h1 : P.prob (fun ω => C ω ∧ ∀ e, ¬ A e ω) ≤ P.prob C * q P A T := by
    rw [q, ← P.prob_independent hC (avoid_dep P A dep ha T) hdisj]
    exact P.prob_mono fun ω h => ⟨h.1, fun e _ => h.2 e⟩
  have h2 : (∏ e ∈ I, (1 - x e)) * q P A T ≤ P.prob (fun ω => ∀ e, ¬ A e ω) := by
    have h := chain P A (fun e => (hx e).2) (S := univ)
      (fun U _ => step P A dep ha x hx hp U) I T (subset_univ _) disjoint_sdiff
    have hu : I ∪ T = univ := union_sdiff_of_subset (subset_univ _)
    have he : avoid P A univ = fun ω => ∀ e, ¬ A e ω := by
      funext ω
      simp [avoid]
    rw [hu] at h
    exact h.trans_eq (congrArg P.prob he)
  have hC0 : 0 ≤ P.prob C := P.prob_nonneg C
  rw [prod_inv_distrib, mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [← div_eq_inv_mul, le_div_iff₀ hprod, mul_comm]
  exact h2

end Toolbox
