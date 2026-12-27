module

public import HamBip.Taylor.Main

/-!
# `TemplatesH`, the Taylor polynomial as a combination of counts of patterns with a cycle

The expansion of products in injective counts is that of `LatinSeq.Templates`.
-/

@[expose] public section

namespace HamBip.Tay

open Finset Filter Real OneFactorizations.Cumulants LatinSeq.Tpl
open LatinSeq (Bip regs Ymat pdens bsize Pat inj comps HasCycle)
open scoped Classical

noncomputable section

variable {n i : ℕ}

/-- The pattern of all the edges has at most as many components as the two kernels together. -/
theorem comps_le_cl (Ra Rb : Setoid (Fin i)) : comps (FE Ra Rb univ) ≤ cl (Ra ⊔ Rb) := by
  set H := FE Ra Rb univ with hH
  set lab : Fin i → H.graph.ConnectedComponent := fun e => H.graph.connectedComponentMk (.inl (qm Ra e)) with hlab
  have hadj : ∀ e, H.graph.Adj (.inl (qm Ra e)) (.inr (qm Rb e)) := fun e =>
    (adj_lr H _ _).2 (mem_image_of_mem (fun e => (qm Ra e, qm Rb e)) (mem_univ e))
  have hlabr : ∀ e, H.graph.connectedComponentMk (.inr (qm Rb e)) = lab e := fun e =>
    SimpleGraph.ConnectedComponent.sound (hadj e).symm.reachable
  have le : Ra ⊔ Rb ≤ Setoid.ker lab := by
    refine sup_le (fun a b h => ?_) fun a b h => ?_
    · change lab a = lab b
      simp only [hlab, qm_eq.2 h]
    · change lab a = lab b
      rw [← hlabr a, ← hlabr b, qm_eq.2 h]
  set f : Quotient (Ra ⊔ Rb) → H.graph.ConnectedComponent := Quotient.lift lab fun a b h => le h with hf
  have surj : Function.Surjective f := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      rcases u with a | b
      · obtain ⟨e, he⟩ := qm_surj Ra a
        exact ⟨Quotient.mk _ e, by simp only [hf, Quotient.lift_mk, hlab, he]⟩
      · obtain ⟨e, he⟩ := qm_surj Rb b
        exact ⟨Quotient.mk _ e, by simp only [hf, Quotient.lift_mk]; rw [← hlabr e, he]⟩
  unfold comps cl
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective f surj

theorem templatesH (form : TaylorFormH) : TemplatesH := by
  intro L
  have coeff : ∀ i, 1 ≤ i → i ≤ L → Rep L fun n j G =>
      iteratedDeriv i (fun t : ℝ => Real.log ((WH G (pdens n j)).eval t)) 0 / i.factorial := by
    intro i hi hiL
    obtain ⟨c, cb, ceq⟩ := form i hi
    set coef : ℕ → ℕ → Setoid (Fin i) → Setoid (Fin i) → Finset (Fin i) → ℝ := fun n j Ra Rb E =>
      c Ra Rb n * ((pdens n j)⁻¹) ^ E.card * (-1) ^ (univ \ E).card with hcoef
    have rep : Rep L fun n j G => ∑ q : Setoid (Fin i) × Setoid (Fin i), ∑ E ∈ (univ : Finset (Fin i)).powerset,
        coef n j q.1 q.2 E * inj (FE q.1 q.2 E) G := by
      refine Rep.sum univ fun q _ => Rep.sum _ fun E _ => ?_
      refine rep_inj _ _ _ rfl ((cl_le q.1).trans hiL) ((cl_le q.2).trans hiL) (FE q.1 q.2 E)
        (fun n j => coef n j q.1 q.2 E) ?_
      obtain ⟨C, C0, hC⟩ := cb q.1 q.2
      refine ⟨C, ?_⟩
      filter_upwards [hC, LatinSeq.Tpl.ev_bsize] with n hn hb j h1 h2
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hb.1.trans h1
      have hj0 : (0 : ℝ) < j := lt_of_lt_of_le one_pos hj1
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hb.2
      have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn1
      set χ := comps (FE q.1 q.2 E) with hχ
      have hexp : E.card + χ ≤ i + cl (q.1 ⊔ q.2) := by
        have a := comps_FE_le q.1 q.2 E
        have b := comps_le_cl q.1 q.2
        omega
      have hp : (pdens n j)⁻¹ = n / j := by rw [pdens, inv_div]
      have val : |coef n j q.1 q.2 E| = |c q.1 q.2 n| * ((n : ℝ) / j) ^ E.card := by
        simp only [hcoef]
        rw [hp, abs_mul, abs_mul, abs_pow (-1 : ℝ), abs_neg, abs_one, one_pow, mul_one,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) / j) ^ E.card)]
      have hjpow : (j : ℝ) ^ (FE q.1 q.2 E).card ≤ (j : ℝ) ^ E.card := pow_le_pow_right₀ hj1 card_image_le
      unfold LatinSeq.Tpl.Small
      rw [← hχ, val]
      refine le_trans (mul_le_mul_of_nonneg_left hjpow (by positivity)) ?_
      have e : |c q.1 q.2 n| * ((n : ℝ) / j) ^ E.card * (n : ℝ) ^ χ * (j : ℝ) ^ E.card =
          |c q.1 q.2 n| * (n : ℝ) ^ (E.card + χ) := by
        rw [div_pow, pow_add]
        have := pow_ne_zero E.card hj0.ne'
        field_simp
      rw [e]
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hexp) (abs_nonneg _)) hn
    refine rep.congr ?_
    filter_upwards [ceq] with n hn j h1 h2 G hG
    rw [hn j h1 h2 G hG, Fintype.sum_prod_type]
    refine sum_congr rfl fun Ra _ => sum_congr rfl fun Rb _ => ?_
    rw [sum_prod_Y, mul_sum]
    refine sum_congr rfl fun E _ => ?_
    simp only [hcoef]
    ring
  have poly : Rep L fun n j G => TaylorH L n j G := by
    have h : Rep L fun n j G => ∑ i ∈ Icc 1 L,
        iteratedDeriv i (fun t : ℝ => Real.log ((WH G (pdens n j)).eval t)) 0 / i.factorial :=
      Rep.sum _ fun i hi => coeff i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
    exact h
  obtain ⟨C, h⟩ := poly
  set e := (Fintype.equivFin (LatinSeq.Tpl.Idx L)).symm with he
  refine ⟨Fintype.card (LatinSeq.Tpl.Idx L), fun k => (e k).1.1.1, fun k => (e k).1.2.1.1, fun k => (e k).1.2.2,
    fun k => hasCycle_of (e k).2, fun k => card_add_comps (e k).2, C, ?_⟩
  filter_upwards [h] with n hn j h1 h2
  obtain ⟨κ, c, hc, heq⟩ := hn j h1 h2
  refine ⟨κ, fun k => c (e k), fun k => hc (e k), fun G hG => ?_⟩
  rw [heq G hG]
  congr 1
  exact (Equiv.sum_comp e fun p => c p * inj p.1.2.2 G).symm

theorem stepTaylorH : StepTaylorH := fun _ _ => taylorFormH

theorem stepTemplatesH : StepTemplatesH := templatesH

end

end HamBip.Tay
