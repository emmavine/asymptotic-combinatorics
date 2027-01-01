module

public import SteinerMatchings.Exposure.Independent

@[expose] public section

/-! Uniform conditional bounds for densities with uniform proper marginals. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {d n N : ℕ} {β H : ℝ} {D P : Fin n → ℝ} {w : Laws.Table d n}

structure Funds (d n N : ℕ) (β H : ℝ) (D : Fin n → ℝ) : Prop
    extends Charge β (H^6) D where
  dim : 4 ≤ d
  order : 0 < n
  size : 0 < N
  scale : (d:ℝ) * N * (β⁻¹)^2 ≤ n
  mean : H^6 * ∑ i, D i ≤ n * β

theorem Funds.total (h : Funds d n N β H D) {E : Finset (Fin n)} (he : E.card ≤ d * N) :
    ∑ y, cost β (H^6) D E y ≤ 3*n := by
  rw [cost_sum _ _ _ _ h.pos,Fintype.card_fin]
  have hb : (E.card:ℝ) ≤ d * (N:ℝ) := by exact_mod_cast he
  have ht := (mul_le_mul_of_nonneg_right hb (sq_nonneg β⁻¹)).trans h.scale
  have hh : β⁻¹ * (H^6 * ∑ i, D i) ≤ n := by
    rw [← div_eq_inv_mul,div_le_iff₀ h.pos]
    exact h.mean
  linarith

def Repetition (w : Laws.Table d n) := ∀ x, ¬ Function.Injective x → w x = 1

theorem iid_ignore (hw : Laws.Balanced w) {s : Finset (Fin d)} (hs : s ≠ univ) :
    ∑ x, w x * iid β N P s x = ∑ x, iid β N P s x := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt eq_univ_of_forall hs)
  refine hw.ignore i _ ?_
  intro x t
  have he : s.image (Function.update x i t) = s.image x := by
    exact image_congr (fun j hj => Function.update_of_ne (by rintro rfl; exact hi hj) _ _)
  simp only [iid,internal,ties,he]

theorem trim_ignore (hw : Laws.Balanced w) (hc : Repetition w) (hd : 4 ≤ d)
    (hβ : 0 < β) (hP : ∀ i, 0 ≤ P i)
    (s : Finset (Fin d)) :
    ∃ t : Finset (Fin d), t ≠ univ ∧
    ∀ x, (w x + 1) * iid β N P (trim s x) x ≤
      (w x + 1) * iid β N P t x + 2 * iid β N P s x := by
  by_cases hu : s = univ
  · have hs : s.Nonempty := card_pos.mp (by rw [hu,card_univ,Fintype.card_fin]; omega)
    refine ⟨s.erase (s.min' hs),fun he => notMem_erase _ _ (he.symm ▸ mem_univ _),?_⟩
    intro x
    by_cases hx : Function.Injective x
    · rw [trim,dif_pos ⟨hs,hu,hx⟩]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (iid_nonneg hβ hP _))
    · rw [trim,dif_neg (fun h => hx h.2.2),hc x hx,one_add_one_eq_two]
      exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (iid_nonneg hβ hP _))
  · refine ⟨s,hu,fun x => ?_⟩
    rw [trim,dif_neg (fun h => hu h.2.1)]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (iid_nonneg hβ hP _))

theorem trimmed_sum (hw : Laws.Balanced w) (hc : Repetition w) (b : Funds d n N β H D)
    {E : Finset (Fin n)} (he : E.card ≤ d*N) (s : Finset (Fin d)) :
    ∑ x, (w x + 1) * iid β N (cost β (H^6) D E) (trim s x) x ≤
      4 * (4^d * (n:ℝ)^d) := by
  obtain ⟨t,ht,hu⟩ := trim_ignore (N := N) hw hc b.dim b.pos (b.toCharge.pos_cost E) s
  refine (sum_le_sum (s := univ) fun x _ => hu x).trans ?_
  simp only [add_mul,one_mul,sum_add_distrib,← mul_sum,iid_ignore hw ht]
  have hh := iid_uniform b.order b.pos (b.toCharge.pos_cost E) (b.total he) b.scale
  linarith only [hh s,hh t]

theorem ties_trim (s : Finset (Fin d)) (x : Word d n) : ties (trim s x) x = ties s x := by
  unfold trim
  split
  · rename_i h
    rw [(ties_zero _ _).mpr h.2.2.injOn,(ties_zero _ _).mpr h.2.2.injOn]
  · rfl

end Exposure

end

end SteinerMatchings
