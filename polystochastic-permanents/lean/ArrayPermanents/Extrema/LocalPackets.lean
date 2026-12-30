module

public import ArrayPermanents.Extrema.LocalScale
public import ArrayPermanents.Extrema.Overlap

@[expose] public section

/-! The small factors of the stationary expression and the ordinary Bernoulli factors. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

namespace Local

variable {w : Weights d n} {U v : Point d n} {C : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G} {χ : AddChar G ℂ}

open PerfectCovers.Local (Packet)

variable {η : ℝ} {B : ℕ} {E : Finset (Coord d n)}

def smallProduct (w : Weights d n) (U v : Point d n) (E : Finset (Coord d n)) :=
  main U v (level w U)^n * ∏ p ∈ Eᶜ, (1+ratio U v p)

def ordinaryProduct (w : Weights d n) (v : Point d n) (E : Finset (Coord d n)) :=
  ∏ x ∈ ordinary E, (1 + (toss w x:ℂ)*drift v x)

theorem scalar_packet (s : Scale d n B C η) (h : Input w U (phase a χ) C)
    (hc : cost w a ≤ C) :
    Packet (main U (phase a χ) (level w U)^n) ((n:ℂ)*(main U (phase a χ) (level w U)-1))
      (scalarCap d C) η := by
  let r := main U (phase a χ) (level w U)
  have he : ‖r-1‖ ≤ scalarCap d C/n := projected_bound h hc
  have hn := s.size
  have hh : ∑ _ : Fin n, ‖r-1‖ ≤ scalarCap d C := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp he
  simpa only [add_sub_cancel,prod_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,r]
    using PerfectCovers.Local.Packet.of_increments univ (fun _ : Fin n => r-1)
      hh s.pos.le s.small (fun _ _ => he.trans s.scalar)

theorem small_packet (s : Scale d n B C η) (h : Input w U (phase a χ) C)
    (hc : cost w a ≤ C) (hl : ∀ p ∉ E, rate w a p ≤ η/4) :
    Packet (smallProduct w U (phase a χ) E)
      ((n:ℂ)*(main U (phase a χ) (level w U)-1) - ∑ p ∈ E, ratio U (phase a χ) p) (bound d C) η := by
  let z := ratio U (phase a χ)
  have hz : ∑ p ∈ Eᶜ, ‖z p‖ ≤ starCap d C :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)).trans
      (ratio_total h hc)
  have hm (p : Coord d n) (hp : p ∈ Eᶜ) : ‖z p‖ ≤ η := by
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add (uniform_star h hc p)
      (center_bound h.valid a χ p)).trans ?_)
    linarith [s.localSize,hl p (mem_compl.mp hp)]
  have he := PerfectCovers.Local.Packet.of_increments Eᶜ z hz s.pos.le s.small hm
  have hj : ∑ p ∈ Eᶜ, z p = -(∑ p ∈ E, z p) := by
    rw [eq_neg_iff_add_eq_zero,add_comm,sum_add_sum_compl]
    exact h.total_zero
  rw [hj] at he
  rw [sub_eq_add_neg]
  have hc' := h.cap
  exact ((scalar_packet s h hc).combine he).relax
    (le_add_of_nonneg_right (by positivity)) s.pos.le

theorem ordinary_packet (s : Scale d n B C η) (h : Input w U (phase a χ) C)
    (hc : cost w a ≤ C) (E : Finset (Coord d n)) :
    Packet (ordinaryProduct w (phase a χ) E) (moment w (ordinary E) (drift (phase a χ)))
      (bound d C) η := by
  let f := fun x => (toss w x:ℂ)*drift (phase a χ) x
  have he (x : Cell d n) : ‖f x‖ = toss w x * ‖drift (phase a χ) x‖ := by
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (toss_nonneg h.valid x)]
  have hf : ∑ x ∈ ordinary E, ‖f x‖ ≤ scalarCap d C := by
    have hh := drift_l1 h.valid a χ univ
    rw [← cost_sum (by have := h.degree; omega) h.peak.size] at hh
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)).trans ?_
    simp only [he]
    have hp : 0 ≤ globalConstant d C := by unfold globalConstant spread; positivity
    unfold scalarCap
    linarith
  have ht (x : Cell d n) (_ : x ∈ ordinary E) : ‖f x‖ ≤ η := by
    rw [he]
    refine (mul_le_mul (toss_le h.degree s.size h.valid x)
      (drift_norm h.circle x) (norm_nonneg _) (by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring : 1/(n:ℝ)*2 = 2/n)) s.cell
  have hc' := h.cap
  have hp := starCap_nonneg d h.cap
  exact (PerfectCovers.Local.Packet.of_increments _ f hf s.pos.le s.small ht).relax
    ((le_add_of_nonneg_right hp).trans (le_add_of_nonneg_right (by positivity))) s.pos.le

end Local

end

end ArrayPermanents.Extrema
