module

public import NearTransversals.AxisCover
public import NearTransversals.TripartiteLocation

@[expose] public section

/-! Bounds on the residual test, uniform in the complex marker. -/

namespace NearTransversals

open Contour Finset Prox Real

noncomputable section

def capCost (n : ℕ) := (4+2*(n:ℝ)) * (n+1)^3

theorem capCost_pos (n : ℕ) : 0 < capCost n := by unfold capCost; positivity

variable {n : ℕ} {u z : Point n} {w : Array3 n} {A : Finset (Point n)} {α ε : ℝ}

theorem Cover.uniform (h : Cover w ε A) (hn : 0 < n) (α : ℝ) (hz : UnitBlocks z) :
    ‖residual α A z‖ ≤ capCost n := by
  rw [h.residual_eq hn]
  refine (norm_sub_le _ _).trans ((add_le_add hz.test_bound (norm_sum_le _ _)).trans ?_)
  have hc : ((allAxes A).card:ℝ) ≤ 2*n+1 := by exact_mod_cast h.card_axes hn
  have hh := sum_le_sum (s := allAxes A) fun i hi => (h.axes_unit hn hi).sector_bound hz α
  rw [sum_const, nsmul_eq_mul] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hb : (1:ℝ) ≤ (n+1:ℝ)^3 := one_le_pow₀ (by simp)
  unfold capCost
  linarith

theorem cover_decay (ha : 0 ≤ α) (ha' : α ≤ 1/100) (he : ε ≤ α/10^8) (n : ℕ) :
    exp (-(α*n/2)) ≤ (1-ε)^n := by
  have hh : exp (-(α/2)) ≤ 1-ε := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hu := add_one_le_exp (α/2)
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-ε by linarith),
      mul_le_mul_of_nonneg_right he ha]
  rw [show -(α*(n:ℝ)/2) = n * (-(α/2)) by ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hh _

theorem Cover.near (h : Cover w ε A) (hn : 0 < n) (ha : 0 ≤ α)
    (ha' : α ≤ 1/100) (he : 0 ≤ ε) (he' : ε ≤ α/10^8) (hz : UnitBlocks z)
    (hu : u ∈ allAxes A) (hf : ∀ i, 1-‖overlap u z i‖^2 ≤ 256*ε) :
    ‖residual α A z‖ ≤ capCost n * exp (-(α*n/2)) := by
  classical
  have ha0 := h.axes_unit hn hu
  let B := (n+1:ℝ)^3 * exp (-(α*n/2))
  have hB : 0 ≤ B := by unfold B; positivity
  have hb : ‖test z - sector α u z‖ ≤ 3*B := by
    unfold B
    rw [← mul_assoc]
    exact ha0.sector_near hz (fun i => by linarith [hf i])
  have hv (v : Point n) (hh : v ∈ (allAxes A).erase u) : ‖sector α v z‖ ≤ B := by
    obtain ⟨hne,hv⟩ := mem_erase.mp hh
    have hu' := h.axes_unit hn hv
    apply hu'.sector_far hz ha ha'
    refine (other_axis ha0 hu' hz 0).trans ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h.axes_separate he hu hv hne 0) 2
    have hs : ε^2 ≤ ε := by nlinarith [mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith) he]
    linarith [hf 0]
  have hs := (norm_sum_le _ _).trans (sum_le_sum hv)
  rw [sum_const, nsmul_eq_mul] at hs
  have hc : (((allAxes A).erase u).card:ℝ) ≤ 2*n+1 := by
    exact_mod_cast (show ((allAxes A).erase u).card ≤ (allAxes A).card from card_erase_le).trans (h.card_axes hn)
  have he0 := hs.trans (mul_le_mul_of_nonneg_right hc hB)
  rw [h.residual_eq hn, ← add_sum_erase _ _ hu, ← sub_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hb he0).trans_eq (by unfold B capCost; ring))

theorem Cover.caps (h : Cover w ε A) (hn : 0 < n) (ha : 0 ≤ α)
    (ha' : α ≤ 1/100) (he : 0 ≤ ε) (he' : ε ≤ α/10^8) :
    Caps w ε (capCost n) (residual α A) where
  nonneg := (capCost_pos n).le
  bound _ hz := h.uniform hn α hz
  scale c u := rescale_residual c _ _ _
  small ζ _ hz hh := by
    obtain ⟨u,hu,hf⟩ := h.marked_axes hn he ζ hz hh
    exact (h.near hn ha ha' he he' hz hu hf).trans
      (mul_le_mul_of_nonneg_left (cover_decay ha ha' he' n) (capCost_pos n).le)

theorem Cover.marked_pairing (h : Cover w ε A) (hn : 0 < n) (hw : Polystochastic w)
    (ha : 0 ≤ α) (ha' : α ≤ 1/100) (he' : ε ≤ α/10^8)
    {ρ η : ℝ} (g : Gaps ε ρ η) (hr : ready ρ η n) (ζ : ℂ) :
    ‖pairing (fun z => marked w ζ z ^ n) (residual α A)‖ ≤
      capCost n * extraCost ρ η * (1-ε/4)^n :=
  (h.caps hn ha ha' g.pos.le he').pairing hw hn g hr (residual_poly _ _) ζ

end

end NearTransversals
