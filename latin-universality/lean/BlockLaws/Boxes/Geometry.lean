module

public import BlockLaws.Boxes.Coordinates
public import BlockLaws.Boxes.Quadratic
public import BlockLaws.Covariance.Gram
public import BlockLaws.Model.Latin

@[expose] public section

namespace BlockLaws.Boxes
open Finset Matrix BlockLaws.Covariance BlockLaws.Comparison.Lattice

noncomputable section

variable {n i j k : ℕ} {ℓ : Period i j k} {η : ℝ} {Q : Square n}
    {s : Sizes i} {t : Sizes j} {u : Sizes k}

def loss (η : ℝ) : ℝ := markLoss 1 1 1 * (1/η)^6

def coefficient (i j k : ℕ) (η : ℝ) := 1 + loss η * Fintype.card (Block 1 i j k)

theorem loss_pos (hη : 0 < η) : 0 < loss η := by unfold loss markLoss; positivity

theorem coefficient_pos (i j k : ℕ) (hη : 0 < η) : 0 < coefficient i j k η := by
  have hh := loss_pos hη
  unfold coefficient
  positivity

theorem Interior.lower (h : Interior n η s) (hη : 0 < η) (c : Colour i) :
    1 ≤ (1/η) * prob n s c := by
  rw [one_div,inv_mul_eq_div,one_le_div hη]
  exact h.2 c

theorem Interior.valid (h : Interior n η s) (hi : 0 < i) (hη : 0 < η)
    (hscale : 1/η ≤ scale n) (hn : 0 < n) : Valid n s := by
  refine ⟨hi,h.1,fun c => ?_⟩
  have hh : scale n ≤ scale n^4 := le_self_pow₀ (scale_ge hn) (by decide)
  exact (h.lower hη c).trans (mul_le_mul_of_nonneg_right
    (hscale.trans hh) (hη.le.trans (h.2 c)))

theorem latin_coercive (hn : 0 < n) (hη : 0 < η) (Q : Square n)
    (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (hs' : Interior n η s) (ht' : Interior n η t) (hu' : Interior n η u) :
    Coercive (V (incidence Q) s t u) (loss η) :=
  block_coercive (pair_coercive (gram_coercive hn zero_lt_one (incidence_generates Q))
    (hs.law hn) (ht.law hn) (hs'.lower hη) (ht'.lower hη)) (hu.law hn) (hu'.lower hη)

structure Geometry (ℓ : Period i j k) (a : Target i j k) (μ : Block 1 i j k → ℝ)
    (R : Target i j k → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ R y
  corner : ∀ y, |R (start ℓ a y) - R y| ≤ b * (R y + 2)
  middle : ∀ y, R (halfway μ y) ≤ R y / 2 + 2

theorem geometry (hn : 0 < n) (hη : 0 < η) (h : GoodPeriod ℓ) (hp : 0 < peak ℓ)
    (hc : Coercive (V (incidence Q) s t u) (loss η))
    (hv : 0 < (V (incidence Q) s t u).det)
    (hb : coefficient i j k η * ((peak ℓ:ℝ)/n) ≤ 1) (a : Target i j k) :
    Geometry ℓ a (mean n (fun _ => 1) s t u)
      (radiusSq (incidence Q) (fun _ => 1) s t u) (coefficient i j k η * ((peak ℓ:ℝ)/n)) := by
  let z := deltaVec n (fun _ : Fin 1 => 1) s t u
  let μ := mean n (fun _ : Fin 1 => 1) s t u
  have hV := isUnit_iff_ne_zero.mpr hv.ne'
  have hk := loss_pos hη
  have hb₀ : 0 < coefficient i j k η * ((peak ℓ:ℝ)/n) :=
    mul_pos (coefficient_pos _ _ _ hη) (by positivity)
  refine ⟨fun y => (dual_estimate hV hc hk (z y)).1,?_,?_⟩
  · intro y
    have hw := small_vector hV hc hk _ (start_vector hn h (fun _ => 1) s t u a y)
    have hh := dual_difference hV hc hk hb₀ hb (z y) _ hw
    change |dual _ (z y + (z (start ℓ a y) - z y)) - _| ≤ _ at hh
    rw [add_sub_cancel] at hh
    exact hh
  · intro y
    have hw := small_vector hV hc hk _ (halfway_vector hn hp (fun _ => 1) s t u y)
    have hh := dual_halfway hV hc hk (z y) _ (hw.trans (pow_le_one₀ hb₀.le hb))
    change dual _ ((1/2:ℝ) • z y + (z (halfway μ y) - (1/2:ℝ) • z y)) ≤ _ at hh
    rw [add_sub_cancel] at hh
    exact hh

end
end BlockLaws.Boxes
