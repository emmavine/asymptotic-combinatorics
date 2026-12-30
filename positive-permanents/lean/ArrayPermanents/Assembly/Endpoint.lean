module

public import ArrayPermanents.Assembly.Scale

@[expose] public section

/-! At the complete length, comparison with the sum of stationary weights. -/

namespace ArrayPermanents.Assembly

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Bundles Caps Multi

variable {d n k q : ℕ} {w : Weights d n} {u : Bundle d n}
  {A : Finset (Bundle d n)} {α ε δ t C R : ℝ}


theorem origin_weight (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) :
    weight w (lift (origin d n)) = 1 := by
  rw [weight,level_lift hd hn,origin_value hw hd hn,origin_lift d hn]
  simp

theorem Bounds.endpoint {η : ℝ} (h : Bounds w A α ε C R (η/4)) (hC : 0 < C) (hη : 0 < η)
    (hc : (C+1)/(n:ℝ) ≤ η/4) (hr : 1/(n:ℝ) ≤ η/2) :
    ‖(value w:ℂ) - (multiplier w:ℂ) * (∑ u ∈ A.image lift, weight w u)/(n:ℂ)‖ ≤ η := by
  have hd := h.dim
  have hn := h.size
  rw [sum_image (lift_inj hn).injOn]
  apply Cubic.assemble hn A h.count (sector w n ⌊α*n⌋₊)
    (fun u => weight w (lift u)) _ _ hη
  · have hh := h.total n le_rfl
    rw [top_normalized w (by omega) hn,Complex.ofReal_mul,Complex.ofReal_natCast] at hh
    refine hh.trans (le_trans ?_ hr)
    simpa only [pow_one] using power_compare hn (show 1 ≤ d by omega) zero_le_one
  intro u hu
  rw [multiplier,if_neg (by omega : d ≠ 3),Complex.ofReal_one,one_mul]
  by_cases hx : u = origin d n
  · rw [hx,origin_weight (by omega) hn h.valid]
    exact (h.center_bound hC).trans hc
  exact (h.outside _ hu hx).1

theorem stationary (h : Uniform d) : StationaryFormula d := by
  obtain ⟨α,ε,C,R,he,hC,_,hs⟩ := h
  let B := max 1089 (1/ε)
  have hb : 1089 ≤ B := le_max_left _ _
  have hb' : 1 ≤ B*ε := (div_le_iff₀ he).mp (le_max_right _ _)
  refine ⟨B,by linarith,?_⟩
  intro η hη
  obtain ⟨N,hN,hs⟩ := hs (η/4) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt ((C+1)/(η/4))
  refine ⟨N+M,by omega,?_⟩
  intro n hn w hw
  obtain ⟨A,hA⟩ := hs n (by omega) w hw
  have hd := hA.dim
  have hn' := hA.size
  have hc : (C+1)/(n:ℝ) ≤ η/4 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hM.le.trans (Nat.cast_le.mpr (by omega)))
  have hr : 1/(n:ℝ) ≤ η/2 := by
    have hh := div_le_div_of_nonneg_right (by linarith : 1 ≤ C+1)
      (Nat.cast_nonneg (α:=ℝ) n)
    linarith
  exact ⟨A.image lift,hA.cover.family hw (by omega) hn' hA.width.tiny hb hb',
    hA.endpoint hC hη hc hr⟩

end

end ArrayPermanents.Assembly
