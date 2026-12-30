module

public import SteinerMatchings.Scalar.Reduction

@[expose] public section

/-! Making both the scale and the loss small enough at any specified gain. -/

namespace SteinerMatchings.Scalar

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

variable {d R j n p M : ℕ} {C α t b τ H β K e : ℝ}

theorem available (hd : 4 ≤ d) (hC : 1 ≤ C) (hH : 1 ≤ H) :
    ∃ b t : ℝ, 0 < b ∧ 0 < t ∧ t ≤ 1/4 ∧ C*b ≤ 1/4 ∧
      ∀ {β τ : ℝ}, β ≤ b → τ ≤ t → Ready d H β τ := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc : 0 < C := by linarith
  have hh : 0 < H := by linarith
  let L : ℝ := 128*d*H^6
  let P : ℝ := ((2:ℝ)^d * H^6)^2 * 2
  have hl : 0 < L := by unfold L; positivity
  have hp : 0 < P := by unfold P; positivity
  let b := min (1/16:ℝ) (min (1/L) ((1/4)/C))
  let t := min (1/4:ℝ) (1/P)
  have hb : 0 < b := by unfold b; positivity
  have ht : 0 < t := by unfold t; positivity
  have hc' : C*b ≤ 1/4 := by
    rw [mul_comm, ← le_div_iff₀ hc]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b,t,hb,ht,min_le_left _ _,hc',?_⟩
  intro β τ hβ hτ
  refine ⟨hH, hβ.trans (min_le_left _ _), ?_, ?_⟩
  · have he : β ≤ 1/L := hβ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ hl).mp he
  · have he : τ ≤ 1/P := hτ.trans (min_le_right _ _)
    rw [Matrices.Faint, ← mul_assoc, mul_comm]
    exact (le_div_iff₀ hp).mp he

theorem floor_scale (hn : 0 < n) (hb : 0 < b) (ha : 0 < α)
    (hu : ((d+R:ℕ):ℝ)*α ≤ b^2) (hm : M ≤ ⌊α*n⌋₊) : scale d R n M ≤ b := by
  apply scale_le hn hb
  have hh : (M:ℝ) ≤ α*n := (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (d+R))).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))

theorem selection : Selection := by
  intro d R C hd hC
  obtain ⟨b,t,hb,ht,ht',hc,hr⟩ := available hd hC (show 1 ≤ 4*C by linarith)
  have hp : 0 < ((d+R:ℕ):ℝ) := by exact_mod_cast (show 0 < d+R by omega)
  let α := min (1/100:ℝ) (b^2 / (d+R:ℕ))
  have ha : 0 < α := by unfold α; positivity
  have hu : ((d+R:ℕ):ℝ)*α ≤ b^2 := by
    rw [mul_comm, ← le_div_iff₀ hp]
    exact min_le_right _ _
  refine ⟨α,t,hd,hC,ha,min_le_left _ _,ht,ht',?_,?_⟩
  · intro n M τ hn hm hτ
    exact hr (floor_scale hn hb ha hu hm) hτ
  · intro n M hn hm
    exact (mul_le_mul_of_nonneg_left (floor_scale hn hb ha hu hm) (by linarith : 0 ≤ C)).trans hc

end

end SteinerMatchings.Scalar
