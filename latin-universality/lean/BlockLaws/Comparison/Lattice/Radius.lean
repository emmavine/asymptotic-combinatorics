module

public import BlockLaws.Comparison.Lattice.Axis

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset Matrix

noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {s : Sizes i} {t : Sizes j} {u : Sizes k}

theorem Frame.entry (U : Frame D) (A : Array3 n D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) (b c : Block D i j k) :
    V (U.array A) s t u b c =
      ∑ d, ∑ e, U.basis b.1.1 d * V A s t u (slot d (cell b)) (slot e (cell c)) *
        U.basis c.1.1 e := by
  simp only [V,covariance,of_apply,pairCov,U.gram,sum_mul]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  dsimp [slot,cell]
  ring

theorem axis_right (R : RMatrix D) (v x : RBlock D i j k) :
    v ⬝ᵥ axis Rᵀ x =
      ∑ b, ∑ e, v (slot e (cell b)) * R b.1.1 e * x b := by
  unfold dotProduct
  rw [sum_cells]
  conv_rhs => rw [sum_cells]
  apply sum_congr rfl
  intro c _
  conv_rhs => rw [sum_comm]
  simp only [axis,transpose_apply,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    dsimp [slot,cell]
    ring

theorem Frame.action (U : Frame D) (A : Array3 n D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) (x : RBlock D i j k) :
    (V (U.array A) s t u).mulVec x =
      axis U.basis ((V A s t u).mulVec (axis U.basisᵀ x)) := by
  funext b
  change (∑ c, V (U.array A) s t u b c * x c) =
    ∑ d, U.basis b.1.1 d * (V A s t u (slot d (cell b)) ⬝ᵥ axis U.basisᵀ x)
  simp only [U.entry,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [axis_right,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Frame.unit_V (U : Frame D) (hV : IsUnit (V A s t u).det) :
    IsUnit (V (U.array A) s t u).det := by
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  rw [U.action,U.action] at he
  have ha := axis_injective U.unit he
  have hb := (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hV)) ha
  exact axis_injective (by rw [det_transpose]; exact U.unit) hb

theorem inverse_solve {α : Type} [Fintype α] [DecidableEq α] {B : Matrix α α ℝ}
    (hb : IsUnit B.det) (x : α → ℝ) : B.mulVec (B⁻¹.mulVec x) = x := by
  rw [mulVec_mulVec,mul_nonsing_inv _ hb,one_mulVec]

/-- Changing the mark basis leaves the squared Mahalanobis distance invariant. -/
theorem Frame.radius (U : Frame D) (hV : IsUnit (V A s t u).det) (l : Mark D)
    (x : Output D i j k) :
    radiusSq (U.array A) (U.map l) s t u (U.embed x) = radiusSq A l s t u x := by
  let z := deltaVec n l s t u x
  let w := (V (U.array A) s t u)⁻¹.mulVec (axis U.basis z)
  have he : axis U.basisᵀ w = (V A s t u)⁻¹.mulVec z := by
    apply (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hV))
    apply axis_injective U.unit
    rw [← U.action,inverse_solve hV]
    exact inverse_solve (U.unit_V hV) _
  unfold radiusSq
  simp only [U.vector]
  change axis U.basis z ⬝ᵥ w = z ⬝ᵥ (V A s t u)⁻¹.mulVec z
  rw [axis_dot,he]

end
end BlockLaws.Comparison.Lattice
