module

public import BlockLaws.Comparison.Lattice.Frame

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset Matrix

noncomputable section

variable {n D i j k : ℕ}

abbrev RBlock (D i j k : ℕ) := Block D i j k → ℝ
abbrev RMatrix (D : ℕ) := Matrix (Fin D) (Fin D) ℝ

theorem sum_cells (f : RBlock D i j k) :
    (∑ b, f b) = ∑ c : Cell i j k, ∑ d : Fin D, f (slot d c) := by
  let e : (Cell i j k × Fin D) ≃ Block D i j k :=
    ⟨fun z => slot z.2 z.1,fun b => (cell b,b.1.1),fun _ => rfl,fun _ => rfl⟩
  rw [← Equiv.sum_comp e f,Fintype.sum_prod_type]
  rfl

def axis (R : RMatrix D) (x : RBlock D i j k) : RBlock D i j k :=
  fun b => ∑ d, R b.1.1 d * x (slot d (cell b))

theorem axis_injective {R : RMatrix D} (hR : IsUnit R.det) :
    Function.Injective (axis (i := i) (j := j) (k := k) R) := by
  have hh : Function.Injective R.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hR)
  intro x y he
  funext b
  have e : (fun d => x (slot d (cell b))) = (fun d => y (slot d (cell b))) := by
    apply hh
    funext d
    exact congrFun he (slot d (cell b))
  exact congrFun e b.1.1

theorem axis_dot (R : RMatrix D) (x y : RBlock D i j k) :
    axis R x ⬝ᵥ y = x ⬝ᵥ axis Rᵀ y := by
  unfold dotProduct
  rw [sum_cells,sum_cells (fun b => x b * axis Rᵀ y b)]
  apply sum_congr rfl
  intro c _
  simp only [axis,sum_mul,mul_sum,transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    dsimp [cell,slot]
    ring

theorem Frame.component (U : Frame D) (v : Mark D) (d : Fin D) :
    (U.map v d : ℝ) = ∑ a, U.basis d a * (v a : ℝ) := congrFun (U.cast_map v) d

theorem Frame.vector (U : Frame D) (n : ℕ) (l : Mark D) (s : Sizes i) (t : Sizes j)
    (u : Sizes k) (x : Output D i j k) :
    deltaVec n (U.map l) s t u (U.embed x) = axis U.basis (deltaVec n l s t u x) := by
  funext b
  have he : (U.embed x b : ℝ) = ∑ d, U.basis b.1.1 d * (x (slot d (cell b)) : ℝ) :=
    U.component (marks x (cell b)) b.1.1
  unfold axis deltaVec mean
  rw [he,U.component]
  simp only [sum_mul,← mul_div_assoc,← sum_div]
  rw [← sum_sub_distrib]
  apply congrArg (fun z : ℝ => z / n)
  apply sum_congr rfl
  intro d _
  dsimp [cell,slot]
  ring

theorem push_sum (f : Fin D → Fin n → Fin n → Fin n → ℝ) :
    (∑ a, ∑ x, ∑ y, ∑ z, f a x y z) = ∑ x, ∑ y, ∑ z, ∑ a, f a x y z := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Frame.gram (U : Frame D) (A : Array3 n D) (d e : Fin D) :
    BlockLaws.gram (U.array A) d e =
      ∑ a, ∑ b, U.basis d a * BlockLaws.gram A a b * U.basis e b := by
  unfold BlockLaws.gram Frame.array
  simp only [← mul_div_assoc,div_mul_eq_mul_div,← sum_div]
  apply congrArg (fun z : ℝ => z / (n:ℝ)^2)
  conv_rhs =>
    simp only [mul_sum,sum_mul]
    arg 2
    ext a
    rw [push_sum]
  rw [push_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  rw [U.component,U.component,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

end
end BlockLaws.Comparison.Lattice
