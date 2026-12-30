module

public import NearTransversals.Directions

@[expose] public section

/-! Pointwise divergence identity for a deformed complex graph. -/

namespace NearTransversals.Contour

open Function Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Column i is the derivative in direction p i. -/
def columns (p : ι → E × E) (W : E → Vec ι) (x : E) : Columns ι :=
  fun i => along (p i) W x

def jac (p : ι → E × E) (W : E → Vec ι) (x : E) : ℂ :=
  detMap (columns p W x)

theorem columns_update (p : ι → E × E) (q : E × E) (W : E → Vec ι) (x : E) (i : ι) :
    columns (update p i q) W x = update (columns p W x) i (along q W x) := by
  funext j
  by_cases h : j = i <;> simp [columns, h]

theorem jac_update (p : ι → E × E) (q : E × E) (W : E → Vec ι) (x : E) (i : ι) :
    jac (update p i q) W x = minorFlux (columns p W x) (along q W x) i := by
  rw [jac, columns_update, minorFlux]

theorem jac_diff (p : ι → E × E) {W : E → Vec ι} (hw : ContDiff ℝ 2 W) :
    Differentiable ℝ (jac p W) := by
  intro x
  exact det_diff (f := fun i => along (p i) W) (fun i => along_diff (p i) hw x)

theorem along_jac (p : ι → E × E) (q : E × E) {W : E → Vec ι}
    (hw : ContDiff ℝ 2 W) (x : E) :
    along q (jac p W) x = ∑ i, detMap (update (columns p W x) i
      (along q (along (p i) W) x)) :=
  along_det q (f := fun i => along (p i) W) (fun i => along_diff (p i) hw x)

/-- A time derivative of the Jacobian is a sum of spatial derivatives. -/
theorem jac_divergence (p : ι → E × E) (q : E × E) {W : E → Vec ι}
    (hw : ContDiff ℝ 2 W) (x : E) :
    along q (jac p W) x = ∑ i, along (p i) (jac (update p i q) W) x := by
  let H : ι → Columns ι := fun i j => along (p i) (along (p j) W) x
  let T : Columns ι := fun i => along q (along (p i) W) x
  have hs : ∀ i j, H i j = H j i := fun i j => along_comm (p i) (p j) hw x
  rw [along_jac p q hw x, ← cofactor_divergence (columns p W x) (along q W x) H T hs]
  refine sum_congr rfl fun i _ => ?_
  rw [along_jac _ _ hw x, columns_update]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    simp only [if_true, update_self, T]
    rw [along_comm q (p i) hw x]
  · simp [h, H]

/-- Product rule for the complete integrand. The hypotheses on the scalar
factor are exactly the chain rule in the time and spatial directions. -/
theorem graph_divergence (p : ι → E × E) (q : E × E) {W : E → Vec ι}
    (hw : ContDiff ℝ 2 W) (x : E) {g : E → ℂ} (hg : DifferentiableAt ℝ g x)
    (L : Vec ι →L[ℂ] ℂ)
    (ht : along q g x = L (along q W x))
    (hs : ∀ i, along (p i) g x = L (along (p i) W x)) :
    along q (fun y => g y * jac p W y) x =
      ∑ i, along (p i) (fun y => g y * jac (update p i q) W y) x := by
  rw [along_mul q hg (jac_diff p hw x), ht, jac_divergence p q hw x, mul_sum]
  have hc : L (along q W x) * jac p W x =
      ∑ i, L (along (p i) W x) * jac (update p i q) W x := by
    simp_rw [jac_update]
    exact (cramer_chain (columns p W x) (along q W x) L).symm
  rw [hc, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [along_mul (p i) hg (jac_diff _ hw x), hs i]

end

end NearTransversals.Contour
