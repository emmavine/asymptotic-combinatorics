module

public import BlockLaws.Covariance.Colour

/-!
# Adding a colour factor

The form of a tensor product with a categorical covariance is the average
of lower-dimensional forms. This representation preserves relative errors.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset
noncomputable section

variable {α : Type} [Fintype α] {n D i j k : ℕ} {h J : ℝ}
  {p : Colour i → ℝ} {q : Colour j → ℝ} {r : Colour k → ℝ}

/-- The product of an entry kernel and a categorical covariance. -/
def extend (B : α → α → ℝ) (p : Colour i → ℝ) (a b : α × Fin i) : ℝ :=
  B a.1 b.1 * cov p a.2 b.2

/-- Evaluate each row at the deviation vector of the last colour. -/
def project (p : Colour i → ℝ) (x : α × Fin i → ℝ) (c : Colour i) (a : α) : ℝ :=
  contrast p (fun u => x (a, u)) c

theorem extend_moment (B : α → α → ℝ) (hp : IsLaw p) (x : α × Fin i → ℝ) :
    form (extend B p) x = avg p (fun c => form B (project p x c)) := by
  let F (c : Colour i) (a b : α × Fin i) :=
    B a.1 b.1 * (dev p c a.2 * dev p c b.2)
  have he : extend B p = fun a b => avg p (fun c => F c a b) := by
    funext a b
    rw [extend, cov_eq_avg hp, ← avg_smul]
  rw [he, form_avg p F]
  congr 1
  funext c
  simp only [form, Fintype.sum_prod_type, project, contrast, F]
  refine sum_congr rfl fun a _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun v _ => ?_
  ring

/-- Adding a colour costs one factor of the squared reciprocal minimum probability. -/
theorem Coercive.extend {B : α → α → ℝ} (hb : Coercive B J)
    (hp : IsLaw p) (hm : ∀ a, 1 ≤ h * p a) :
    Coercive (Covariance.extend B p) (J * h ^ 2) := by
  intro x
  have hc := colour_coercive hp hm
  let row (a : α) (u : Fin i) := x (a, u)
  have he : energy x = ∑ a, energy (row a) := by
    simp only [energy, Fintype.sum_prod_type, row]
  rw [he, extend_moment B hp]
  calc
    _ ≤ ∑ a, h ^ 2 * form (cov p) (row a) := sum_le_sum fun a _ => hc (row a)
    _ = h ^ 2 * avg p (fun c => energy (project p x c)) := by
      rw [← Finset.mul_sum]
      simp_rw [colour_moment hp]
      congr 1
      exact (avg_sum p (fun a c => contrast p (row a) c ^ 2)).symm
    _ ≤ h ^ 2 * avg p (fun c => J * form B (project p x c)) :=
      mul_le_mul_of_nonneg_left (avg_mono hp fun c => hb (project p x c)) (sq_nonneg _)
    _ = _ := by
      rw [avg_smul]
      ring

/-- Reassociate the first two colour indices into the indexing convention of the model. -/
theorem pair_coercive {A : Array3 n D} (hg : Coercive (gram A) J)
    (hp : IsLaw p) (hq : IsLaw q)
    (hmp : ∀ a, 1 ≤ h * p a) (hmq : ∀ a, 1 ≤ h * q a) :
    Coercive (pairCov A p q) (J * h ^ 4) := by
  intro x
  let y (a : (Fin D × Fin i) × Fin j) := x (a.1.1, a.1.2, a.2)
  have hc := ((hg.extend hp hmp).extend hq hmq) y
  rw [show J * h ^ 2 * h ^ 2 = J * h ^ 4 by ring] at hc
  simpa only [energy, form, Pair, pairCov, Covariance.extend, y, Fintype.sum_prod_type] using hc

/-- The extra colour factor gives the advertised sixth power. -/
theorem block_coercive {A : Array3 n D} (hb : Coercive (pairCov A p q) (J * h ^ 4))
    (hr : IsLaw r) (hmr : ∀ a, 1 ≤ h * r a) :
    Coercive (covariance A p q r) (J * h ^ 6) := by
  rw [show J * h ^ 6 = J * h ^ 4 * h ^ 2 by ring]
  exact hb.extend hr hmr

end
end BlockLaws.Covariance
