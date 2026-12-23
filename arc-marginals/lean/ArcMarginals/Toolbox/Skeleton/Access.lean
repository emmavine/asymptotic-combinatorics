module

public import ArcMarginals.Toolbox.Defs.Circuits

@[expose] public section

/-!
# Access after the removal of the touched points, abstract form
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Skel

open Finset SimpleGraph ArcMarginals Toolbox

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : ι → ι → ℝ}

lemma it_nonneg (hP : ∀ x y, 0 ≤ P x y) {f : ι → ℝ} (hf : ∀ v, 0 ≤ f v) (j : ℕ) (v : ι) :
    0 ≤ iterP P j f v := by
  induction j generalizing v with
  | zero => exact hf v
  | succ j ih => exact sum_nonneg fun u _ => mul_nonneg (hP v u) (ih u)

lemma it_mono (hP : ∀ x y, 0 ≤ P x y) {f g : ι → ℝ} (h : ∀ v, f v ≤ g v) (j : ℕ) (v : ι) :
    iterP P j f v ≤ iterP P j g v := by
  induction j generalizing v with
  | zero => exact h v
  | succ j ih => exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u) (hP v u)

lemma it_smul (c : ℝ) (f : ι → ℝ) (j : ℕ) (v : ι) :
    iterP P j (fun u => c * f u) v = c * iterP P j f v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    show ∑ u, P v u * iterP P j (fun u => c * f u) u = c * ∑ u, P v u * iterP P j f u
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [ih u]; ring

/-- A uniform bound is preserved. -/
lemma it_le (hP : ∀ x y, 0 ≤ P x y) (h1 : ∀ x, ∑ y, P x y ≤ 1) {f : ι → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ v, f v ≤ m) (j : ℕ) (v : ι) : iterP P j f v ≤ m := by
  induction j generalizing v with
  | zero => exact h v
  | succ j ih =>
    calc ∑ u, P v u * iterP P j f u ≤ ∑ u, P v u * m :=
          sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u) (hP v u)
      _ = (∑ u, P v u) * m := (sum_mul _ _ _).symm
      _ ≤ 1 * m := mul_le_mul_of_nonneg_right (h1 v) hm
      _ = m := one_mul m

/-- Mass that meets `D` at the time `j`, for walks of `m` steps. -/
def hit (P : ι → ι → ℝ) (A D : Finset ι) (m j : ℕ) (v : ι) : ℝ :=
  iterP P j (fun u => if u ∈ D then iterP P (m - j) (indS A) u else 0) v

end Toolbox.Skel
