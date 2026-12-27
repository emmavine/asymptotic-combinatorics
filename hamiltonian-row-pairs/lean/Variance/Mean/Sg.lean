module

public import Variance.Steps
public import Intercalates.Process

@[expose] public section

/-!
# Subgaussian functions of a uniform matching
-/

namespace Variance.Mean

open Finset Equiv Intercalates

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]

/-- `f - E f` has exponential moments at most `exp (v lam²)`. -/
def SG (G : Fin n → Fin n → Prop) [DecidableRel G] (f : Perm (Fin n) → ℝ) (v : ℝ) : Prop :=
  ∀ lam : ℝ, ex G (fun σ => Real.exp (lam * (f σ - ex G f))) ≤ Real.exp (v * lam ^ 2)

theorem sg_congr {f g : Perm (Fin n) → ℝ} {v : ℝ} (h : ∀ σ ∈ matchings G, f σ = g σ) (s : SG G f v) : SG G g v := by
  intro lam
  have e : ex G g = ex G f := ex_congr fun σ hσ => (h σ hσ).symm
  rw [e]
  refine le_trans (le_of_eq (ex_congr fun σ hσ => ?_)) (s lam)
  rw [h σ hσ]

theorem sg_smul {f : Perm (Fin n) → ℝ} {v : ℝ} (a : ℝ) (s : SG G f v) : SG G (fun σ => a * f σ) (a ^ 2 * v) := by
  intro lam
  rw [ex_const_mul]
  have e : (fun σ => Real.exp (lam * (a * f σ - a * ex G f))) = fun σ => Real.exp (lam * a * (f σ - ex G f)) := by
    funext σ; congr 1; ring
  rw [e]
  refine (s (lam * a)).trans (le_of_eq ?_)
  congr 1; ring

theorem sg_mono {f : Perm (Fin n) → ℝ} {v w : ℝ} (s : SG G f v) (h : v ≤ w) : SG G f w := fun lam =>
  (s lam).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (sq_nonneg _)))

/-- A sum of subgaussian functions, by the inequality of the means. -/
theorem sg_sum {ι : Type*} (I : Finset ι) (I0 : I.Nonempty) (f : ι → Perm (Fin n) → ℝ) {v : ℝ}
    (s : ∀ i ∈ I, SG G (f i) v) : SG G (fun σ => ∑ i ∈ I, f i σ) ((I.card : ℝ) ^ 2 * v) := by
  intro lam
  set m : ℝ := (I.card : ℝ) with hm
  have m0 : 0 < m := by rw [hm]; exact_mod_cast card_pos.2 I0
  have mean : ex G (fun σ => ∑ i ∈ I, f i σ) = ∑ i ∈ I, ex G (f i) := ex_sum I f
  rw [mean]
  have point : ∀ σ : Perm (Fin n), Real.exp (lam * ((∑ i ∈ I, f i σ) - ∑ i ∈ I, ex G (f i))) ≤
      m⁻¹ * ∑ i ∈ I, Real.exp (lam * m * (f i σ - ex G (f i))) := by
    intro σ
    have h := convexOn_exp.map_sum_le (t := I) (w := fun _ => m⁻¹) (p := fun i => lam * m * (f i σ - ex G (f i)))
      (fun _ _ => (inv_pos.2 m0).le) (by rw [sum_const, nsmul_eq_mul, ← hm, mul_inv_cancel₀ m0.ne'])
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    rw [mul_sum]
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := m0.ne'
    field_simp
  refine (ex_mono fun σ _ => point σ).trans ?_
  rw [ex_const_mul, ex_sum]
  have each : ∀ i ∈ I, ex G (fun σ => Real.exp (lam * m * (f i σ - ex G (f i)))) ≤
      Real.exp (m ^ 2 * v * lam ^ 2) := by
    intro i hi
    refine (s i hi (lam * m)).trans (le_of_eq ?_)
    congr 1; ring
  refine (mul_le_mul_of_nonneg_left (sum_le_sum each) (inv_pos.2 m0).le).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, ← hm, ← mul_assoc, inv_mul_cancel₀ m0.ne', one_mul]

theorem sg_add {f g : Perm (Fin n) → ℝ} {v : ℝ} (s : SG G f v) (t : SG G g v) :
    SG G (fun σ => f σ + g σ) (4 * v) := by
  have h := sg_sum (G := G) (univ : Finset (Fin 2)) univ_nonempty ![f, g] (v := v) (fun i _ => by
    fin_cases i
    exacts [s, t])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, card_univ, Fintype.card_fin,
    Matrix.cons_val_fin_one] at h
  refine sg_mono h (le_of_eq ?_)
  norm_num

end Variance.Mean
