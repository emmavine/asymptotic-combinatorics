module

public import HamRows.Steps
public import Variance.Mean.Sg

/-!
# From exponential moments to the exponential of the square

If `E e^{l X} ≤ e^{V l²}` for all `l`, then `E e^{X² / (8 V)} ≤ 2`: a Gaussian mixture.
-/

@[expose] public section

namespace HamRows.Trc

open Finset Equiv Intercalates MeasureTheory

theorem complete_sq {b : ℝ} (b0 : 0 < b) (x u : ℝ) : Real.exp (-b * u ^ 2 + x * u) = Real.exp (x ^ 2 / (4 * b)) * Real.exp (-b * (u - x / (2 * b)) ^ 2) := by
  rw [← Real.exp_add]; congr 1; field_simp; ring

theorem integrable_sq {b : ℝ} (b0 : 0 < b) (x : ℝ) : Integrable fun u : ℝ => Real.exp (-b * u ^ 2 + x * u) := by
  simp only [complete_sq b0]
  exact ((integrable_exp_neg_mul_sq b0).comp_sub_right (x / (2 * b))).const_mul _

theorem integral_sq {b : ℝ} (b0 : 0 < b) (x : ℝ) : ∫ u : ℝ, Real.exp (-b * u ^ 2 + x * u) = Real.exp (x ^ 2 / (4 * b)) * √(Real.pi / b) := by
  simp only [complete_sq b0]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-b * u ^ 2)) (x / (2 * b)), integral_gaussian]

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]

theorem sq_exp (ne : (matchings G).Nonempty) {X : Perm (Fin n) → ℝ} {V : ℝ} (V0 : 0 < V)
    (H : ∀ l : ℝ, ex G (fun σ => Real.exp (l * X σ)) ≤ Real.exp (V * l ^ 2)) : ex G (fun σ => Real.exp (X σ ^ 2 / (8 * V))) ≤ 2 := by
  have b0 : 0 < 2 * V := by linarith
  have p0 : 0 < √(Real.pi / (2 * V)) := Real.sqrt_pos.2 (div_pos Real.pi_pos b0)
  have c0 : (0 : ℝ) < (matchings G).card := by exact_mod_cast card_pos.2 ne
  have e : ex G (fun σ => Real.exp (X σ ^ 2 / (8 * V))) * √(Real.pi / (2 * V)) =
      ∫ u : ℝ, Real.exp (-(2 * V) * u ^ 2) * ex G (fun σ => Real.exp (u * X σ)) := by
    have e1 : ∀ u : ℝ, Real.exp (-(2 * V) * u ^ 2) * ex G (fun σ => Real.exp (u * X σ)) =
        (∑ σ ∈ matchings G, Real.exp (-(2 * V) * u ^ 2 + X σ * u)) / (matchings G).card := by
      intro u
      unfold ex
      rw [mul_div_assoc', mul_sum]
      congr 1
      refine sum_congr rfl fun σ _ => ?_
      rw [← Real.exp_add, mul_comm u]
    simp only [e1]
    rw [integral_div, integral_finsetSum _ fun σ _ => integrable_sq b0 _]
    simp only [integral_sq b0]
    rw [show 4 * (2 * V) = 8 * V by ring, ← sum_mul]
    unfold ex
    rw [div_mul_eq_mul_div]
  have le : ∫ u : ℝ, Real.exp (-(2 * V) * u ^ 2) * ex G (fun σ => Real.exp (u * X σ)) ≤ ∫ u : ℝ, Real.exp (-V * u ^ 2) := by
    refine integral_mono_of_nonneg (.of_forall fun u => mul_nonneg (Real.exp_pos _).le (ex_nonneg fun σ => (Real.exp_pos _).le))
      (integrable_exp_neg_mul_sq V0) (.of_forall fun u => ?_)
    refine (mul_le_mul_of_nonneg_left (H u) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  rw [← e, integral_gaussian] at le
  have s : √(Real.pi / V) ≤ 2 * √(Real.pi / (2 * V)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (0 : ℝ) < Real.pi / V := div_pos Real.pi_pos V0
    have e2 : (2 : ℝ) ^ 2 * (Real.pi / (2 * V)) = 2 * (Real.pi / V) := by field_simp
    rw [e2]; linarith
  exact le_of_mul_le_mul_right (le.trans s) p0

/-- For a subgaussian function `f`, with its mean. -/
theorem sg_sq (ne : (matchings G).Nonempty) {f : Perm (Fin n) → ℝ} {V : ℝ} (V0 : 0 < V) (s : Variance.Mean.SG G f V) {c M : ℝ} (c0 : 0 ≤ c)
    (cV : 16 * (c * V) ≤ 1) (hM : 2 * c * ex G f ^ 2 ≤ M) : ex G (fun σ => Real.exp (c * f σ ^ 2)) ≤ 2 * Real.exp M := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ex G f := ⟨_, rfl⟩
  have q := sq_exp ne V0 (X := fun σ => f σ - ex G f) s
  rw [← hm] at q hM
  have pt : ∀ σ ∈ matchings G, Real.exp (c * f σ ^ 2) ≤ Real.exp M * Real.exp ((f σ - m) ^ 2 / (8 * V)) := by
    intro σ _
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : c * f σ ^ 2 ≤ 2 * c * m ^ 2 + 2 * c * (f σ - m) ^ 2 := by nlinarith [mul_nonneg c0 (sq_nonneg (f σ - 2 * m))]
    have h2 : 2 * c * (f σ - m) ^ 2 ≤ (f σ - m) ^ 2 / (8 * V) := by
      rw [le_div_iff₀ (by linarith)]
      calc 2 * c * (f σ - m) ^ 2 * (8 * V) = 16 * (c * V) * (f σ - m) ^ 2 := by ring
        _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) cV
    linarith
  refine (ex_mono pt).trans ?_
  rw [ex_const_mul, mul_comm 2]
  exact mul_le_mul_of_nonneg_left q (Real.exp_pos _).le

end HamRows.Trc
