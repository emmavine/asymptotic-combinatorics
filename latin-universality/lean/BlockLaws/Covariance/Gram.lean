module

public import BlockLaws.Covariance.Forms

/-!
# Recovering coordinates from frequent marks

The coefficient bound in the generating assumption controls each coordinate
without a factor depending on the number of terms in its representation.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset
noncomputable section

variable {n D : ℕ} {A : Array3 n D} {L δ : ℝ}

/-- The linear functional defined by one mark. -/
def evaluate (v : Mark D) (x : Fin D → ℝ) : ℝ := ∑ d, x d * (v d : ℝ)

theorem gram_moment (A : Array3 n D) (x : Fin D → ℝ) :
    form (gram A) x =
      (∑ a, ∑ b, ∑ c, evaluate (A a b c) x ^ 2) / (n : ℝ) ^ 2 := by
  let F (a b c : Fin n) (d e : Fin D) := (A a b c d : ℝ) * (A a b c e : ℝ)
  have he : gram A = fun d e =>
      ((n : ℝ) ^ 2)⁻¹ * ∑ a, ∑ b, ∑ c, F a b c d e := by
    funext d e
    rw [gram, div_eq_inv_mul]
  rw [he, form_smul, div_eq_inv_mul]
  congr 1
  rw [form_sum (fun a d e => ∑ b, ∑ c, F a b c d e)]
  refine sum_congr rfl fun a _ => ?_
  rw [form_sum (fun b d e => ∑ c, F a b c d e)]
  refine sum_congr rfl fun b _ => ?_
  rw [form_sum (F a b)]
  exact sum_congr rfl fun c _ => form_rank_one (fun d => (A a b c d : ℝ)) x

theorem gram_nonneg (A : Array3 n D) (x : Fin D → ℝ) : 0 ≤ form (gram A) x := by
  rw [gram_moment]
  positivity

/-- Each mark with the prescribed frequency has its square controlled by the Gram form. -/
theorem frequent_sq (hn : 0 < n) {v : Mark D}
    (hv : δ * (n : ℝ) ^ 2 ≤ occurrences A v) (x : Fin D → ℝ) :
    δ * evaluate v x ^ 2 ≤ form (gram A) x := by
  rw [gram_moment, le_div_iff₀ (by positivity)]
  calc
    _ = δ * (n : ℝ) ^ 2 * evaluate v x ^ 2 := by ring
    _ ≤ (occurrences A v : ℝ) * evaluate v x ^ 2 :=
      mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    _ ≤ _ := by
      simp only [occurrences, Nat.cast_sum, Finset.sum_mul]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
      by_cases he : A a b c = v
      · simp [he]
      · simpa [he] using sq_nonneg (evaluate (A a b c) x)

private theorem combination {m : ℕ} (d : Fin D) (v : Fin m → Mark D) (c : Fin m → ℤ)
    (he : ∀ e : Fin D, (∑ a, c a * v a e) = if d = e then 1 else 0)
    (x : Fin D → ℝ) : (∑ a, (c a : ℝ) * evaluate (v a) x) = x d := by
  simp only [evaluate, Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ e, x e * ((∑ a, c a * v a e : ℤ) : ℝ) := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by simp [he, mul_ite]

theorem gram_coordinate (hn : 0 < n) (hδ : 0 < δ) (hg : Generates A L δ)
    (x : Fin D → ℝ) (d : Fin D) : δ * x d ^ 2 ≤ L ^ 2 * form (gram A) x := by
  obtain ⟨m, v, c, hv, hc, he⟩ := hg d
  let w (a : Fin m) := |(c a : ℝ)|
  have hw (a : Fin m) : 0 ≤ w a := abs_nonneg _
  have hs : 0 ≤ ∑ a, w a := sum_nonneg fun a _ => hw a
  have hb := signed_sum_sq (fun a => (c a : ℝ)) (fun a => evaluate (v a) x)
  rw [combination d v c he x] at hb
  calc
    _ ≤ δ * ((∑ a, w a) * ∑ a, w a * evaluate (v a) x ^ 2) :=
      mul_le_mul_of_nonneg_left hb hδ.le
    _ = (∑ a, w a) * ∑ a, w a * (δ * evaluate (v a) x ^ 2) := by
      rw [mul_left_comm δ, Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ (∑ a, w a) * ∑ a, w a * form (gram A) x := by
      apply mul_le_mul_of_nonneg_left _ hs
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (frequent_sq hn (hv a) x) (hw a)
    _ = (∑ a, w a) ^ 2 * form (gram A) x := by rw [← Finset.sum_mul, sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hc _) (gram_nonneg A x)

/-- A uniform coercivity constant determined by the dimension, the coefficient
bound and the required density of generating marks. -/
theorem gram_coercive (hn : 0 < n) (hδ : 0 < δ) (hg : Generates A L δ) :
    Coercive (gram A) (markLoss D L δ) := by
  intro x
  have hs := sum_le_sum (s := univ) (fun d _ => gram_coordinate hn hδ hg x d)
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hs
  rw [markLoss, div_mul_eq_mul_div, le_div_iff₀ hδ, energy, mul_comm _ δ, mul_assoc]
  exact hs

end
end BlockLaws.Covariance
