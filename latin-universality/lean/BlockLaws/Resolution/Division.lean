module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

/-- Division by the mass of the margin, with positivity of the quotient. -/
theorem relative_quotient {P Q X Y d : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hd : 0 ≤ d) (he : d ≤ 1 / 8) (hp : |Q * P - X| ≤ d * X)
    (hq : |Q - Y| ≤ d * Y) :
    0 < P ∧ |P - X / Y| ≤ 4 * d * (X / Y) := by
  have h₁ := (abs_le.mp hq).1
  have hm : Y / 2 ≤ Q := by linarith [mul_le_mul_of_nonneg_right he hY.le]
  have hQ : 0 < Q := by linarith
  have hj : 0 < Q * P := by linarith [(abs_le.mp hp).1,mul_le_mul_of_nonneg_right he hX.le]
  refine ⟨pos_of_mul_pos_right hj hQ.le,?_⟩
  apply le_of_mul_le_mul_left _ hQ
  rw [← abs_of_pos hQ,← abs_mul,abs_of_pos hQ,mul_sub]
  have hxy : 0 ≤ X / Y := by positivity
  calc
    _ = |(Q * P - X) - ((Q - Y) * (X / Y))| := by
      rw [sub_mul, show Y * (X / Y) = X by field_simp]
      congr 1
      ring
    _ ≤ |Q * P - X| + |(Q - Y) * (X / Y)| := abs_sub _ _
    _ ≤ d * X + d * Y * (X / Y) := by
      rw [abs_mul,abs_of_nonneg hxy]
      exact add_le_add hp (mul_le_mul_of_nonneg_right hq hxy)
    _ = Y / 2 * (4 * d * (X / Y)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)

end
end BlockLaws.Resolution
