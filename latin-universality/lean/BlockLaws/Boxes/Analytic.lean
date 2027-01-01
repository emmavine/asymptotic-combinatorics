module

public import BlockLaws.Boxes.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace BlockLaws.Boxes

noncomputable section

variable {b e r p q w X Y Z : ℝ}

def bell (r X : ℝ) : ℝ := Real.exp (-X/2) / r

theorem bell_pos (hr : 0 < r) (X : ℝ) : 0 < bell r X := by unfold bell; positivity

theorem bell_direct (hr : 0 < r) (X Y : ℝ) :
    bell r X - bell r Y ≤ ((Y-X)/2) * bell r X := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((X-Y)/2)) (bell_pos hr X).le
  have he : Real.exp ((X-Y)/2) * bell r X = bell r Y := by
    rw [bell,bell,← mul_div_assoc,← Real.exp_add,show (X-Y)/2 + -X/2 = -Y/2 by ring]
  rw [he] at hh
  linarith

theorem bell_slope (hr : 0 < r) (X Y : ℝ) :
    |bell r X - bell r Y| ≤ |X-Y| / 2 * max (bell r X) (bell r Y) := by
  rw [abs_le]
  constructor
  · rw [neg_le,neg_sub]
    exact (bell_direct hr Y X).trans (mul_le_mul
      (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)) (le_max_right _ _)
      (bell_pos hr Y).le (by positivity))
  · exact (bell_direct hr X Y).trans (mul_le_mul
      (div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _) (by norm_num))
      (le_max_left _ _) (bell_pos hr X).le (by positivity))

theorem envelope_point (hr : 0 < r) (h : Y/8 + -X/2 ≤ 2 + -Z/2) :
    (Y+2) * bell r X ≤ 8 * Real.exp 2 * bell r Z := by
  calc
    _ ≤ 8 * Real.exp (Y/8) * bell r X :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (Y/8)]) (bell_pos hr X).le
    _ = 8 * Real.exp (Y/8 + -X/2) / r := by rw [Real.exp_add,bell]; ring
    _ ≤ 8 * Real.exp (2 + -Z/2) / r := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by norm_num)) hr.le
    _ = _ := by rw [Real.exp_add,bell]; ring

/-- A heavier Gaussian at a rounded midpoint absorbs the distance factor
    in the shift estimate, uniformly over the entire central region. -/
theorem envelope (hr : 0 < r) (hY : 0 ≤ Y) (hb : b ≤ 1/4)
    (hX : |X-Y| ≤ b*(Y+2)) (hZ : Z ≤ Y/2+2) :
    (Y+2) * max (bell r X) (bell r Y) ≤ 8 * Real.exp 2 * bell r Z := by
  have hx := (abs_le.mp hX).1
  have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ Y+2 by linarith)
  rcases max_choice (bell r X) (bell r Y) with h | h <;> rw [h] <;>
    exact envelope_point hr (by linarith)

theorem local_difference (hr : 0 < r) (hY : 0 ≤ Y) (hb : 0 ≤ b) (hb' : b ≤ 1/4)
    (he : 0 ≤ e) (he' : e ≤ 1/2) (hX : |X-Y| ≤ b*(Y+2)) (hZ : Z ≤ Y/2+2)
    (hp : |p - bell r X| ≤ e * bell r X) (hq : |q - bell r Y| ≤ e * bell r Y)
    (hw : |w - bell r Z| ≤ e * bell r Z) :
    |p-q| ≤ 32 * Real.exp 2 * (b+e) * w := by
  let m := max (bell r X) (bell r Y)
  have hm : 0 ≤ m := (bell_pos hr X).le.trans (le_max_left _ _)
  have h₁ : |p - bell r X| ≤ e * m := hp.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) he)
  have h₂ : |bell r Y - q| ≤ e * m := by
    rw [abs_sub_comm]
    exact hq.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) he)
  have h₃ : |bell r X - bell r Y| ≤ b*(Y+2)/2*m :=
    (bell_slope hr X Y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hX (by norm_num)) hm)
  have hw' : bell r Z ≤ 2*w :=
    by linarith [(abs_le.mp hw).1,mul_le_mul_of_nonneg_right he' (bell_pos hr Z).le]
  have hw₀ : 0 ≤ w := by linarith [(bell_pos hr Z).le]
  calc
    _ ≤ (b+e) * ((Y+2)*m) := by
      linarith [abs_sub_le p (bell r X) q,abs_sub_le (bell r X) (bell r Y) q,
        mul_nonneg (mul_nonneg he hY) hm,
        mul_nonneg (mul_nonneg hb (show 0 ≤ Y+2 by linarith)) hm]
    _ ≤ (b+e) * (8 * Real.exp 2 * bell r Z) :=
      mul_le_mul_of_nonneg_left (envelope hr hY hb' hX hZ) (by positivity)
    _ ≤ (b+e) * (8 * Real.exp 2 * (2*w)) := by gcongr
    _ ≤ _ := by linarith [show 0 ≤ Real.exp 2 * (b+e)*w by positivity]

end
end BlockLaws.Boxes
