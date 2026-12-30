module

public import SteinerMaxima.Kernels.Envelope

@[expose] public section

/-! Bounding bad rows by individual positions and repeated pairs. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

def flag (H : Site n) (x : Fin n) : ℝ := if x ∈ H then 1 else 0

def tie (x y : Fin n) : ℝ := if x = y then 1 else 0

theorem flag_pos (H : Site n) (x : Fin n) : 0 ≤ flag H x := by
  unfold flag
  split <;> norm_num

theorem tie_pos (x y : Fin n) : 0 ≤ tie x y := by
  unfold tie
  split <;> norm_num

theorem flag_zero (H : Site n) (x : Fin n) (h : flag H x < 1) : x ∉ H := by
  intro hx
  simp [flag,hx] at h

theorem tie_zero (x y : Fin n) (h : tie x y < 1) : x ≠ y := by
  rintro rfl
  simp [tie] at h

theorem flag_sum (H : Site n) : ∑ x, flag H x = H.card := by
  unfold flag
  rw [← sum_filter]
  simp

theorem tie_sum (y : Fin n) (f : Fin n → ℝ) : ∑ z, f z * tie y z = f y := by
  simp [tie,mul_ite]

theorem bad_one (H : Site n) (y : Fin n) : bad H y none = flag H y := by
  by_cases h : y ∈ H <;> simp [bad,Clear,suffix,flag,h]

theorem bad_two (H : Site n) (y z : Fin n) :
    bad H y (some (z,none)) ≤ flag H y + flag H z + tie y z := by
  have ha := flag_pos H y
  have hb := flag_pos H z
  have hc := tie_pos y z
  unfold bad
  split
  · linarith
  · rename_i h
    by_contra! hlt
    have hy := flag_zero H y (by linarith)
    have hz := flag_zero H z (by linarith)
    have he := tie_zero y z (by linarith)
    exact h (by simp [Clear,suffix,hy,hz,he])

theorem bad_three (H : Site n) (y z w : Fin n) :
    bad H y (some (z,some w)) ≤ flag H y + flag H z + flag H w +
      tie y z + tie y w + tie z w := by
  have ha := flag_pos H y
  have hb := flag_pos H z
  have hc := flag_pos H w
  have hd := tie_pos y z
  have he := tie_pos y w
  have hf := tie_pos z w
  unfold bad
  split
  · linarith
  · rename_i h
    by_contra! hlt
    have hy := flag_zero H y (by linarith)
    have hz := flag_zero H z (by linarith)
    have hw := flag_zero H w (by linarith)
    have hyz := tie_zero y z (by linarith)
    have hyw := tie_zero y w (by linarith)
    have hzw := tie_zero z w (by linarith)
    exact h (by simp [Clear,suffix,hy,hz,hw,hyz,hyw,hzw])

end

end SteinerMaxima.Kernels
