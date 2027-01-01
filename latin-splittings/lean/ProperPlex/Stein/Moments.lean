module

public import ProperPlex.Stein.Errors

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

theorem fourth (ib : Relations B u t) (h : Bounds B L u v) (ht : 0 ≤ t) (a b : J) :
    ‖B.T t (B.X a ^ 2 * B.X b ^ 2) -
      ((B.σ a a * B.σ b b + 2 * B.σ a b ^ 2 : ℝ) : ℂ) * B.T t 1‖
      ≤ 4*u^6 + 12*t*L*u^5 := by
  have he := second ib h ht b b
  rw [← pow_two] at he
  have hg := second ib h ht a b
  have h2 : |2 * B.σ a b| ≤ 2 * u^2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
    exact h.entry' a b
  have hx := err_add (fourth_raw ib h ht a b)
    (err_pair (err_scale _ (h.entry' a a) he) (err_scale _ h2 hg))
  convert hx using 1
  · push_cast
    ring_nf
  · ring

theorem err_augmented (ib : Relations B u t) (h : Bounds B L u v) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (a b : J) :
    ‖(B.T t (B.X a ^ 2 * B.X b ^ 2) +
      ((2 * B.σ a a : ℝ) : ℂ) * B.T t (B.X b ^ 2)) -
      ((3 * B.σ a a * B.σ b b + 2 * B.σ a b ^ 2 : ℝ) : ℂ) * B.T t 1‖ ≤ 24*L*u^5 := by
  have he := second ib h ht b b
  rw [← pow_two] at he
  have h2 : |2 * B.σ a a| ≤ 2 * u^2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
    exact h.entry' a a
  have hx := err_pair (fourth ib h ht a b) (err_scale _ h2 he)
  have he' : ((3 * B.σ a a * B.σ b b + 2 * B.σ a b ^ 2 : ℝ) : ℂ) * B.T t 1 =
      ((B.σ a a * B.σ b b + 2 * B.σ a b ^ 2 : ℝ) : ℂ) * B.T t 1 +
      ((2 * B.σ a a : ℝ) : ℂ) * (B.σ b b * B.T t 1) := by
    push_cast
    ring
  rw [he']
  apply hx.trans
  have hu := h.small
  have hL := h.nonneg
  have huL := h.scale.trans h.large
  have h₁ := mul_le_mul_of_nonneg_right huL (by positivity : 0 ≤ u^5)
  have h₂ := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ L*u^5)
  linarith only [h₁,h₂]

theorem third (ib : Relations B u t) (h : Bounds B L u v) (a : J) :
    ‖B.T t (B.X a ^ 3) - t * I *
      (B.T t (B.X a ^ 2 * B.D a) + ((2 * B.σ a a : ℝ) : ℂ) * B.T t (B.D a))‖ ≤ 3*u^5 := by
  have h₀ := ib.zero a
  have h₂ := ib.two a
  unfold IBP at h₀ h₂
  rw [mul_one, B.T_zero,sub_zero,one_mul] at h₀
  rw [← pow_succ', B.T_scale] at h₂
  have h2 : |2 * B.σ a a| ≤ 2 * u^2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
    exact h.entry' a a
  have he := err_scale _ h2 h₀
  rw [show B.T t (B.X a ^ 3) - t * I *
      (B.T t (B.X a ^ 2 * B.D a) + ((2 * B.σ a a : ℝ) : ℂ) * B.T t (B.D a)) =
    (B.T t (B.X a ^ 3) - ((2 * B.σ a a : ℝ) : ℂ) * B.T t (B.X a) -
      t * I * B.T t (B.X a ^ 2 * B.D a)) +
    (((2 * B.σ a a : ℝ) : ℂ) * B.T t (B.X a) -
      ((2 * B.σ a a : ℝ) : ℂ) * (t * I * B.T t (B.D a))) by ring]
  exact ((norm_add_le _ _).trans (add_le_add h₂ he)).trans_eq (by ring)

end

end ProperPlex.Stein
