module

public import SteinerMatchings.Diagonal.Defect

@[expose] public section

/-! Changing the normalization from the falling factorial to the square of the order. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

theorem rescale {N M L B E : ℝ} {X Y : ℂ}
    (hn : 0 < N) (hm : N^2 ≤ 4*M) (hl : 0 ≤ L)
    (hu : 0 ≤ N^2-M) (hd : N^2-M ≤ N*L)
    (hx : ‖(M:ℂ)*X + (N:ℂ)*Y‖ ≤ B) (hy : ‖Y‖ ≤ E) :
    N * ‖(N:ℂ) * X + Y‖ ≤ 4 * (B + L*E) := by
  have hm' : 0 < M := by nlinarith [sq_pos_of_pos hn]
  have hb := (norm_nonneg _).trans hx
  have he := (norm_nonneg _).trans hy
  have hh : (M:ℂ) * ((N:ℂ) * ((N:ℂ)*X + Y)) =
      ((N^2:ℝ):ℂ) * ((M:ℂ)*X + (N:ℂ)*Y) - ((N*(N^2-M):ℝ):ℂ) * Y := by
    push_cast
    ring
  apply le_of_mul_le_mul_left _ hm'
  calc
    _ = ‖(M:ℂ) * ((N:ℂ) * ((N:ℂ)*X + Y))‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hm', abs_of_pos hn]
    _ ≤ N^2 * B + N*(N*L) * E := by
      rw [hh]
      apply (norm_sub_le _ _).trans
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg hn.le hu)]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
        (mul_le_mul (mul_le_mul_of_nonneg_left hd hn.le) hy (norm_nonneg _) (by positivity))
    _ = N^2 * (B + L*E) := by ring
    _ ≤ 4*M * (B + L*E) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

theorem size_bounds (hn : 2*J+2 ≤ n) (hs : Sᶜ.card ≤ J) :
    n ≤ 2*(S.card-1) ∧ n ≤ S.card+J := by
  rw [card_compl, Fintype.card_fin] at hs
  omega

theorem denominator_bounds {N m J : ℝ} (hn : 0 < N) (hm : N ≤ 2*(m-1))
    (hu : m ≤ N) (hl : N ≤ m+J) :
    N^2 ≤ 4*(m*(m-1)) ∧ 0 ≤ N^2 - m*(m-1) ∧ N^2 - m*(m-1) ≤ N*(2*J+1) := by
  have hp : 0 < m := by linarith
  have h₁ := mul_le_mul hm (by linarith : N ≤ 2*m) hn.le (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (by linarith : N-m ≤ J) hn.le
  have h₃ := mul_le_mul hu (by linarith : N-m+1 ≤ J+1) (by linarith) hn.le
  have h₄ := mul_self_le_mul_self hp.le hu
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem Control.mixed_zero_bound (h : Control v K) (hn : 2*J+2 ≤ n) (hs : Sᶜ.card ≤ J) :
    (n:ℝ) * ‖(n:ℂ) * mixed v S 0 + target v S‖ ≤ bound J K 0 := by
  have hn' : 0 < n := by omega
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  obtain ⟨hl,hu⟩ := size_bounds hn hs
  have hm : 2 ≤ S.card := by omega
  have he : (n:ℝ) ≤ 2*((S.card:ℝ)-1) := by
    have hh : (n:ℝ) ≤ 2*((S.card-1:ℕ):ℝ) := by exact_mod_cast hl
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hh
  have hc : (S.card:ℝ) ≤ n := by exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S)
  have hd : (n:ℝ) ≤ S.card + (J:ℝ) := by exact_mod_cast hu
  obtain ⟨h₁,h₂,h₃⟩ := denominator_bounds hp he hc hd
  rw [bound, ← Complex.ofReal_natCast n]
  apply rescale hp h₁ (by positivity) h₂ h₃ _ (h.target_le hn' S)
  have hn'' : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_natCast, mixed_zero hn' v hm, target, mul_left_comm (n:ℂ),
    mul_div_cancel₀ _ hn'']
  exact h.double_bound hs

end

end SteinerMatchings.Diagonal
