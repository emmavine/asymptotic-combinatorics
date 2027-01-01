module

public import ProperPlex.Choice.Grid
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

noncomputable section

variable {ι E : Type} [Fintype ι] {M : ℕ} [NeZero M]

theorem wave_int (a : ℤ) : wave (a : ℝ) = 1 := by
  rw [wave]
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

theorem wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem wave_half {s : ℝ} (h : |s-1/2| ≤ 1/4) : (wave s).re ≤ 0 := by
  rw [wave, Complex.exp_ofReal_mul_I_re]
  obtain ⟨hl,hu⟩ := abs_le.mp h
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · nlinarith [mul_le_mul_of_nonneg_left hl Real.pi_pos.le, Real.pi_pos]
  · nlinarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le, Real.pi_pos]

def point (M : ℕ) (b : ι → ℤ) (i : ι) : ℝ := (b i : ℝ) / M

theorem approx_point (M : ℕ) [NeZero M] (y : ι → ℝ) :
    ∃ b : ι → ℤ, ∀ i, |point M b i - y i| ≤ 1 / (2 * M : ℝ) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  refine ⟨fun i => round (y i * M), fun i => ?_⟩
  have hh := abs_sub_round (y i * (M : ℝ))
  rw [abs_sub_comm] at hh
  unfold point
  rw [div_sub' hm.ne', mul_comm (M : ℝ) (y i), abs_div, abs_of_pos hm]
  calc
    _ ≤ (1/2)/(M : ℝ) := div_le_div_of_nonneg_right hh hm.le
    _ = _ := by ring

/-- Small corrections in a linear space, measured against rounded torus points. -/
def shifts (M : ℕ) (S : Submodule ℝ (E → ℝ)) (F : (E → ℝ) →ₗ[ℝ] (ι → ℝ))
    (d ε : ℝ) (hd : 0 ≤ d) (he : 0 ≤ ε) : Balls (Grid ι M) where
  mem j t := ∃ w ∈ S, (∀ e, |w e| ≤ j * d) ∧ ∃ b : ι → ℤ,
    gridPoint M b = t ∧ ∀ i, |point M b i - F w i| ≤ j * ε
  origin j := by
    refine ⟨0,S.zero_mem, ?_, 0, ?_, ?_⟩
    · simpa using fun _e : E => mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hd
    · ext i
      simp [gridPoint]
    · intro i
      simpa [point] using mul_nonneg (Nat.cast_nonneg (α := ℝ) j) he
  mono := by
    rintro i j t hij ⟨w, hw, hw', b, hb, hb'⟩
    have hh : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact ⟨w,hw,fun e => (hw' e).trans (mul_le_mul_of_nonneg_right hh hd),
      b,hb,fun a => (hb' a).trans (mul_le_mul_of_nonneg_right hh he)⟩
  sub := by
    rintro i j _ _ ⟨w,hw,h₁,b,rfl,h₂⟩ ⟨w',hw',h₃,b',rfl,h₄⟩
    refine ⟨w-w',S.sub_mem hw hw', ?_, b-b', ?_, ?_⟩
    · intro e
      rw [Pi.sub_apply, Nat.cast_add, add_mul]
      exact (abs_sub _ _).trans (add_le_add (h₁ e) (h₃ e))
    · ext a
      simp [gridPoint]
    · intro a
      have ha := (abs_sub _ _).trans (add_le_add (h₂ a) (h₄ a))
      rw [map_sub,Pi.sub_apply,Nat.cast_add,add_mul]
      unfold point at *
      rw [Pi.sub_apply,Int.cast_sub,sub_div,sub_sub_sub_comm]
      exact ha

end

end ProperPlex.Transfer
