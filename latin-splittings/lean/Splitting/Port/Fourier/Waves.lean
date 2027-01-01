module

/- Adapted from ProperPlex/Fourier/Waves.lean of the library ProperPlex. -/

public import Splitting.Port.Fourier.Base
public import ProperPlex.Phases.Wave

/-! # Character identities and restriction to active cells -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset Transfer SteinerArithmetic
open scoped ComplexConjugate

theorem Turns.wave_eq {x y : ℝ} (h : Turns x y) : wave x = wave y := by
  obtain ⟨k, rfl⟩ := h
  rw [wave_add, wave_int, mul_one]

namespace Fourier

variable {V E I : Type} {m : ℕ} {b : Fin m}

/-- Identify the two existing normalizations of the character in turns. -/
theorem wave_eq_turn (x : ℝ) : wave x = turn x := by
  unfold wave turn
  push_cast
  ring_nf

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

@[simp] theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by rw [wave_eq_turn, turn_norm]

theorem wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  rw [wave_eq_turn, wave_eq_turn, Phases.turn_neg]

theorem wave_sub (x y : ℝ) : wave (x - y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

theorem wave_sum (s : Finset I) (f : I → ℝ) : wave (∑ i ∈ s, f i) = ∏ i ∈ s, wave (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, wave_add, ih]

theorem char_congr (p : Fin m → ℝ) {s t : Fin m → ℝ} (h : ∀ i, Turns (s i) (t i)) :
    char p s = char p t := by
  exact sum_congr rfl fun i _ => by rw [(h i).wave_eq]

theorem char_zero {p : Fin m → ℝ} (hp : ∑ i, p i = 1) : char p 0 = 1 := by
  simp [char, ← Complex.ofReal_sum, hp]

theorem char_norm_le {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (t : Fin m → ℝ) : ‖char p t‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans_eq ?_
  simpa only [norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hp _)] using ht

variable [Fintype V] [Fintype E] {A : E → Finset V} {k : Fin m → ℕ} {p : E → Fin m → ℝ}

@[simp] theorem cell_zero (A : E → Finset V) (b : Fin m) (e : E) :
    cell A (0 : Angles b V) e = 0 := by
  funext i
  simp [cell, extend, cellSum]

theorem integrand_zero (A : E → Finset V) (k : Fin m → ℕ) {p : E → Fin m → ℝ}
    (ht : ∀ e, ∑ i, p e i = 1) (b : Fin m) : integrand A k p (0 : Angles b V) = 1 := by
  simp [integrand, linear, char_zero (ht _)]

theorem norm_integrand (A : E → Finset V) (k : Fin m → ℕ) (p : E → Fin m → ℝ)
    (θ : Angles b V) : ‖integrand A k p θ‖ = ∏ e, ‖char (p e) (cell A θ e)‖ := by
  rw [integrand, norm_mul, norm_prod, wave_norm, mul_one]

variable [DecidableEq V] [DecidableEq E] {n r ρ : ℕ} {α : ℝ} {D G : Finset E}

theorem char_forced (h : Law A n r ρ α k b D G p) {e : E} (he : e ∉ D)
    (θ : Angles b V) : char (p e) (cell A θ e) = 1 := by
  unfold char
  rw [sum_eq_single b]
  · simp [h.forced he]
  · intro i _ hi
    simp [h.zero e he i hi]
  · simp

theorem integrand_active (h : Law A n r ρ α k b D G p) (θ : Angles b V) :
    integrand A k p θ = (∏ e ∈ D, char (p e) (cell A θ e)) * wave (-linear k θ) := by
  unfold integrand
  rw [prod_subset (subset_univ D) (fun _ _ he => char_forced h he θ)]

theorem integrand_norm_le (h : Law A n r ρ α k b D G p) (θ : Angles b V) :
    ‖integrand A k p θ‖ ≤ 1 := by
  rw [norm_integrand]
  calc
    _ ≤ ∏ _e : E, (1 : ℝ) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun e _ => char_norm_le (h.nonneg e) (h.total e) _)
    _ = _ := by simp

end Fourier
end ProperPlex
end
