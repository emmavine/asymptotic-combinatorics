module

/- Adapted from ProperPlex/CellBounds/Pairs.lean of the library ProperPlex. -/

public import Splitting.Port.Gradient.Main
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Squared modulus of a characteristic function as a sum over ordered pairs -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Transfer
open scoped ComplexConjugate

variable {m : ℕ} {p x : Fin m → ℝ} {δ : Fin m → Fin m → ℝ}

/-- The expectation over two independent draws with law p. -/
def pairAvg (p : Fin m → ℝ) (f : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * f i j

theorem pairAvg_const (ht : ∑ i, p i = 1) (c : ℝ) : pairAvg p (fun _ _ => c) = c := by
  simp only [pairAvg, ← sum_mul, ← mul_sum, ht, mul_one, one_mul]

theorem pairAvg_add (p : Fin m → ℝ) (f g : Fin m → Fin m → ℝ) :
    pairAvg p (fun i j => f i j + g i j) = pairAvg p f + pairAvg p g := by
  simp only [pairAvg, mul_add, sum_add_distrib]

theorem pairAvg_sub (p : Fin m → ℝ) (f g : Fin m → Fin m → ℝ) :
    pairAvg p (fun i j => f i j - g i j) = pairAvg p f - pairAvg p g := by
  simp only [pairAvg, mul_sub, sum_sub_distrib]

theorem pairAvg_mul (p : Fin m → ℝ) (c : ℝ) (f : Fin m → Fin m → ℝ) :
    pairAvg p (fun i j => c * f i j) = c * pairAvg p f := by
  simp only [pairAvg, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pairAvg_mono (hp : ∀ i, 0 ≤ p i) {f g : Fin m → Fin m → ℝ}
    (h : ∀ i j, f i j ≤ g i j) : pairAvg p f ≤ pairAvg p g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hp i) (hp j))

theorem pairAvg_abs (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {f : Fin m → Fin m → ℝ} {B : ℝ} (h : ∀ i j, |f i j| ≤ B) : |pairAvg p f| ≤ B := by
  exact abs_le.mpr
    ⟨(pairAvg_const ht (-B)).symm.le.trans (pairAvg_mono hp fun i j => (abs_le.mp (h i j)).1),
      (pairAvg_mono hp (g := fun _ _ => B) fun i j => (abs_le.mp (h i j)).2).trans_eq
        (pairAvg_const ht B)⟩

theorem wave_re (x : ℝ) : (wave x).re = Real.cos (2 * Real.pi * x) :=
  Complex.exp_ofReal_mul_I_re _

/-- Pairwise differences in radians, represented modulo one full turn. -/
def Differences (x : Fin m → ℝ) (δ : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j, wave (x i - x j) = Complex.exp ((δ i j : ℂ) * Complex.I)

theorem Differences.add {y : Fin m → ℝ} {t : Fin m → Fin m → ℝ}
    (h : Differences x δ) (g : Differences y t) :
    Differences (x + y) (fun i j => δ i j + t i j) := by
  intro i j
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, wave_add, h i j, g i j,
    Complex.ofReal_add, add_mul, Complex.exp_add]

theorem Differences.char_sq (h : Differences x δ) (p : Fin m → ℝ) :
    ‖char p x‖ ^ 2 = pairAvg p (fun i j => Real.cos (δ i j)) := by
  have he : ‖char p x‖ ^ 2 = (char p x * conj (char p x)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [he, char]
  simp only [map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum, Complex.re_sum, pairAvg]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hw : (p i : ℂ) * wave (x i) * (p j * conj (wave (x j))) =
      ((p i * p j : ℝ) : ℂ) * wave (x i - x j) := by
    rw [wave_sub, Complex.ofReal_mul]
    ring
  rw [hw, h i j, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem differences_d {V E : Type} (A : E → Finset V) {b : Fin m} (θ : Angles b V) (e : E) :
    Differences (cell A θ e) (d A θ e) := by
  intro i j
  let t := cell A θ e i - cell A θ e j
  exact (show Turns t (Selection.center t) from ⟨round t, by simp [Selection.center]⟩).wave_eq

theorem differences_increment {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : E → Finset V) {b : Fin m} (x : Angles b V) (e : E) :
    Differences (cell A x e) (increment A x e) := by
  intro i j
  rw [increment_eq]
  rfl

end ProperPlex.Fourier

end
