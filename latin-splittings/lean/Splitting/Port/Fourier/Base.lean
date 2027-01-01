module

/- Adapted from ProperPlex/Fourier/Base.lean of the library ProperPlex. -/

public import Splitting.Port.Colors.Base
public import ProperPlex.Choice.Shifts

/-! # The finite Fourier domain and the integrand in turns -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Transfer

variable {V E : Type} {m M : ℕ} {b : Fin m}

/-- The non-distinguished colours. -/
abbrev Free (b : Fin m) := {i : Fin m // i ≠ b}

/-- One grid coordinate per free colour and vertex. -/
abbrev Domain (b : Fin m) (V : Type) (M : ℕ) := Grid (Free b × V) M

/-- Real lifts in turns, with one function for each free colour. -/
abbrev Angles (b : Fin m) (V : Type) := Free b → V → ℝ

/-- Balanced real lifts of a grid point. -/
def angles [NeZero M] (a : Domain b V M) : Angles b V :=
  fun i v => (lift a (i, v) : ℝ) / M

/-- Supply zero angles for the distinguished colour. -/
def extend (θ : Angles b V) (i : Fin m) : V → ℝ :=
  if h : i ≠ b then θ ⟨i, h⟩ else 0

@[simp] theorem extend_b (θ : Angles b V) : extend θ b = 0 := by simp [extend]

@[simp] theorem extend_free (θ : Angles b V) (i : Free b) : extend θ i.val = θ i := by
  simp [extend, i.property]

theorem extend_ne (θ : Angles b V) {i : Fin m} (hi : i ≠ b) : extend θ i = θ ⟨i, hi⟩ :=
  dif_pos hi

/-- The characteristic function of the colour at one cell. -/
def char (p : Fin m → ℝ) (t : Fin m → ℝ) : ℂ := ∑ i, (p i : ℂ) * wave (t i)

/-- The m angles at a cell, including the zero angle. -/
def cell (A : E → Finset V) (θ : Angles b V) (e : E) (i : Fin m) : ℝ :=
  cellSum A (extend θ i) e

@[simp] theorem cell_b (A : E → Finset V) (θ : Angles b V) (e : E) : cell A θ e b = 0 := by
  simp [cell, cellSum]

@[simp] theorem cell_free (A : E → Finset V) (θ : Angles b V) (e : E) (i : Free b) :
    cell A θ e i.val = cellSum A (θ i) e := by simp [cell]

/-- Linear phase determined by the prescribed star sums. -/
def linear [Fintype V] (k : Fin m → ℕ) (θ : Angles b V) : ℝ :=
  ∑ i : Free b, (k i.val : ℝ) * ∑ v, θ i v

/-- The exact integrand, defined on arbitrary real representatives. -/
def integrand [Fintype V] [Fintype E] (A : E → Finset V) (k : Fin m → ℕ)
    (p : E → Fin m → ℝ) (θ : Angles b V) : ℂ :=
  (∏ e, char (p e) (cell A θ e)) * wave (-linear k θ)

/-- Pointwise agreement modulo one on the free coordinates. -/
def Congruent (θ η : Angles b V) : Prop := ∀ i v, Turns (θ i v) (η i v)

end ProperPlex.Fourier

end
