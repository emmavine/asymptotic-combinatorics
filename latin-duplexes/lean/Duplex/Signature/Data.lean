module

public import Duplex.Lattice.Bridge
public import Duplex.Exchange.Data

@[expose] public section

/-!
# The data of the count of signatures

A `Layer` is a frame with its list of phases and with a test of the maximum which still holds. `Layers` contains one layer for each step
of a selection. The domain of each layer is the one of the selection, the earlier lists are prefixes of the last one, each layer before
the last one has a space of small lifts of dimension at least three, and the last one has dimension at most two.
-/

namespace Duplex.Signature
open Finset ProperPlex Duplex.Dense Duplex.Lattice Scales

noncomputable section

variable {n : ℕ}

/-- A frame, a list and a test, at the exponent `s`. -/
structure Layer (n : ℕ) (E : Exps) (η Q c v : ℝ) (J : ℕ) (s : ℝ) where
  F : Frame n
  hot : Finset (Letter n)
  ρ : Cell n → ℝ
  g : ℝ
  φ : ℕ → Phase n
  δ : ℕ → Cell n → ℝ
  p : ℕ
  stage : Stage F E η Q c v J hot ρ g φ δ p
  /-- The domain where the test was chosen. -/
  C₀ : Finset (Cell n)
  before : Chain F.L C₀ (height E n) φ δ p
  test : Test F.L C₀ δ p (tiny n)
  kept : F.C ⊆ test.kept (n ^ᵣ (-1 - s))
  holds : test.Holds F.C

/-- The space of the small lifts of a layer. -/
def Layer.space {E : Exps} {η Q c v : ℝ} {J : ℕ} {s : ℝ} (W : Layer n E η Q c v J s) : Submodule ℝ (Cell n → ℝ) :=
  W.F.plane W.δ W.p (n ^ᵣ (1 + E.γ))

/-- **Input from the selection**: one layer for each step. -/
structure Layers {L : Square n} {hL : IsLatin L} {E : Exps} (S : Exchange.Selection (Exchange.ofLatin hL) E) (η Q c v : ℝ) (J : ℕ) where
  layer : (i : ℕ) → i ≤ S.m → Layer n E η Q c v J (E.s i)
  square : ∀ i hi, (layer i hi).F.L = L
  dom : ∀ i hi, (layer i hi).F.C = S.dom i
  /-- The earlier lists are prefixes of the last one. -/
  len : ∀ i hi, (layer i hi).p ≤ (layer S.m le_rfl).p
  lifts : ∀ i hi, ∀ j < (layer i hi).p, (layer S.m le_rfl).δ j = (layer i hi).δ j
  /-- The last letters are those whose star was not removed. -/
  letters : ∀ x, (x ∈ (layer S.m le_rfl).F.act ∨ x ∈ (layer S.m le_rfl).F.sup) ↔ x ∉ S.Xs
  /-- A layer ends because its space has three independent members. -/
  three : ∀ i (hi : i < S.m), 3 ≤ Module.finrank ℝ (layer i hi.le).space
  two : Module.finrank ℝ (layer S.m le_rfl).space ≤ 2
  v_le : v ≤ E.u

end

end Duplex.Signature
