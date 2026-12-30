module

public import RainbowMatchings.Reduction
public import ArrayPermanents.Direct.Transport
public import ArrayPermanents.Multi.Linear
public import NearTransversals.Reduction
public import NearTransversals.Flattening

@[expose] public section

/-! A symmetric Latin array with a distinguished diagonal colour. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi

namespace Model

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

abbrev Twin (n : ℕ) := Fin 2 × Fin n
abbrev PairVec (n : ℕ) := Vec (Twin n)

def entries (χ : Coloring n) : Slices.Array (Fin n) (Fin n) (Fin n) :=
  fun i j k => (graph χ i j k : ℂ) / (Real.sqrt n : ℂ)

theorem latin (h : Factorization s χ) : IsLatin χ :=
  ⟨h.row, fun y => by rw [show (fun i => χ i y) = χ y from funext fun i => h.symm i y]; exact h.row y⟩

theorem flat (h : Factorization s χ) : Slices.Flat (entries χ) := by
  have hn := Fin.pos s
  have hg := graph_polystochastic (latin h)
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · simpa [entries,coeff] using hg.flatten hn 0 z
  · simpa [entries,coeff,rotateArray] using hg.rotate.flatten hn 0 z
  · simpa [entries,coeff,rotateArray] using hg.rotate.rotate.flatten hn 0 z

def types (χ : Coloring n) (i : Fin 2) : Slices.Array (Fin n) (Fin n) (Fin n) :=
  if i = 0 then entries χ else rot (rot (entries χ))

def quadraticMap (χ : Coloring n) := Slices.square (stack (types χ))

theorem stack_valid (h : Factorization s χ) : Slices.Flat (stack (types χ)) := by
  refine stack_flat fun i => ?_
  unfold types
  split
  · exact flat h
  · exact ⟨(flat h).third,(flat h).first,(flat h).second⟩

theorem control_valid (h : Factorization s χ) : Localization.Control (quadraticMap χ) :=
  (stack_valid h).control

def tr (χ : Coloring n) (x y w : Plane n) : ℂ :=
  ∑ i, ∑ j, (x i * y j * w (χ i j)) / (Real.sqrt n : ℂ)

theorem tr_eq (χ : Coloring n) (x y w : Plane n) :
    tr χ x y w = Slices.triple (entries χ) (writeVec x) (writeVec y) (writeVec w) := by
  rw [tr,Slices.triple_sum]
  simp only [entries,graph,apply_ite Complex.ofReal,Complex.ofReal_one,
    Complex.ofReal_zero,ite_div,zero_div,ite_mul,zero_mul,writeVec_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp
  ring

theorem tr_bound (h : Factorization s χ) (x y w : Plane n) :
    ‖tr χ x y w‖ ≤ ‖writeVec x‖ * ‖writeVec y‖ * ‖writeVec w‖ := by
  rw [tr_eq]
  exact (flat h).bound _ _ _

theorem tr_rot (χ : Coloring n) (x y w : Plane n) :
    tr χ x y w = Slices.triple (types χ 1) (writeVec w) (writeVec x) (writeVec y) := by
  rw [tr_eq,Slices.triple_sum,Slices.triple_sum]
  simp only [types,one_ne_zero,if_false,rot]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext i
    rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem tr_swap (h : Factorization s χ) (x y w : Plane n) :
    tr χ x y w = tr χ y x w := by
  rw [tr,tr,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i, mul_comm (x j)]

end Model

end

end RainbowMatchings
