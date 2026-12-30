module

public import SteinerMaxima.Kernels.Skeleton
public import SteinerMatchings.Design.Lines

@[expose] public section

/-! The completed table with its entries written as two short tuples. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

def w3 (E : System n) (x y z : Fin n) : ℝ := Laws.completion 3 E ![x,y,z]

def w4 (E : System n) (x y z w : Fin n) : ℝ := Laws.completion 4 E ![x,y,z,w]

def raw3 (E : System n) : Vec3 n := fun x y z => w3 E x y z

def raw4 (E : System n) : Vec4 n := fun x y z w => w4 E x y z w

theorem swap3 (E : System n) (x y z : Fin n) : w3 E x y z = w3 E y x z := by
  have he : ![x,y,z] ∘ Equiv.swap (0:Fin 3) 1 = ![y,x,z] := by
    funext j
    fin_cases j <;> simp [Equiv.swap_apply_def]
  exact ((congrArg (Laws.completion 3 E) he.symm).trans
    (Design.completion_symmetric _ _ _ _)).symm

theorem last3 (E : System n) (x y z : Fin n) : w3 E x y z = w3 E x z y := by
  have he : ![x,y,z] ∘ Equiv.swap (1:Fin 3) 2 = ![x,z,y] := by
    funext j
    fin_cases j <;> simp [Equiv.swap_apply_def]
  exact ((congrArg (Laws.completion 3 E) he.symm).trans
    (Design.completion_symmetric _ _ _ _)).symm

theorem swap4 (E : System n) (x y z w : Fin n) : w4 E x y z w = w4 E y x z w := by
  have he : ![x,y,z,w] ∘ Equiv.swap (0:Fin 4) 1 = ![y,x,z,w] := by
    funext j
    fin_cases j <;> simp [Equiv.swap_apply_def]
  exact ((congrArg (Laws.completion 4 E) he.symm).trans
    (Design.completion_symmetric _ _ _ _)).symm

theorem middle4 (E : System n) (x y z w : Fin n) : w4 E x y z w = w4 E x z y w := by
  have he : ![x,y,z,w] ∘ Equiv.swap (1:Fin 4) 2 = ![x,z,y,w] := by
    funext j
    fin_cases j <;> simp [Equiv.swap_apply_def]
  exact ((congrArg (Laws.completion 4 E) he.symm).trans
    (Design.completion_symmetric _ _ _ _)).symm

theorem last4 (E : System n) (x y z w : Fin n) : w4 E x y z w = w4 E x y w z := by
  have he : ![x,y,z,w] ∘ Equiv.swap (2:Fin 4) 3 = ![x,y,w,z] := by
    funext j
    fin_cases j <;> simp [Equiv.swap_apply_def]
  exact ((congrArg (Laws.completion 4 E) he.symm).trans
    (Design.completion_symmetric _ _ _ _)).symm

theorem sym3 (E : System n) : Sym3 (raw3 E) := by
  refine ⟨?_,fun x y z => congrArg Complex.ofReal (last3 E x y z)⟩
  intro x y
  funext z
  exact congrArg Complex.ofReal (swap3 E x y z)

theorem sym4 (E : System n) : Sym4 (raw4 E) := by
  constructor
  · intro x y
    funext z w
    exact congrArg Complex.ofReal (swap4 E x y z w)
  · intro x
    refine ⟨?_,fun y z w => congrArg Complex.ofReal (last4 E x y z w)⟩
    intro y z
    funext w
    exact congrArg Complex.ofReal (middle4 E x y z w)

theorem w3_nonneg (E : System n) (x y z : Fin n) : 0 ≤ w3 E x y z :=
  Design.completion_nonneg _ _ _

theorem w4_nonneg (E : System n) (x y z w : Fin n) : 0 ≤ w4 E x y z w :=
  Design.completion_nonneg _ _ _

theorem line3 (hn : 3 ≤ n) (hE : IsDesign 3 E) (x y : Fin n) :
    ∑ z, w3 E x y z = n := by
  have he (z : Fin n) : Function.update ![x,y,y] (2:Fin 3) z = ![x,y,z] := by
    funext j
    fin_cases j <;> simp [Function.update_apply]
  simpa only [he,w3] using (Design.completion_balanced hn hE).line 2 ![x,y,y]

theorem line4 (hn : 4 ≤ n) (hE : IsDesign 4 E) (x y z : Fin n) :
    ∑ w, w4 E x y z w = n := by
  have he (w : Fin n) : Function.update ![x,y,z,z] (3:Fin 4) w = ![x,y,z,w] := by
    funext j
    fin_cases j <;> simp [Function.update_apply]
  simpa only [he,w4] using (Design.completion_balanced hn hE).line 3 ![x,y,z,z]

theorem repeat3 (E : System n) (x y : Fin n) : w3 E x x y = 1 := by
  have h : ¬ Function.Injective ![x,x,y] :=
    fun hi => (by decide : (0:Fin 3) ≠ 1) (hi (by simp))
  rw [w3,Laws.completion,if_neg h]

theorem repeat4 (E : System n) (x y z : Fin n) : w4 E x x y z = 1 := by
  have h : ¬ Function.Injective ![x,x,y,z] :=
    fun hi => (by decide : (0:Fin 4) ≠ 1) (hi (by simp))
  rw [w4,Laws.completion,if_neg h]

end

end SteinerMaxima.Kernels
