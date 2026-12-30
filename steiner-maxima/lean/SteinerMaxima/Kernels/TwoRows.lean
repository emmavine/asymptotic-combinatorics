module

public import SteinerMaxima.Kernels.Jensen

@[expose] public section

/-! The four-place average restricts to a balanced two-place form. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

theorem third_bound4 (hp : Point u a) (hn : 4 ≤ n) (hE : IsDesign 4 E) (x y z : Fin n) :
    ‖lower4 (raw4 E) u x y z‖ ≤ 2 :=
  average_bound hp (w4 E x y z) (w4_nonneg E x y z) (line4 hn hE x y z)

theorem second_eval (D : Vec4 n) (u : Phase n) (x y : Fin n) :
    lower3 (lower4 D u) u x y = T2 (D x y) u / (n:ℂ)^2 := by
  rw [lower3,T1,T2,sq,← div_div,sum_div (f := fun z => u z*T1 (D x y z) u)]
  congr 1
  exact sum_congr rfl fun z _ => by rw [lower4,smul_eq_mul]; ring

theorem second_bound4 (hn : 4 ≤ n) (hE : IsDesign 4 E) (hv : Peak (Laws.completion 4 E) ε v)
    (x y : Fin n) :
    ‖lower3 (lower4 (raw4 E) (Directions.scaled v)) (Directions.scaled v) x y‖ ≤ 1 := by
  have hw := ((Design.completion_balanced hn hE).tail x).tail y
  have hh := Profiles.bilinear (by omega) hw hv.unit
  rw [Profiles.form_moment (by omega),moment_two] at hh
  rw [second_eval]
  exact hh

theorem pair_square4 (hn : 4 ≤ n) (hE : IsDesign 4 E) (hv : Peak (Laws.completion 4 E) ε v) :
    let u := Directions.scaled v
    ∑ x, ∑ y, ‖lower3 (lower4 (raw4 E) u) u x y‖^2 ≤ (n:ℝ)^2 := by
  intro u
  apply (sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) fun y _ =>
    pow_le_one₀ (norm_nonneg _) (second_bound4 hn hE hv x y) (n := 2))).trans
  simp [sq]

theorem pair4 (hn : 10 ≤ n) (hE : IsDesign 4 E) (hv : Peak (Laws.completion 4 E) ε v) :
    let u := Directions.scaled v
    Pair u (value (Laws.completion 4 E) v) (lower3 (lower4 (raw4 E) u) u) := by
  intro u
  refine ⟨lower3_sym (lower4_sym (sym4 E) _) _,last_pair4 (by omega) hv,?_,
    pair_square4 (by omega) hE hv,diag4 E⟩
  intro x y
  exact (second_bound4 (by omega) hE hv x y).trans (by norm_num)

end

end SteinerMaxima.Kernels
