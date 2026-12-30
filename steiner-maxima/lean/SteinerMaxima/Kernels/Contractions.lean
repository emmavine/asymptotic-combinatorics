module

public import SteinerMaxima.Kernels.Moments

@[expose] public section

/-! Conditional moments in the last slots retain symmetry and stationarity. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

def lower3 (C : Vec3 n) (u : Phase n) : Vec2 n := fun x y => T1 (C x y) u / (n:ℂ)

def lower4 (D : Vec4 n) (u : Phase n) : Vec3 n := fun x y z => T1 (D x y z) u / (n:ℂ)

theorem triple (hn : 0 < n) (hu : Sym3 C) (u : Phase n) : Triple u (lower3 C u) C := by
  refine ⟨hu,?_⟩
  intro x y
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [lower3,mul_div_cancel₀ _ hp]
  simp only [T1,smul_eq_mul]

theorem quad (hn : 0 < n) (hu : Sym4 D) (u : Phase n) : Quad u (lower4 D u) D := by
  refine ⟨hu,?_⟩
  intro x y z
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [lower4,mul_div_cancel₀ _ hp]
  simp only [T1,smul_eq_mul]

theorem lower3_sym (h : Sym3 C) (u : Phase n) : Sym2 (lower3 C u) := by
  intro x y
  rw [lower3,lower3,h.swap]

theorem lower4_sym (h : Sym4 D) (u : Phase n) : Sym3 (lower4 D u) := by
  constructor
  · intro x y
    funext z
    rw [lower4,lower4,h.swap]
  · intro x y z
    rw [lower4,lower4,(h.tail x).swap]

theorem lower3_contract (C : Vec3 n) (u : Phase n) (x : Fin n) :
    ∑ y, lower3 C u x y * u y = T2 (C x) u / (n:ℂ) := by
  rw [T2,sum_div]
  exact sum_congr rfl fun y _ => by rw [lower3]; ring

theorem lower4_contract (D : Vec4 n) (u : Phase n) (x : Fin n) :
    ∑ y, lower3 (lower4 D u) u x y * u y = T3 (D x) u / (n:ℂ)^2 := by
  rw [lower3_contract,T2,T3,sq,← div_div,sum_div (f := fun y => u y*T2 (D x y) u)]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [T1,T2,mul_sum,mul_sum,sum_div]
  exact sum_congr rfl fun z _ => by rw [lower4,smul_eq_mul]; ring

theorem last_pair3 (hn : 0 < n) (hv : Peak (Laws.completion 3 E) ε v) (x : Fin n) :
    ∑ y, lower3 (raw3 E) (Directions.scaled v) x y * Directions.scaled v y =
      (n:ℂ)*value (Laws.completion 3 E) v*conj (Directions.scaled v x) := by
  have ht := fixed_moment (d := 2) hn hv x
  rw [moment_two] at ht
  change T2 (raw3 E x) (Directions.scaled v) = _ at ht
  rw [lower3_contract,ht]
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem last_pair4 (hn : 0 < n) (hv : Peak (Laws.completion 4 E) ε v) (x : Fin n) :
    let u := Directions.scaled v
    ∑ y, lower3 (lower4 (raw4 E) u) u x y * u y =
      (n:ℂ)*value (Laws.completion 4 E) v*conj (u x) := by
  have ht := fixed_moment (d := 3) hn hv x
  rw [moment_three] at ht
  change T3 (raw4 E x) (Directions.scaled v) = _ at ht
  dsimp only
  rw [lower4_contract,ht]
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem diag3 (E : System n) (hu : ∑ i, u i = 0) (x : Fin n) :
    lower3 (raw3 E) u x x = 0 := by
  simp [lower3,T1,raw3,repeat3,hu]

theorem diag4 (E : System n) (hu : ∑ i, u i = 0) (x : Fin n) :
    lower3 (lower4 (raw4 E) u) u x x = 0 := by
  simp [lower3,lower4,T1,raw4,repeat4,hu]

end

end SteinerMaxima.Kernels
