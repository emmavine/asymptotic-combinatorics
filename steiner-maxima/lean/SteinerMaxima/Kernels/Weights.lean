module

public import SteinerMaxima.Kernels.Moments

@[expose] public section

/-! The two laws for the cubic term, with zero law for arity four. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

open Mean

def weights (E : System n) : Weights n := fun x y z => w3 E x y z / (n:ℝ)^3

theorem tri_injective {x y z : Fin n} (hp : apart (x,y,z)) :
    Function.Injective ![x,y,z] := by
  obtain ⟨hxy,hxz,hyz⟩ := hp
  change x ≠ y at hxy
  change x ≠ z at hxz
  change y ≠ z at hyz
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hxy,hxz,hyz,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz]

theorem weight_marginal (hn : 3 ≤ n) (hE : IsDesign 3 E) (x y : Fin n) :
    ∑ z, weights E x y z = 1/(n:ℝ)^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [weights,← sum_div,line3 hn hE]
  field_simp

theorem weight_total (hn : 3 ≤ n) (hE : IsDesign 3 E) :
    ∑ p, Mean.val (weights E) p = 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [Mean.val,Fintype.sum_prod_type,weight_marginal hn hE,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem weight_value (hn : 3 ≤ n) {p : Tri n} (ha : apart p)
    (hb : Mean.val (weights E) p ≠ 0) : (n:ℝ)^2 * Mean.val (weights E) p = ((n:ℝ)-2)/n := by
  obtain ⟨x,y,z⟩ := p
  have hi := tri_injective ha
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : w3 E x y z = (n:ℝ)-2 := by
    rw [w3,Laws.completion,if_pos hi]
    split
    · rw [Nat.cast_sub (by omega : 3 ≤ n+1)]
      push_cast
      ring
    · rename_i h
      simp [Mean.val,weights,w3,Laws.completion,hi,h] at hb
  simp only [Mean.val,weights,he]
  field_simp

theorem law3 (hn : 3 ≤ n) (hE : IsDesign 3 E) : Law (weights E) 1 := by
  refine ⟨?_,?_,?_,weight_total hn hE,le_rfl,fun x y => (weight_marginal hn hE x y).le,?_,?_⟩
  · intro p
    exact div_nonneg (w3_nonneg _ _ _ _) (by positivity)
  · intro x y z
    rw [weights,weights,swap3]
  · intro x y z
    rw [weights,weights,last3]
  · rintro ⟨x,y,z⟩
    have hh := single_le_sum (s := univ) (f := weights E x y)
      (fun i _ => div_nonneg (w3_nonneg _ _ _ _) (by positivity)) (mem_univ z)
    rw [weight_marginal hn hE,le_div_iff₀ (by
      have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity)] at hh
    rw [mul_comm]
    exact hh
  · intro p ha hb
    rw [weight_value hn ha hb]
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    field_simp
    linarith

theorem law4 (n : ℕ) : Law (0 : Weights n) 0 := by
  constructor
  · intro p; exact le_rfl
  · intros; rfl
  · intros; rfl
  · simp [Mean.val]
  · norm_num
  · intro x y
    simp only [Pi.zero_apply,sum_const_zero]
    positivity
  · intro p; simp [Mean.val]
  · intro p _ h; exact (h rfl).elim

end

end SteinerMaxima.Kernels
