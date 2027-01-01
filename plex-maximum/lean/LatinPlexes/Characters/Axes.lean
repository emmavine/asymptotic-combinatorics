module

public import LatinPlexes.Inputs
public import PerfectCovers.Groups.Stationary
public import PerfectCovers.Directions.Unique

@[expose] public section

/-! Characters of the group and their exact stationary directions on copies. -/

namespace LatinPlexes.Characters

open NearTransversals PerfectCovers Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

variable {G : Type} [Group G] {n r : ℕ} {e : G ≃ Fin n} {T : Array3 (r*n)}

theorem character_count (G : Type) [Group G] [Finite G] :
    ∃ f : Fintype (G →* Circle), @Fintype.card _ f = Nat.card (Group.Abelianization G) := by
  let _ : Finite (Group.Abelianization G) :=
    Finite.of_surjective _ (Group.Abelianization.surjective_of G)
  let _ := Fintype.ofFinite (Group.Abelianization G)
  let a : (G →* Circle) ≃ (Group.Abelianization G →* Circle) := Group.Abelianization.lift
  let b : (Group.Abelianization G →* Circle) ≃
      AddChar (Additive (Group.Abelianization G)) Circle := by
    exact (AddChar.toMonoidHomEquiv (A := Additive (Group.Abelianization G)) (M := Circle)).symm
  let c := (a.trans b).trans AddChar.circleEquivComplex.toEquiv
  let _ := Fintype.ofEquiv _ c.symm
  refine ⟨inferInstance,?_⟩
  rw [Fintype.card_congr c,AddChar.card_eq,Nat.card_eq_fintype_card]
  exact Fintype.card_congr Additive.toMul

def letter (e : G ≃ Fin n) (x : Fin (r*n)) : G := e.symm (base x)

theorem letter_copy (e : G ≃ Fin n) (i : Fin r) (g : G) :
    letter e (copies n r (i,e g)) = g := by
  simp [letter,base]

theorem letter_surj (e : G ≃ Fin n) (hr : 0 < r) :
    Function.Surjective (letter (r := r) e) :=
  fun g => ⟨_,letter_copy e ⟨0,hr⟩ g⟩

theorem order_pos (e : G ≃ Fin n) (hr : 0 < r) : 0 < r*n :=
  Nat.mul_pos hr (Fin.pos (e 1))

theorem support_iff (e : G ≃ Fin n) (x y z : Fin (r*n)) :
    table e (base x) (base y) = base z ↔ letter e x * letter e y = letter e z :=
  e.apply_eq_iff_eq_symm_apply

def phase (e : G ≃ Fin n) (r : ℕ) (χ : G →* Circle) : Point (r*n) :=
  fun p => if p.1 = 2 then ((χ (letter e p.2))⁻¹ : Circle) else χ (letter e p.2)

def axis (e : G ≃ Fin n) (r : ℕ) (χ : G →* Circle) : Point (r*n) :=
  Groups.direction (phase e r χ)

theorem phase_norm (e : G ≃ Fin n) (r : ℕ) (χ : G →* Circle)
    (p : Coord (r*n)) : ‖phase e r χ p‖ = 1 := by
  simp [phase,apply_ite]

theorem phase_support (hs : Supported (table e) r T) (χ : G →* Circle)
    (t : Box (r*n)) (ht : raw T t ≠ 0) : boxProd (phase e r χ) t = 1 := by
  have he : letter e (t 0) * letter e (t 1) = letter e (t 2) := by
    rw [← support_iff]
    exact of_not_not fun h => ht (hs.1 _ _ _ h)
  rw [boxProd,Fin.prod_univ_three]
  change (χ (letter e (t 0)) : ℂ) * (χ (letter e (t 1)) : ℂ) *
    (((χ (letter e (t 2)))⁻¹ : Circle) : ℂ) = 1
  rw [← Circle.coe_mul,← Circle.coe_mul,← map_mul,he,mul_inv_cancel,Circle.coe_one]

theorem stationary (hr : 0 < r) (hw : Polystochastic T)
    (hs : Supported (table e) r T) (χ : G →* Circle) :
    Stationary T (axis e r χ) 1 :=
  Groups.stationary_direction (order_pos e hr) hw (phase_norm e r χ) (phase_support hs χ)

theorem first (e : G ≃ Fin n) (χ : G →* Circle) (x : Fin (r*n)) :
    axis e r χ (0,x) = (χ (letter e x) : ℂ) / (Real.sqrt (r*n : ℕ) : ℂ) := by
  simp [axis,Groups.direction,phase]

theorem distinct (hr : 0 < r) {χ ψ : G →* Circle}
    (h : Equivalent (axis e r χ) (axis e r ψ)) : χ = ψ := by
  obtain ⟨a,_,_,ha⟩ := h
  have hn := sqrt_complex_ne (order_pos e hr)
  have he (g : G) : (ψ g : ℂ) = a 0 * (χ g : ℂ) := by
    obtain ⟨x,hx⟩ := letter_surj e hr g
    have hh := ha 0 x
    rw [first,first,hx,← mul_div_assoc] at hh
    exact (div_left_inj' hn).mp hh
  have h0 := he 1
  rw [map_one,map_one,Circle.coe_one,mul_one] at h0
  exact MonoidHom.ext fun g => Circle.ext (by rw [he g,← h0,one_mul])

end

end LatinPlexes.Characters
