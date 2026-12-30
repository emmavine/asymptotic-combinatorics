module

public import LatinPlexes.Characters.Axes

@[expose] public section

/-! The flat reference array and the total character phase for an even number of copies. -/

namespace LatinPlexes.Characters

open NearTransversals PerfectCovers Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

variable {G : Type} [Group G] {n r : ℕ} {e : G ≃ Fin n} {T : Array3 (r*n)}

theorem line (e : G ≃ Fin n) (hr : 0 < r) (g : G) :
    (∑ x : Fin (r*n), if letter e x = g then 1/(r:ℝ) else 0) = 1 := by
  rw [← Equiv.sum_comp (copies n r),Fintype.sum_prod_type]
  simp [letter,base,Equiv.symm_apply_eq,hr.ne']

theorem flat_poly (e : G ≃ Fin n) (hr : 0 < r) :
    Polystochastic (flat (table e) r) where
  nonneg x y z := by unfold flat; split <;> positivity
  symbol x y := by
    refine Eq.trans ?_ (line e hr (letter e x * letter e y))
    refine sum_congr rfl fun z _ => ?_
    unfold flat
    exact if_congr ((support_iff e x y z).trans eq_comm) rfl rfl
  column x z := by
    refine Eq.trans ?_ (line e hr ((letter e x)⁻¹ * letter e z))
    refine sum_congr rfl fun y _ => ?_
    simp only [flat,support_iff,eq_inv_mul_iff_mul_eq]
  row y z := by
    refine Eq.trans ?_ (line e hr (letter e z * (letter e y)⁻¹))
    refine sum_congr rfl fun x _ => ?_
    simp only [flat,support_iff,eq_mul_inv_iff_mul_eq]

theorem flat_supported (e : G ≃ Fin n) (hr : 0 < r) :
    Supported (table e) r (flat (table e) r) := by
  refine ⟨fun x y z h => by simp [flat,h],fun x y z => ?_⟩
  linarith [(flat_poly e hr).nonneg x y z]

theorem product_power [Fintype G] (χ : G →* Circle) (he : Even r) :
    (∏ g : G, χ g)^r = 1 := by
  have hp : (∏ g : G, χ g) = (∏ g : G, χ g)⁻¹ := by
    simpa only [Equiv.inv_apply,map_inv,prod_inv_distrib] using
      (Equiv.prod_comp (Equiv.inv G) χ).symm
  obtain ⟨k,hk⟩ := he
  rw [hk,pow_add]
  conv_lhs => lhs; rw [hp,inv_pow]
  exact inv_mul_cancel _

theorem product_copies (e : G ≃ Fin n) (χ : G →* Circle) (he : Even r) :
    (∏ x : Fin (r*n), (χ (letter e x) : ℂ)) = 1 := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  rw [← Equiv.prod_comp (copies n r),Fintype.prod_prod_type]
  have hi (i : Fin r) :
      (∏ j : Fin n, (χ (letter e (copies n r (i,j))) : ℂ)) = ∏ g : G, (χ g : ℂ) := by
    rw [← Equiv.prod_comp e]
    simp only [letter_copy]
  simp only [hi,prod_const,card_univ,Fintype.card_fin]
  change (∏ g : G, Circle.coeHom (χ g))^r = 1
  rw [← map_prod,← map_pow,product_power χ he,map_one]

theorem phase_test (e : G ≃ Fin n) (hr : 0 < r) (he : Even r) (χ : G →* Circle) :
    Z (axis e r χ) = 1 := by
  have hp := product_copies e χ he
  have hi (i : Fin 3) : (∏ x, phase e r χ (i,x)) = 1 := by
    fin_cases i
    · exact hp
    · exact hp
    · change (∏ x : Fin (r*n), (χ (letter e x) : ℂ)⁻¹) = 1
      rw [prod_inv_distrib,hp,inv_one]
  change conj (∏ i, ∏ x, scaled (Groups.direction (phase e r χ)) (i,x)) = 1
  rw [Groups.scale_direction (order_pos e hr)]
  simp [hi]

end

end LatinPlexes.Characters
