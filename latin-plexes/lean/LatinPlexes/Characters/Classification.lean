module

public import LatinPlexes.Characters.Translations

@[expose] public section

/-! One block determines the character attached to a peak of the flat array. -/

namespace LatinPlexes.Characters

open NearTransversals PerfectCovers Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

variable {G : Type} [Group G] {n r : ℕ} {e : G ≃ Fin n} {T : Array3 (r*n)}

variable {ε lam : ℝ} {u : Point (r*n)}

theorem first_fiber (hu : Stationary (flat (table e) r) u lam) {x y : Fin (r*n)}
    (hxy : letter e x = letter e y) : u (0,x) = u (0,y) := by
  have hb : base x = base y := e.symm.injective hxy
  have hc : contract (flat (table e) r) u 0 x = contract (flat (table e) r) u 0 y := by
    have hh (a b : Fin (r*n)) : wheel (flat (table e) r) 0 x a b =
        wheel (flat (table e) r) 0 y a b := by
      change flat (table e) r x a b = flat (table e) r y a b
      simp only [flat,hb]
    simp only [contract,hh]
  have hx := hu.2.2.2 0 x
  have hy := hu.2.2.2 0 y
  rw [form_coord,hc] at hx
  rw [form_coord] at hy
  exact (starRingEnd ℂ).injective
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hu.2.1.ne') (hx.symm.trans hy))

theorem left_character (hr : 0 < r) (he : 0 ≤ ε) (hs : ε ≤ 1/10000)
    (hu : Peak (flat (table e) r) ε u) :
    ∃ χ : G →* Circle, ∀ g x, u (0,move e r g x) = (χ g:ℂ) * u (0,x) := by
  choose a ha using left_phase hr he hs hu
  have hex : ∃ x, u (0,x) ≠ 0 := by
    by_contra! h
    simpa [h] using hu.1.1 0
  obtain ⟨x,hx⟩ := hex
  have h1 : a 1 = 1 := by
    apply Circle.ext
    apply mul_right_cancel₀ hx
    rw [← ha,Circle.coe_one,one_mul]
    exact first_fiber hu.2 (by rw [move_letter,one_mul])
  have hm (g h : G) : a (g*h) = a g * a h := by
    apply Circle.ext
    apply mul_right_cancel₀ hx
    rw [← ha,Circle.coe_mul,mul_assoc,← ha,← ha]
    exact first_fiber hu.2 (by rw [move_letter,move_letter,move_letter,mul_assoc])
  exact ⟨⟨⟨a,h1⟩,hm⟩,ha⟩

theorem first_block (hr : 0 < r) (he : 0 ≤ ε) (hs : ε ≤ 1/10000)
    (hu : Peak (flat (table e) r) ε u) :
    ∃ (χ : G →* Circle) (c : ℂ), ‖c‖ = 1 ∧ ∀ x, u (0,x) = c * axis e r χ (0,x) := by
  obtain ⟨χ,hχ⟩ := left_character hr he hs hu
  obtain ⟨j,hj⟩ := letter_surj e hr 1
  let c := scaled u (0,j)
  have hc (x : Fin (r*n)) : scaled u (0,x) = c * (χ (letter e x) : ℂ) := by
    have hx : u (0,x) = u (0,move e r (letter e x) j) :=
      first_fiber hu.2 (by rw [move_letter,hj,mul_one])
    unfold c scaled
    rw [hx,hχ]
    ring
  have hn := order_pos e hr
  refine ⟨χ,c,?_,?_⟩
  · have hh := hu.1.1.scaled_square 0
    simp only [hc,norm_mul,Circle.norm_coe,mul_one,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hh
    have hne : (↑(r*n : ℕ) : ℝ) ≠ 0 := by positivity
    have hsq : ‖c‖^2 = 1 := mul_left_cancel₀ hne (hh.trans (mul_one _).symm)
    nlinarith [norm_nonneg c]
  · intro x
    rw [first,← mul_div_assoc,eq_div_iff (sqrt_complex_ne hn),mul_comm]
    exact hc x

/-- Only one overlap is needed to invoke uniqueness for the perturbed array. -/
theorem first_overlap (hr : 0 < r) (he : 0 ≤ ε) (hs : ε ≤ 1/10000)
    (hu : Peak (flat (table e) r) ε u) :
    ∃ χ : G →* Circle, ∀ z, ‖overlap u z 0‖ = ‖overlap (axis e r χ) z 0‖ := by
  obtain ⟨χ,c,hc,h⟩ := first_block hr he hs hu
  refine ⟨χ,fun z => ?_⟩
  have hh : overlap u z 0 = conj c * overlap (axis e r χ) z 0 := by
    simp only [overlap,h,map_mul,mul_assoc,mul_sum]
  rw [hh,norm_mul,Complex.norm_conj,hc,one_mul]

end

end LatinPlexes.Characters
