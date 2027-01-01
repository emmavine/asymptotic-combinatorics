module

public import PlexMaximum.Statement
public import LatinPlexes.Stationary.Conclusion

@[expose] public section

/-! The character phases depend on the sum condition in the abelianization. -/

namespace PlexMaximum.Groups

open NearTransversals PerfectCovers Finset
open LatinPlexes (table Supported copies)
open LatinPlexes.Characters
open scoped Classical ComplexConjugate

noncomputable section

variable {G : Type} [Group G] [Fintype G] {n r : ℕ} {e : G ≃ Fin n} {T : Array3 (r*n)}
    {A : Finset (Point (r*n))} {p : Parameters}

/-- A linear character factors through the quotient, including when the index is odd. -/
theorem character_product (hc : GroupCondition r G) (χ : G →* Circle) :
    (∏ g : G, χ g)^r = 1 := by
  let ψ : Group.Abelianization G →* Circle := Group.Abelianization.lift χ
  have hh := congrArg ψ (show (∏ g : G, Group.Abelianization.of g)^r = 1 from hc)
  rw [map_pow,map_prod,map_one] at hh
  exact hh

theorem product_copies (e : G ≃ Fin n) (hc : GroupCondition r G) (χ : G →* Circle) :
    (∏ x : Fin (r*n), (χ (letter e x) : ℂ)) = 1 := by
  rw [← Equiv.prod_comp (copies n r),Fintype.prod_prod_type]
  have hi (i : Fin r) :
      (∏ j : Fin n, (χ (letter e (copies n r (i,j))) : ℂ)) = ∏ g : G, (χ g : ℂ) := by
    rw [← Equiv.prod_comp e]
    simp only [letter_copy]
  simp only [hi,prod_const,card_univ,Fintype.card_fin]
  change (∏ g : G, Circle.coeHom (χ g))^r = 1
  rw [← map_prod,← map_pow,character_product hc χ,map_one]

theorem phase_test (e : G ≃ Fin n) (hr : 0 < r) (hc : GroupCondition r G) (χ : G →* Circle) :
    Z (axis e r χ) = 1 := by
  have hp := product_copies e hc χ
  have hi (i : Fin 3) : (∏ x, phase e r χ (i,x)) = 1 := by
    fin_cases i
    · exact hp
    · exact hp
    · change (∏ x : Fin (r*n), (χ (letter e x) : ℂ)⁻¹) = 1
      rw [prod_inv_distrib,hp,inv_one]
  change conj (∏ i, ∏ x, scaled (PerfectCovers.Groups.direction (phase e r χ)) (i,x)) = 1
  rw [PerfectCovers.Groups.scale_direction (order_pos e hr)]
  simp [hi]

/-- Every stationary class contributes one full unit. -/
theorem total (hr : 0 < r) (hc : GroupCondition r G) (ht : Polystochastic T)
    (hs : Supported (table e) r T) (hA : Representatives T p.ε AllBlocks A) :
    stationarySum T A = (A.card : ℂ) := by
  have hn := order_pos e hr
  unfold stationarySum
  calc
    _ = ∑ _u ∈ A, (1:ℂ) := by
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨χ,hχ⟩ := LatinPlexes.StationaryResults.classify (p := p) hr ht hs (hA.good u hu).1
      rw [← hχ.form_eq T,← hχ.Z_eq,PerfectCovers.Groups.value_one hn (stationary hr ht hs χ),
        phase_test e hr hc χ,Complex.ofReal_one,one_pow,mul_one]
    _ = _ := by simp

end

end PlexMaximum.Groups
