module

public import PerfectCovers.Groups.Algebra
public import PerfectCovers.Groups.Stationary
public import PerfectCovers.Directions.Phases
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

/-! Character directions, their phases, and their distinct stationary classes. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

open Geometry
open scoped ComplexConjugate

variable {n : ℕ} {G : Type} [AddCommGroup G] {A : Square n}

theorem product_character {ι : Type*} (χ : AddChar G ℂ) (f : ι → G) (s : Finset ι) :
    ∏ i ∈ s, χ (f i) = χ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,χ.map_add_eq_mul,ih]

variable (a b c : Fin n ≃ G)

def labels : Fin 3 → Fin n → G := ![a,b,fun k => -c k]

def phase (χ : AddChar G ℂ) : Point n := fun p => χ (labels a b c p.1 p.2)

theorem label_sum (hs : ∑ i, a i = 0) (i : Fin 3) : ∑ x, labels a b c i x = 0 := by
  fin_cases i
  · exact hs
  · exact (same_sum b a).trans hs
  · change ∑ x, -c x = 0
    rw [sum_neg_distrib,same_sum c a,hs,neg_zero]

theorem phase_norm [Finite G] (χ : AddChar G ℂ) (p : Coord n) : ‖phase a b c χ p‖ = 1 :=
  χ.norm_apply _

theorem phase_support (h : ∀ i j, c (A i j) = a i + b j) (χ : AddChar G ℂ)
    (t : Box n) (ht : raw (graph A) t ≠ 0) : boxProd (phase a b c χ) t = 1 := by
  have he : A (t 0) (t 1) = t 2 := by
    by_contra hn
    simp [raw,graph,hn] at ht
  rw [boxProd,Fin.prod_univ_three]
  change χ (a (t 0)) * χ (b (t 1)) * χ (-c (t 2)) = 1
  rw [← χ.map_add_eq_mul,← χ.map_add_eq_mul,← he,h,add_neg_cancel,χ.map_zero_eq_one]

theorem phase_test (hn : 0 < n) (hs : ∑ i, a i = 0) (χ : AddChar G ℂ) :
    Z (direction (phase a b c χ)) = 1 := by
  change conj (∏ i, ∏ x, scaled (direction (phase a b c χ)) (i,x)) = 1
  rw [scale_direction hn]
  have he (i : Fin 3) : ∏ x, phase a b c χ (i,x) = 1 := by
    change ∏ x, χ (labels a b c i x) = 1
    rw [product_character,label_sum a b c hs,χ.map_zero_eq_one]
  simp [he]

theorem phase_distinct (hn : 0 < n) {χ ψ : AddChar G ℂ}
    (h : Equivalent (direction (phase a b c χ)) (direction (phase a b c ψ))) :
    χ = ψ := by
  obtain ⟨u,_,_,hu⟩ := h
  have he (x : G) : ψ x = u 0 * χ x := by
    have hx := hu 0 (a.symm x)
    change ψ (a (a.symm x)) / (Real.sqrt n : ℂ) =
      u 0 * (χ (a (a.symm x)) / (Real.sqrt n : ℂ)) at hx
    rw [a.apply_symm_apply] at hx
    field_simp [sqrt_complex_ne hn] at hx
    exact hx
  have h0 := he 0
  rw [ψ.map_zero_eq_one,χ.map_zero_eq_one,mul_one] at h0
  exact DFunLike.ext _ _ fun x => by rw [he x,← h0,one_mul]

theorem character_contribution : CharacterContribution := by
  intro n hn A hA ε hε B hB
  have hw := graph_polystochastic hA.latin
  obtain ⟨H,hH,a,b,c,hc,hs⟩ := hA
  let _ : AddCommGroup H := hH
  let _ := Fintype.ofEquiv (Fin n) a
  let f (χ : AddChar H ℂ) := direction (phase a b c χ)
  have st (χ : AddChar H ℂ) : Stationary (graph A) (f χ) 1 :=
    stationary_direction hn hw (phase_norm a b c χ) (phase_support a b c hc χ)
  have rep (χ : AddChar H ℂ) :=
    hB.complete (f χ) (peak_of_stationary hn (st χ) (by linarith)) trivial
  choose r hr he using rep
  have hi : Function.Injective r := by
    intro χ ψ heq
    have h := he χ
    rw [heq] at h
    exact phase_distinct a b c hn (h.symm.trans (he ψ))
  refine ⟨univ.image r,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun χ _ => hr χ
  · rw [card_image_of_injective _ hi,card_univ,AddChar.card_eq,← Fintype.card_congr a,
      Fintype.card_fin]
  · intro u hu
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hu
    rw [(he χ).form_eq,(he χ).Z_eq]
    exact ⟨value_one hn (st χ),phase_test a b c hn hs χ⟩

end

end PerfectCovers.Groups
