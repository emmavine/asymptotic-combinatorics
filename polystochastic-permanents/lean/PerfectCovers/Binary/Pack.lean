module

public import PerfectCovers.Binary.Means

@[expose] public section

/-! One stationary class per character and a bound on all unselected classes. -/

namespace PerfectCovers.Binary

open NearTransversals Finset
open scoped Classical

noncomputable section

open Geometry

theorem character_pack : CharacterPack := by
  intro n hn q ho a S ε hε he hd B hb
  let _ : NeZero q := ⟨by obtain ⟨k,hk⟩ := ho; omega⟩
  let f (χ : AddChar (Layer q) ℂ) := Groups.direction (Groups.phase a a a χ)
  have st (χ : AddChar (Layer q) ℂ) :
      Stationary (graph (square a S)) (f χ) (eigen n S.card χ) :=
    stationary_character a S χ hn ho hε he hd
  have rep (χ : AddChar (Layer q) ℂ) :=
    hb.complete (f χ) (peak_of_stationary hn (st χ) (eigen_bounds hε he hd χ).2.2) trivial
  choose r hr hr' using rep
  have hi : Function.Injective r := by
    intro χ ψ hχ
    have h := hr' χ
    rw [hχ] at h
    exact Groups.phase_distinct a a a hn (h.symm.trans (hr' ψ))
  refine ⟨univ.image r,image_subset_iff.mpr (fun χ _ => hr χ),?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,AddChar.card_eq,← Fintype.card_congr a,
      Fintype.card_fin]
  · rw [stationarySum,sum_image hi.injOn,← sum_terms a S.card]
    refine sum_congr rfl ?_
    intro χ hχ
    rw [(hr' χ).form_eq,(hr' χ).Z_eq,stationary_value hn (st χ)]
    exact congrArg (fun z => (eigen n S.card χ : ℂ)^n * z) (phase_test hn ho a χ)

theorem sum_bound (hc : CharacterPack) : SumBound := by
  intro n hn q ho a S ε hε he hd B hb hsize
  obtain ⟨D,hD,hcard,hs⟩ := hc n hn q ho a S ε hε he hd B hb
  let w := graph (square a S)
  let f (u : Point n) := (‖form w u‖ : ℂ)^n * Z u
  have hf (u : Point n) (h : u ∈ B) : ‖f u‖ ≤ 1 := by
    have hp := (hb.good u h).1
    unfold f
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hp.2.2.2.1) (norm_nonneg _) (Z_le hp.1.1)
  rw [← hs]
  change ‖∑ u ∈ B, f u - ∑ u ∈ D, f u‖ ≤ _
  rw [← sum_sdiff hD,add_sub_cancel_right]
  calc
    _ ≤ ∑ u ∈ B \ D, ‖f u‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ B \ D, (1:ℝ) :=
      sum_le_sum fun u h => hf u (mem_sdiff.mp h).1
    _ = (B.card:ℝ) - n := by
      rw [sum_const,card_sdiff_of_subset hD,nsmul_eq_mul,mul_one,Nat.cast_sub (card_le_card hD),
        hcard]
    _ ≤ _ := by linarith

end

end PerfectCovers.Binary
