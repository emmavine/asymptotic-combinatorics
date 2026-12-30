module

public import SteinerMaxima.Profiles.Model

@[expose] public section

/-! A separated family of at least n minus one imposed character directions. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d p r k : ℕ} {o : Bool} {x : Fin n → Fin r → ZMod p}
  {χ ψ : Dual p r} {s : Fin n → ℂ} {t ε : ℝ} {E : System n}

theorem axis_apart [NeZero p] (hn : 16 ≤ n) (hx : Coordinates o x)
    (hχ : χ ≠ 0) (hψ : ψ ≠ 0) (hne : χ ≠ ψ) :
    ‖herm (axis x o χ) (axis x o ψ)‖ ≤ 1/2 :=
  vector_apart (by omega) (offset_tiny hn o) (raw_sum hx (by omega) hχ)
    (raw_sum hx (by omega) hψ) (raw_cross hx (by omega) hne)

theorem axis_inj [NeZero p] (hf : Family d p r n o) (hn : 16 ≤ n) (hx : Coordinates o x)
    (hε : 6 ≤ ε*(n:ℝ)) : Set.InjOn (axis x o) ↑(univ.erase (0 : Dual p r)) := by
  intro χ hχ ψ hψ he
  by_contra hne
  have ha := axis_apart hn hx (mem_erase.mp hχ).1 (mem_erase.mp hψ).1 hne
  have hp := (model_peak hf hn hx (mem_erase.mp hψ).1 hε).1
  rw [he,herm_self,hp.unit,Complex.ofReal_one,norm_one] at ha
  norm_num at ha

theorem axis_net [NeZero p] (hf : Family d p r n o) (hn : 16 ≤ n) (hx : Coordinates o x)
    (hε : 6 ≤ ε*(n:ℝ)) :
    Net (completion d (blocks d x)) ε ((univ.erase (0 : Dual p r)).image (axis x o)) := by
  constructor
  · intro v hv
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hv
    exact (model_peak hf hn hx (mem_erase.mp hχ).1 hε).1
  · intro u hu v hv hne
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hu
    obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp hv
    exact axis_apart hn hx (mem_erase.mp hχ).1 (mem_erase.mp hψ).1
      (fun he => hne (congrArg (axis x o) he))
  · intro v hv
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hv
    rw [center_herm,axis,vector_linear (raw_sum hx (by omega) (mem_erase.mp hχ).1),norm_zero]
    norm_num

theorem aligned : Aligned := by
  intro e he
  obtain ⟨A,hA⟩ := wide he 6
  refine ⟨A+16,?_⟩
  intro m h b q l c hf F hF
  obtain ⟨y,hy,rfl⟩ := hF
  have hq := SteinerMaxima.Geometry.nonzero_prime hf
  have hn : 16 ≤ m := by omega
  have hw := hA m (by omega)
  refine ⟨_,axis_net hf hn hy hw,?_,?_⟩
  · rw [card_image_of_injOn (axis_inj hf hn hy hw)]
    exact dual_count hf
  · intro v hv H hH j hj
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hv
    exact model_score hf hn hy (mem_erase.mp hχ).1 hH hj

end

end SteinerMaxima.Profiles
