module

public import ArrayPermanents.Extrema.Classes
public import ArrayPermanents.Extrema.Loss
public import ArrayPermanents.Extrema.Attainment
public import ArrayPermanents.Extrema.Examples

@[expose] public section

/-! Asymptotic maxima and eventual rigidity of every nonexceptional maximizer. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {ε δ D C : ℝ} {E : Finset (Coord d n)} {m B : ℕ}

theorem upper (hd : 3 ≤ d) (hs : StationaryFormula d) : Upper d := by
  intro ε he
  let η := min (ε/40) (1/10000)
  have hη : 0 < η := by unfold η; positivity
  have hh : 40*η ≤ ε := by linarith [show η ≤ ε/40 from min_le_left _ _]
  obtain ⟨N,hN,h⟩ := regime hd hs η hη (min_le_right _ _)
  refine ⟨N,hN,?_⟩
  intro n hn w hw
  by_cases hl : Large w (10*η)
  · obtain ⟨G,_,_,a,E,m,D,hu⟩ := h n hn w hw hl
    linarith [hu.target_bound]
  unfold Large at hl
  by_cases hex : exceptional d n
  · rw [target_double hex]
    split at hl
    · linarith [leading_two_lower d]
    rename_i h3
    rw [leading_two,if_neg h3]
    linarith
  rw [target_simple hex]
  split at hl <;> linarith [leading_one_lower d]

theorem exact_of_lower (hd : 3 ≤ d) (hs : StationaryFormula d) (ht : TwoCells d)
    (hl : Lower d) : ExactReduction d := by
  obtain ⟨δ,hδ,N,hN,h⟩ := strict_loss (by omega) ht
  let ε := min (δ/41) (1/10000)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/10000 := min_le_right _ _
  have hh : 41*ε ≤ δ := by linarith [show ε ≤ δ/41 from min_le_left _ _]
  obtain ⟨M,hM,hu⟩ := regime hd hs ε he he'
  obtain ⟨K,hK,hl'⟩ := hl ε he
  refine ⟨N+M+K,by omega,?_⟩
  intro n hn hex w hw
  obtain ⟨v,hv,hv'⟩ := hl' n (by omega)
  rw [target_simple hex] at hv'
  have hv := hv'.trans (hw.2 v hv)
  obtain ⟨G,_,_,a,E,m,D,hreg⟩ := hu n (by omega) w hw.1 (simple_large he' hv)
  have hm := hreg.simple_near hv
  subst m
  obtain ⟨b,hb,hbal,hc⟩ := hreg.toControl.repair hreg.cases (hreg.near hv)
  have hw' : 1/4 ≤ value w := by linarith [leading_one_lower d]
  rw [h n (by omega) w hw hw' G b hb hbal (hc.trans hh)]
  exact additive_of_balance hb hbal

theorem maximum_limit (hd : 3 ≤ d) (hs : StationaryFormula d) : MaximumLimit d :=
  maximum_of_bounds (attained (by omega))
    (lower (by omega) hs (half_construction (by omega) hs)) (upper hd hs)

theorem exact_reduction (hd : 3 ≤ d) (hs : StationaryFormula d) (ht : TwoCells d) :
    ExactReduction d :=
  exact_of_lower hd hs ht (lower (by omega) hs (half_construction (by omega) hs))

theorem conclusions (hd : 3 ≤ d) (hs : StationaryFormula d) (ht : TwoCells d) :
    Conclusions d :=
  ⟨half_construction (by omega) hs,maximum_limit hd hs,exact_reduction hd hs ht⟩

end

end ArrayPermanents.Extrema
