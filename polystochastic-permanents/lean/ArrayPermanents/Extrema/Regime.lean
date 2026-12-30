module

public import ArrayPermanents.Extrema.Study

@[expose] public section

/-! Choice of uniform thresholds in the regime of large values. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {ε δ D C : ℝ} {E : Finset (Coord d n)} {m B : ℕ}

theorem study_of_model {p : AddChar G ℂ → Point d n} (hd : 3 ≤ d) (hw : Polystochastic w)
    (hD : 1 ≤ D) (he : 0 < ε) (he' : ε ≤ 1/10000) (hl : Large w (10*ε))
    (h : ModelData w ε D m a p) (s : Sizes n B D ε)
    (hE : E.card ≤ B) (ho : ∀ p ∉ E, rate w a p ≤ 1/200)
    (hc : ∀ χ, ‖weight w (p χ) - Local.term w a E χ‖ ≤ ε) :
    Study w a E m D ε := by
  have hn := s.size
  have hd' : 0 < d := by omega
  have hn' : 0 < n := by omega
  have hq := ratio_upper hd hn' h.cases h.fibres hD s.norm
  have hq' : Fintype.card G/(n:ℝ) ≤ 2 := by
    rcases h.cases with rfl | rfl <;> norm_num at hq <;> linarith
  have ht := (abs_le.mp (law_transfer hd' hn' hw a E p h.formula hc)).2
  have hv : value w ≤ multiplier w * (Fintype.card G/(n:ℝ)) * law w a E + 3*ε := by
    linarith [mul_le_mul_of_nonneg_right hq' he.le]
  have hu := law_le hd (by omega) hw a E
  obtain ⟨hlm,hum⟩ := multiplier_range hw hd' hn'
  have hm : 0 ≤ multiplier w := by linarith
  have hp : 0 ≤ law w a E := by
    by_contra! hneg
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ multiplier w * (Fintype.card G/(n:ℝ))
      by positivity) hneg.le
    unfold Large at hl
    split at hl <;> linarith
  refine ⟨s.control hd hw h.fibres hD he he' hE ho,h.cases,hl,hp,hu,
    density_factor hn' hw h.cases h.fibres h.bad hD he s.slope,?_⟩
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hm) hp
  have hsmall := mul_le_of_le_one_left (mul_nonneg he.le hp) hum
  rw [mul_add,mul_one_div,add_mul] at hh
  linarith [mul_le_of_le_one_right he.le hu]
  
def Regime (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/10000 → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ w : Weights d n, Polystochastic w → Large w (10*ε) →
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (a : Labels d n G)
        (E : Finset (Coord d n)) (m : ℕ) (D : ℝ), Study w a E m D ε

theorem regime (hd : 3 ≤ d) (hs : StationaryFormula d) : Regime d := by
  intro ε he he'
  obtain ⟨D,hD,N₁,h₁,hmodel⟩ :=
    dense_model hd hs (10*ε) (by positivity) (by linarith) ε he (by linarith)
  obtain ⟨ρ,hρ,hlocal⟩ := local_estimate hd D hD ε he
  let r := min ρ (1/200)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨B,hB⟩ := exists_nat_gt (d*D/r)
  obtain ⟨N₂,h₂,ht⟩ := hlocal B
  obtain ⟨N₃,h₃,hsize⟩ := sizes B D he
  refine ⟨N₁+N₂+N₃,by omega,?_⟩
  intro n hn w hw hl
  obtain ⟨G,_,_,a,p,m,h⟩ := hmodel n (by omega) w hw hl
  obtain ⟨E,hE,ho⟩ := choose_stars hd (by omega) hw h.bad hr hB.le
  have hc := ht n (by omega) w hw G a E h.bad hE
    (fun p hp => (ho p hp).trans (min_le_left _ _))
  exact ⟨G,inferInstance,inferInstance,a,E,m,D,
    study_of_model hd hw hD he he' hl h (hsize n (by omega)) hE
      (fun p hp => (ho p hp).trans (min_le_right _ _))
      (fun χ => hc _ χ (h.frame χ) (h.near χ))⟩

end

end ArrayPermanents.Extrema
