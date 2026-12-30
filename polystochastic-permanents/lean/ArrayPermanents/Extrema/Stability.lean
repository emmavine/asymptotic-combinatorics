module

public import ArrayPermanents.Extrema.Classes

@[expose] public section

/-! Uniform stability on double fibres in dimension three. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}


variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights 3 n} {a : Labels 3 n G}
  {ε δ D : ℝ} {E : Finset (Coord 3 n)}

theorem density_slope (hn : 0 < n) (hw : Polystochastic w) (h : 1/2 ≤ density w) :
    (density w - 1/2)/4 ≤ Real.exp (-(1:ℝ)/4) - multiplier w := by
  have hh := Real.add_one_le_exp ((-(1:ℝ)/4) - (-density w/2))
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hh
  have hl := (multiplier_range hw (by decide) hn).1
  rw [multiplier,if_pos rfl] at hl ⊢
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]

theorem Study.density (h : Study w a E 2 D δ) (hl : leading 3 2 - δ ≤ value w) :
    ArrayPermanents.density w ≤ 1/2 + 40*δ := by
  have hn := h.size
  have hn' : 0 < n := by omega
  have hm := (multiplier_range h.valid (by decide) hn').1
  have hx := h.bound
  rw [Nat.cast_ofNat] at hx
  have he := mul_le_of_le_one_right (by linarith : 0 ≤ multiplier w / 2) h.atMost
  rw [leading_two,if_pos rfl] at hl
  rcases le_total (1/2) (ArrayPermanents.density w) with hr | hr
  · linarith [density_slope hn' h.valid hr]
  linarith [h.pos]

theorem Study.close (h : Study w a E 2 D δ) (hl : leading 3 2 - δ ≤ value w)
    (he : 81*δ ≤ ε) : CloseToHalf w ε := by
  have hn := h.size
  have hn' : 0 < n := by omega
  obtain ⟨b,hb,_,hc⟩ := h.toControl.repair h.cases (h.near hl)
  refine ⟨G,inferInstance,b,hb,?_,?_⟩
  · have hh := hc.trans (show 41*δ ≤ ε by linarith [h.pos])
    rw [cost,leakage_eq,show 3-2=1 by rfl,pow_one] at hh
    exact (div_le_iff₀ (by positivity)).mp hh
  change halfError w b ≤ ε*(n:ℝ)^2
  rw [← div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  have hh := div_le_self (cost_nonneg h.valid b)
    (by exact_mod_cast (show 1 ≤ n from hn') : (1:ℝ) ≤ n)
  linarith [(half_bounds hn' h.valid hb).1,h.density hl]

theorem close_mono (hc : CloseToHalf w δ) (he : δ ≤ ε) : CloseToHalf w ε := by
  obtain ⟨G,_,a,ha,hl,hr⟩ := hc
  exact ⟨G,inferInstance,a,ha,hl.trans (mul_le_mul_of_nonneg_right he (by positivity)),
    hr.trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem half_stability (hs : StationaryFormula 3) : HalfStability := by
  intro ε he
  obtain ⟨η,hη,M,hM,hr⟩ := reverse_stability hs ε he
  let δ := min η (min (ε/81) (1/10000))
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ η := min_le_left _ _
  have hd₂ : δ ≤ ε/81 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : δ ≤ 1/10000 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N,hN,h⟩ := regime (by decide : 3 ≤ 3) hs δ hd hd₃
  refine ⟨δ,hd,N+M,by omega,?_⟩
  intro n hn hn4 w hw
  refine ⟨?_,fun hc => hr n (by omega) w hw (close_mono hc hd₁)⟩
  intro hx
  have hl : leading 3 2 - δ ≤ value w := by
    rw [leading_two,if_pos rfl]
    linarith [(abs_le.mp hx).1]
  obtain ⟨G,_,_,a,E,m,D,hreg⟩ := h n (by omega) w hw (double_large hd₃ hl)
  have hm := hreg.double_near ⟨by decide,hn4⟩
  subst m
  exact hreg.close hl (by linarith)

end

end ArrayPermanents.Extrema
