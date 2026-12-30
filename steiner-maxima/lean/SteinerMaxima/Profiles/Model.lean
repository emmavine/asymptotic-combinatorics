module

public import SteinerMaxima.Profiles.Boundary
public import SteinerMaxima.Profiles.Rates
public import SteinerMaxima.Profiles.Stationary
public import SteinerMaxima.Geometry.Designs

@[expose] public section

/-! A character-centered direction is a high peak with a positive boundary term. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d p r k : ℕ} {o : Bool} {x : Fin n → Fin r → ZMod p}
  {χ ψ : Dual p r} {s : Fin n → ℂ} {t ε : ℝ} {E : System n}

theorem rate_lower (hd : 3 ≤ d) (hu : d ≤ 4) (hn : 16 ≤ n) (ht : |t| ≤ 1/8) :
    1 - pairs d / n ≤ rate d n (gain t) := by
  have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  interval_cases d
  · have hh : 0 ≤ 1-3/(n:ℝ) := by
      rw [sub_nonneg,div_le_iff₀ hp]
      linarith
    norm_num [pairs,rate,Nat.choose]
    linarith [le_mul_of_one_le_left hh (gain_bounds (by linarith : |t| ≤ 1/4)).1]
  · norm_num [pairs,rate,Nat.choose]
    field_simp
    linarith

def axis (x : Fin n → Fin r → ZMod p) (o : Bool) (χ : Dual p r) : Vec (Fin n) :=
  vector (raw x χ) (offset n o)

theorem model_peak [NeZero p] (hf : Family d p r n o) (hn : 16 ≤ n) (hx : Coordinates o x)
    (hχ : χ ≠ 0) (hε : 6 ≤ ε*(n:ℝ)) :
    Peak (completion d (blocks d x)) ε (axis x o χ) ∧
    value (completion d (blocks d x)) (axis x o χ) = rate d n (gain (offset n o)) := by
  have hm := raw_sum hx (by omega) hχ
  have hh := raw_honest x χ d
  have ht := offset_tiny hn o
  have hs := sizes hf hn
  have he : IsDesign d (blocks d x) := SteinerMaxima.Geometry.designs hf ⟨x,hx,rfl⟩
  have hrate := rate_lower hs.lower hs.upper hn ht
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine peak_of_rate hs.lower hs.range (vector_unit (by omega) (by linarith) hm hh.1)
    (le_trans ?_ hrate) ?_
  · have := (div_le_iff₀ hp).mpr ((pairs_bounds hs.lower hs.upper).2.trans hε)
    linarith
  · intro i
    rw [axis,vector_scaled (by omega)]
    exact (raw_pattern hf x χ).tail hs.range hh he hm (fun h => by rw [h,gain_zero]) i

theorem model_score [NeZero p] (hf : Family d p r n o) (hn : 16 ≤ n) (hx : Coordinates o x)
    (hχ : χ ≠ 0) {H : Finset (Fin n)} (hH : H = ∅ ∨ H ∈ blocks d x) (hk : d*k + H.card = n) :
    1-100/(n:ℝ) ≤ score (completion d (blocks d x)) H k (axis x o χ) := by
  have hh := raw_honest x χ d
  have hm := raw_sum hx (by omega) hχ
  have hs := sizes hf hn
  have hpair : H.card ≤ 4 ∧ ∏ i ∈ H, raw x χ i = 1 := by
    rcases hH with rfl|hH
    · simp
    · exact ⟨(SteinerMaxima.Geometry.block_iff.mp hH).1.le.trans hs.upper, hh.2 H hH⟩
  have hprod : ∏ i ∈ Hᶜ, raw x χ i = 1 := by
    have := prod_mul_prod_compl H (raw x χ)
    rw [hpair.2,one_mul,raw_all hx hf (by omega)] at this
    exact this
  have hb := boundary hn (raw_pattern hf x χ) hm (offset_nonneg _ _) (offset_small _ _)
    hh.1 hpair.1 hprod
  have hp := power_lower hs.lower hs.upper hn (show d*k ≤ n by omega)
    (rate_lower hs.lower hs.upper hn (offset_tiny hn o))
  have hv := (model_peak hf hn hx hχ (by
    rw [one_mul]; exact_mod_cast (show 6 ≤ n by omega) : 6 ≤ 1*(n:ℝ))).2
  rw [score_eq,hv]
  apply le_trans _ (mul_le_mul hp hb (Real.exp_pos _).le ((Real.exp_pos _).le.trans hp))
  rw [← Real.exp_add]
  have hx' := Real.add_one_le_exp (-(72/(n:ℝ)) + -(7/(n:ℝ)))
  simp only [div_eq_mul_inv] at hx' ⊢
  linarith [show 0 ≤ (n:ℝ)⁻¹ by positivity]

end

end SteinerMaxima.Profiles
