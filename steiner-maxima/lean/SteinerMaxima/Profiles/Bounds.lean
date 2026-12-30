module

public import SteinerMaxima.Profiles.Expansion
public import SteinerMaxima.Profiles.Accounting
public import SteinerMaxima.Profiles.Uniform
public import SteinerMaxima.Geometry.Designs

@[expose] public section

/-! Upper estimates for arbitrary systems and the lower estimate from the seed. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {d n p r k : ℕ} {o : Bool} {E G : System n} {v u : Vec (Fin n)} {ε ξ δ γ τ : ℝ}

theorem removed (h : Expansion) : Removed := by
  obtain ⟨e,he,he',A,hA⟩ := h 1 (by norm_num) le_rfl
  refine ⟨A+16,?_⟩
  intro m hm b q l c hf F hF H hH
  have hs := sizes hf (by omega)
  obtain ⟨S,_,hS,hc,hr⟩ := hA m (by omega) b hs.lower hs.upper F hF _ (empty_net _ _)
  have h8 : H.card ≤ 8 := by have := hs.upper; omega
  have hh := hr H h8 (m/b-2) (by rw [hH,hs.second])
  have hw := Design.completion_balanced hs.range hF
  have hu := sum_bounds (S := S) (fun v hv => (abs_le.mp
    (uniform_score hs.lower hs.upper (by omega) hw (hS.good _ hv) he' h8 (m/b-2))).2)
  linarith [(abs_le.mp hh).2,Nat.cast_nonneg (α := ℝ) m]

theorem lower (h : Expansion) (ha : Aligned) : Lower := by
  intro z hz
  let t := min 1 (z/2000)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have ht'' : t ≤ z/2000 := min_le_right _ _
  obtain ⟨e,he,he',A,hA⟩ := h t ht ht'
  obtain ⟨B,hB⟩ := ha e he
  obtain ⟨C,hC⟩ := wide ht 830
  refine ⟨A+B+C+100,?_⟩
  intro m hm b q l c hf F hF H hH j hj
  have hs := sizes hf (by omega)
  have hD := SteinerMaxima.Geometry.designs hf hF
  obtain ⟨U,hU,hu,hf'⟩ := hB m (by omega) b q l c hf F hF
  obtain ⟨S,hsub,hS,hc,hr⟩ := hA m (by omega) b hs.lower hs.upper F hD U hU
  have h8 : H.card ≤ 8 := by
    rcases hH with rfl|hH
    · simp
    rw [hD.1 _ hH]
    have := hs.upper
    omega
  have hh := hr H h8 j hj
  have hw := Design.completion_balanced hs.range hD
  have hb (v) (hv : v ∈ S) :=
    uniform_score hs.lower hs.upper (by omega) hw (hS.good _ hv) he' h8 j
  have hl := seeded (by omega) hsub hu hc (fun v hv => hf' v hv H hH j hj) hb
  linarith [(abs_le.mp hh).1,hC m (by omega),
    mul_le_mul_of_nonneg_right ht'' (Nat.cast_nonneg m),mul_nonneg ht.le (Nat.cast_nonneg m)]

theorem upper (h : Expansion) (hu : Ceiling) : Upper := by
  intro z hz
  let t := min 1 (z/10)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have ht'' : t ≤ z/10 := min_le_right _ _
  obtain ⟨e,he,he',A,hA⟩ := h t ht ht'
  obtain ⟨_,_,_,hc⟩ := hu 1 (by norm_num)
  obtain ⟨B,hB⟩ := hc t ht
  refine ⟨A+B+16,?_⟩
  intro m hm b q l c hf F hF
  have hs := sizes hf (by omega)
  obtain ⟨S,_,hS,hcard,hr⟩ := hA m (by omega) b hs.lower hs.upper F hF _ (empty_net _ _)
  have hv := hB m (by omega) b hs.lower hs.upper hs.divides F hF e he' S hS
  have hh := hr ∅ (by simp) (m/b) (by rw [card_empty,add_zero,hs.full])
  have ha := sum_bounds (S := S) fun v hmem => (hv v hmem).1
  have hn := Nat.cast_nonneg (α := ℝ) m
  have hb := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1+t)
  linarith [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right ht'' hn,
    mul_le_mul_of_nonneg_right (by nlinarith : t^2 ≤ t) hn,mul_nonneg ht.le hn]

end

end SteinerMaxima.Profiles
