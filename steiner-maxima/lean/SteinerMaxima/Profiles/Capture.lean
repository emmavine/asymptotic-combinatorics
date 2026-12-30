module

public import SteinerMaxima.Profiles.Expansion
public import SteinerMaxima.Profiles.Accounting
public import SteinerMaxima.Profiles.Uniform
public import SteinerMaxima.Profiles.Phases

@[expose] public section

/-! A lower count close to the ceiling forces many separated phases. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {d n p r k : ℕ} {o : Bool} {E G : System n} {v u : Vec (Fin n)} {ε ξ δ γ τ : ℝ}

theorem allowance {a : ℝ} (ha : 0 < a) (hg : 0 < γ) (hu : γ ≤ 1) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ n : ℕ,
      (1-a)*(n:ℝ) ≤ (1-5*ξ)*(n:ℝ) - 7*ξ*n/γ := by
  let t := min 1 (a*γ/12)
  have ht : 0 < t := by unfold t; positivity
  have he : t ≤ a*γ/12 := min_le_right _ _
  refine ⟨t,ht,min_le_left _ _,?_⟩
  intro m
  rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ hg]
  have hx : 5*t*γ+7*t ≤ a*γ := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg m)]

theorem capture_of (h : Expansion) (hu : Ceiling) : Capture := by
  intro z hz
  obtain ⟨g,hg,hg',hg''⟩ := hu z hz
  obtain ⟨t,ht,ht',ht''⟩ := allowance hz hg hg'
  obtain ⟨e,he,he',A,hA⟩ := h t ht ht'
  obtain ⟨B,hB⟩ := hg'' t ht
  refine ⟨t,ht,A+B+16,?_⟩
  intro m hm b q l c hf F hF hl
  have hs := sizes hf (by omega)
  obtain ⟨S,_,hS,hcard,hr⟩ := hA m (by omega) b hs.lower hs.upper F hF _ (empty_net _ _)
  have hv := hB m (by omega) b hs.lower hs.upper hs.divides F hF e he' S hS
  have hh := hr ∅ (by simp) (m/b) (by rw [card_empty,add_zero,hs.full])
  let f := score (completion b F) ∅ (m/b)
  let U := S.filter fun v => 1-g ≤ f v
  have hU (v : Vec (Fin m)) (hmem : v ∈ U) : Useful b F z v := by
    obtain ⟨hy,hy'⟩ := mem_filter.mp hmem
    exact (hv v hy).2 hy'
  have hf' : (1-4*t)*(m:ℝ) ≤ ∑ v ∈ S, f v := by
    unfold f
    linarith [(abs_le.mp hh).2]
  have hc : (1-z)*(m:ℝ) ≤ U.card := (ht'' m).trans
    (small_tail ht ht' hg hcard (fun v hmem => (hv v hmem).1) hf')
  exact ⟨_,transfer (by omega) hS (filter_subset _ _) hU hc⟩

end

end SteinerMaxima.Profiles
