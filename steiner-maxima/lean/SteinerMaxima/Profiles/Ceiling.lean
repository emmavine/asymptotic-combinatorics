module

public import SteinerMaxima.Profiles.FirstCost
public import SteinerMaxima.Profiles.Penalties

@[expose] public section

/-! Almost attaining the normalized upper bound forces small phase error. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions SteinerMatchings.Saturation
open SteinerMatchings.Signs (av av_mono av_mul av_add av_const av_sub)
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {E : System n} {v u : Vec (Fin n)} {w : Table d n} {ε ξ δ γ τ : ℝ}

theorem power_estimate (h : Range d n) (hE : IsDesign d E)
    (hv : Peak (completion d E) (1/4) v) (hl : Laws.linear v = 0)
    (hk : d*k = n) (hg : 0 < γ) (hu : γ ≤ 1/2) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hb : 1000/(n:ℝ) ≤ γ) (hb' : 1000/(n:ℝ) ≤ τ) :
    let T := Real.exp (beta d) * value (completion d E) v ^ k
    T ≤ 1+τ ∧ T ≤ 1+γ ∧ (1-γ ≤ T → loss (Laws.genuine d E) v ≤ 8*d*γ) := by
  have he := first_cost h hE hv hl
  have hx : pairCount d = d * beta d := pairs_eq h.dim h.upper
  have hq := Design.genuine_law (by have := h.dim; omega) h.dn hE
  have hk' : (d:ℝ)*k = n := by exact_mod_cast hk
  let b := value (completion d E) v
  have hn : 0 ≤ b := by unfold b; linarith [hv.high]
  apply penalty_bounds h.dim hb hb' hg hu ht ht' (loss_nonneg hq v) _ (power_le_exp hn d k)
  unfold b
  rw [hx] at he
  linear_combination he + (value (completion d E) v-1)*hk'

theorem score_bound (h : Range d n) (hE : IsDesign d E)
    (hv : Peak (completion d E) (1/4) v) (hl : Laws.linear v = 0)
    (hk : d*k = n) (hm : Margin d (min δ (1/100)) γ) (hδ : 0 < δ)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hb : 1000/(n:ℝ) ≤ γ) (hb' : 1000/(n:ℝ) ≤ τ) :
    score (completion d E) ∅ k v ≤ 1+τ ∧
    (1-γ ≤ score (completion d E) ∅ k v → Useful d E δ v) := by
  obtain ⟨hu,hg,hL⟩ := power_estimate h hE hv hl hk hm.pos (by linarith [hm.small]) ht ht' hb hb'
  let T := Real.exp (beta d)*value (completion d E) v ^ k
  have hT : 0 ≤ T := mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith [hv.high]) _)
  have he : score (completion d E) ∅ k v ≤ T*modulusProduct v := by
    rw [score_eq,compl_empty]
    apply mul_le_mul_of_nonneg_left _ hT
    exact (Complex.re_le_norm _).trans_eq (by simp [modulusProduct,Directions.amplitude,norm_prod])
  have hs : score (completion d E) ∅ k v ≤ T :=
    he.trans (mul_le_of_le_one_right hT (modulus_le hv.unit))
  refine ⟨hs.trans hu,?_⟩
  intro hr
  have hz := SteinerMatchings.Saturation.factor_lower hm.pos.le hT hg (modulus_nonneg v)
    (modulus_le hv.unit) le_rfl (by rw [mul_one]; exact hr.trans he)
  obtain ⟨hd,ha⟩ := near_amplitude hv.unit hm (by positivity) hz
  have hq := Design.genuine_law (by have := h.dim; omega) h.dn hE
  have hc := phase_cost hm hq (short_mass h hE) ha (hL (hr.trans hs))
  refine ⟨fun i => (hd i).trans (min_le_right _ _),?_⟩
  rw [le_div_iff₀ h.npos,mul_comm]
  exact hc.trans (min_le_left _ _)

theorem ceiling : Ceiling := by
  intro z hz
  obtain ⟨g,hg,hg',hg''⟩ := Profiles.choose_margin (by positivity : 0 < min z (1/100))
  refine ⟨g,hg,by linarith,?_⟩
  intro t ht
  obtain ⟨A,hA⟩ := wide hg 1000
  obtain ⟨B,hB⟩ := wide (by positivity : 0 < min t 1) 1000
  refine ⟨A+B+16,?_⟩
  intro m h b hd hu hk F hF e he S hS y hy
  have hs : Range b m := ⟨hd,hu,by omega⟩
  have hv := hS.good y hy
  have hl := hv.zero_mean (Design.completion_balanced hs.dn hF) hs.order hd
    (by linarith) (hS.away y hy)
  have hh := score_bound hs hF (hv.loosen (by linarith)) hl (Nat.mul_div_cancel' hk)
    (hg'' b hd hu) hz (by positivity : 0 < min t 1) (min_le_right _ _)
    ((div_le_iff₀ hs.npos).mpr (hA m (by omega))) ((div_le_iff₀ hs.npos).mpr (hB m (by omega)))
  exact ⟨hh.1.trans (by linarith [min_le_left t (1:ℝ)]),hh.2⟩

end

end SteinerMaxima.Profiles
