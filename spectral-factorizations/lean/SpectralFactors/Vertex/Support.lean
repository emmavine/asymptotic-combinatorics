module

public import SpectralFactors.Vertex.Score

@[expose] public section

/-! The boundary test reads a vertex set and its immediate neighborhood. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Sample

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G H : Edges V} {U T S e : Finset V} {x y : V} {B D a p q h k : ℝ}
variable (R : Sample P V)

/-- It suffices to read the points of T and all their neighbors. -/
lemma score_dep (hg : Simple G) (T Y : Finset V) (h : ℝ)
    (hy : T ⊆ Y) (hz : ∀ x ∈ T, nbr G x ⊆ Y) :
    P.DependsOn (R.score G T h) (R.uses Y) := by
  have he (e) (he : e ∈ cut G T) : e ⊆ Y := by
    obtain ⟨he,hc⟩ := mem_cut.mp he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ T).card by omega)
    obtain ⟨hx,ht⟩ := mem_inter.mp hx
    obtain ⟨y,_,rfl⟩ := hg.ends he hx
    exact link_subset.mpr ⟨hy ht,hz x ht (mem_nbr.mpr he)⟩
  have hd := Blocks.count_dep (P:=P) (cut G T) R.uses R.survives fun e _ => R.survival_dep e
  have hsub : (cut G T).biUnion R.uses ⊆ R.uses Y := by
    intro i hi
    obtain ⟨e,he',hi⟩ := mem_biUnion.mp hi
    exact image_subset_image (he e he') hi
  intro ω η eq
  have hw : R.wall G T ω = R.wall G T η := Blocks.mono hd hsub _ _ eq
  have ht := Blocks.mono (R.sel_dep T) (image_subset_image hy) ω η eq
  unfold score
  rw [hw,ht]

lemma score_sq (hu : Carried G U) (hg : Simple G) (ht : T ⊆ U)
    (hb : ∀ i, ((R.bag U i).card : ℝ) ≤ B) (hB : 0 ≤ B)
    (hd : ∀ x, (deg G x : ℝ) ≤ D) (hh : 0 ≤ h) (hhD : 32*h ≤ D) :
    (∑ i, R.effect G T h i ^ 2) ≤ 6 * B * D^2 * T.card := by
  have hD : 0 ≤ D := by linarith
  refine (Average.squares (R.effect_nonneg G T hh) (R.effect_upper hu ht hb hd hh hhD)
    (by positivity) (R.effect_total hg T hd hhD)).trans_eq ?_
  ring

lemma one_test (hg : Simple G) (hu : Carried G U)
    (hb : ∀ i, ((R.bag U i).card : ℝ) ≤ B) (hB : 0 ≤ B)
    (hp : 0 ≤ p) (hlo : ∀ x ∈ U, p ≤ R.density x ∧ R.density x ≤ q)
    (hd : ∀ x, (deg G x : ℝ) ≤ D) (hhD : 32*h ≤ D)
    (hex : Expands G U a) (hc : 2*B ≤ a) (hh : 0 ≤ h)
    (hhq : 64*h*q ≤ p^2*a) (hs : T ⊆ U) (ht : T.card ≤ (U \ T).card)
    (Y : Finset V) (hy : T ⊆ Y) (hz : ∀ x ∈ T, nbr G x ⊆ Y)
    {t u : ℝ} (ht1 : 1 ≤ t) (hpay : 2*r*(R.uses Y).card ≤ t) (hu' : 0 < u)
    (hvar : 2*t*(6*B*D^2*T.card) ≤ u^2) :
    Cert P r (fun i => if i ∈ R.uses Y then exp (-t) else 0)
      (fun ω => 32*h*(R.sel T ω).card ≤ R.wall G T ω + u) := by
  have hsq := R.score_sq hu hg hs hb hB hd hh hhD
  have hmean := R.score_mean hg hu hb hp hlo hex hc hh hhq hs ht
  apply (Cert.bounded (R.score_dep hg T Y h hy hz) (R.score_bd G T hh) hu' ht1 hpay
    ((mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 2*t)).trans hvar)).imp
  intro ω hw
  have hlow := (abs_le.mp hw).1
  unfold score at hlow hmean
  linarith only [hlow,hmean]

end Sample

end

end SpectralFactors
