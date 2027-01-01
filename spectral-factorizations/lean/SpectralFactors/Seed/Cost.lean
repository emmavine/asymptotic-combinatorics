module

public import SpectralFactors.Seed.Region

@[expose] public section

/-! Charging the extra vertices in a region to a cheap covering set. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Seed

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}
variable [Fintype V] {A K P : Finset V} {m : V → ℝ} {k h : ℝ}

/-- A small set simultaneously covering neighborhoods and respecting a given cost. -/
def Cover (G : Edges V) (U : Finset V) (m : V → ℝ) (k : ℝ) : Prop :=
  ∀ S ⊆ U, (∀ x ∈ S, m x ≤ 3 * (nbr G x ∩ S).card) →
    ∀ w : V → ℝ, (∀ x ∈ S, 0 ≤ w x) →
    ∃ P ⊆ S, S ⊆ region G U m k P ∧ k * (∑ x ∈ P, w x) ≤ ∑ x ∈ S, w x

def DegreeControl (G : Edges V) (U A : Finset V) (m : V → ℝ) : Prop :=
  ∀ x ∈ U, 3 * m x / 4 ≤ (nbr G x ∩ A).card ∧
    ((nbr G x ∩ A).card : ℝ) ≤ 5 * m x / 4

def Pass (G : Edges V) (U A : Finset V) (m : V → ℝ) (k h : ℝ) (P : Finset V) : Prop :=
  let K := region G U m k P
  32 * h * (side U K ∩ A).card ≤ (cut (induced G A) (K ∩ A)).card + 2*h*k*P.card

lemma internal (hg : Simple G) (ha : A ⊆ U) (hm : ∀ x ∈ U, 64*h ≤ m x)
    (hd : DegreeControl G U A m) (hs : S ⊆ A)
    (hi : ∀ x ∈ S, (deg (induced G A) x : ℝ) <
      2 * (nbr (induced G A) x ∩ S).card + h)
    (hh : 0 < h) : ∀ x ∈ S, m x ≤ 3 * (nbr G x ∩ S).card := by
  intro x hx
  have he : nbr (induced G A) x ∩ S = nbr G x ∩ S := by
    rw [nbr_induced G (hs hx),inter_assoc,inter_eq_right.mpr hs]
  have hi' := hi x hx
  rw [deg_induced hg (hs hx),he] at hi'
  linarith only [hi',hm x (ha (hs hx)),(hd x (ha (hs hx))).1,hh]

lemma cheap (hg : Simple G) (ha : A ⊆ U) (hs : S ⊆ A)
    (hc : Cover G U m k) (hk : 0 < k) (hh : 0 < h)
    (hi : ∀ x ∈ S, m x ≤ 3 * (nbr G x ∩ S).card)
    (hf : ((cut (induced G A) S).card : ℝ) < h * S.card) :
    ∃ P ⊆ S, S ⊆ region G U m k P ∧
      k * (h * P.card) ≤ 2*h*S.card ∧ k * links G P (A \ S) ≤ 2*h*S.card := by
  let w (x : V) := h + ((nbr G x ∩ (A \ S)).card : ℝ)
  obtain ⟨P,hp,ht,hw⟩ := hc S (hs.trans ha) hi w (fun x _ => by unfold w; positivity)
  have he (T : Finset V) : (∑ x ∈ T, w x) = h * T.card + links G T (A \ S) := by
    unfold w links
    rw [sum_add_distrib, sum_const,nsmul_eq_mul,mul_comm]
  rw [he,he,links_cut hg hs,mul_add] at hw
  have h₁ := mul_nonneg hk.le (links_nonneg G P (A \ S))
  have h₂ : 0 ≤ k * (h * P.card) := by positivity
  exact ⟨P,hp,ht,by linarith,by linarith⟩

lemma new_vertices (hk : 0 < k)
    (hm : ∀ x ∈ U, 64*h ≤ m x) (hd : DegreeControl G U A m)
    (hv : k * links G P (A \ S) ≤ 2*h*S.card)
    (hg : Simple G) (hT : T = (region G U m k P ∩ A) \ S) :
    64*h*T.card ≤ 12*h*S.card ∧
    (∑ x ∈ T, (deg (induced G A) x : ℝ)) ≤ 15*h*S.card := by
  have ht : T ⊆ region G U m k P := by rw [hT]; exact sdiff_subset.trans inter_subset_left
  have ha : T ⊆ A \ S := by rw [hT]; exact sdiff_subset_sdiff inter_subset_right (Subset.refl _)
  have hu := ht.trans region_sub
  have hsum : (∑ x ∈ T, m x) ≤ 12*h*S.card := by
    have hl := mul_le_mul_of_nonneg_left (links_mono G P ha) hk.le
    linarith only [hl,hv,region_sum ht]
  constructor
  · have hl := sum_le_sum (s := T) (fun x hx => hm x (hu hx))
    rw [sum_const,nsmul_eq_mul,mul_comm] at hl
    exact hl.trans hsum
  · have hl : (∑ x ∈ T, (deg (induced G A) x : ℝ)) ≤
        ∑ x ∈ T, (5/4:ℝ) * m x := by
      apply sum_le_sum
      intro x hx
      rw [deg_induced hg ((mem_sdiff.mp (ha hx)).1)]
      linarith only [(hd x (hu hx)).2]
    rw [← mul_sum] at hl
    linarith only [hl,hsum]

end Seed

end

end SpectralFactors
