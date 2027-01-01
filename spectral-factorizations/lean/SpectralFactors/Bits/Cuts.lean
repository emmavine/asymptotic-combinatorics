module

public import SpectralFactors.Bits.Links

@[expose] public section

/-! Effective cuts on edges inside and across a starting cut. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows

namespace Bits

variable {V I : Type} [Fintype V] {A S T : Finset V} {x y : V} {b : V → Bool}
variable {G H : Edges V} {e : Finset V} {P : FinProd} {B k a : ℕ} {η : ℝ} {p : V → ℝ}

lemma cut_all (G : Edges V) (A : Finset V) :
    cut G A = G ↔ ∀ e ∈ G, (e ∩ A).card = 1 := by
  constructor
  · intro h e he
    exact (mem_cut.mp (show e ∈ cut G A by rw [h]; exact he)).2
  · exact fun h => filter_true_of_mem h

lemma cut_inherit (hc : cut G A = G) (hh : H ⊆ G) : cut H A = H :=
  (cut_all _ _).mpr fun e he => (cut_all _ _).mp hc e (hh he)

lemma cut_twice (G : Edges V) (A : Finset V) : cut (cut G A) A = cut G A :=
  (cut_all _ _).mpr fun _ he => (mem_cut.mp he).2

lemma flipped_internal (hx : x ∈ A ↔ y ∈ A) :
    (Rows.flip A x (b x) = true ↔ Rows.flip A y (b y) ≠ true) ↔ b x ≠ b y := by
  by_cases hh : y ∈ A <;>
    cases h₁ : b x <;> cases h₂ : b y <;> simp [Rows.flip,hx,hh]

lemma flipped_cross (hx : x ∈ A ↔ y ∉ A) :
    (Rows.flip A x (b x) = true ↔ Rows.flip A y (b y) ≠ true) ↔ b x = b y := by
  by_cases hh : y ∈ A <;>
    cases h₁ : b x <;> cases h₂ : b y <;> simp [Rows.flip,hx,hh]

lemma internal_cuts (hg : Simple G) (ha : Carried G A ∨ Carried G (univ \ A)) (b : V → Bool) :
    cut G (effective A b) = apart G b := by
  ext e
  by_cases he : e ∈ G
  · obtain ⟨x,y,h,rfl⟩ := hg.pair he
    have hh : x ∈ A ↔ y ∈ A := by
      rcases ha with ha|ha
      · obtain ⟨hx,hy⟩ := link_subset.mp (ha _ he)
        simp [hx,hy]
      · obtain ⟨hx,hy⟩ := link_subset.mp (ha _ he)
        simp [(mem_sdiff.mp hx).2,(mem_sdiff.mp hy).2]
    rw [cut_link h,apart_link h]
    simp only [mem_effective,flipped_internal hh]
  · simp [apart,mem_cut,he]

lemma cross_cuts (hg : Simple G) (hc : cut G A = G) (b : V → Bool) :
    cut G (effective A b) = same G b := by
  ext e
  by_cases he : e ∈ G
  · obtain ⟨x,y,h,rfl⟩ := hg.pair he
    have hh := ((cut_link h).mp (show link x y ∈ cut G A by rw [hc]; exact he)).2
    rw [cut_link h,same_link h]
    simp only [mem_effective,flipped_cross hh]
  · simp [same,mem_cut,he]

lemma cut_union (G H : Edges V) (A : Finset V) :
    cut (G ∪ H) A = cut G A ∪ cut H A := by
  ext e
  simp only [mem_cut,mem_union]
  tauto

end Bits

end

end SpectralFactors
