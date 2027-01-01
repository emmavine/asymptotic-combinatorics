module

public import SpectralFactors.Bits.Levels

@[expose] public section

/-! How a binary labeling acts on links and on vertex neighborhoods. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows

namespace Bits

variable {V I : Type} [Fintype V] {A S T : Finset V} {x y : V} {b : V → Bool}
variable {G H : Edges V} {e : Finset V} {P : FinProd} {B k a : ℕ} {η : ℝ} {p : V → ℝ}

lemma cut_link (h : x ≠ y) :
    link x y ∈ cut G S ↔ link x y ∈ G ∧ (x ∈ S ↔ y ∉ S) := by
  rw [mem_cut,inter_link h]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx,hy]

lemma apart_link (h : x ≠ y) : link x y ∈ apart G b ↔ link x y ∈ G ∧ b x ≠ b y := by
  rw [apart,cut_link h]
  cases hx : b x <;> cases hy : b y <;> simp [hx,hy]

lemma same_link (h : x ≠ y) : link x y ∈ same G b ↔ link x y ∈ G ∧ b x = b y := by
  rw [same,mem_sdiff,apart_link h]
  tauto

lemma apart_eq (hg : Simple G) (b : V → Bool) (x : V) :
    nbr (apart G b) x = (nbr G x).filter (fun y => b x ≠ b y) := by
  ext y
  rw [mem_nbr,mem_filter,mem_nbr]
  by_cases h : x = y
  · subst y
    have hh : link x x ∉ G := fun h => hg.irrefl x (mem_nbr.mpr h)
    simp [apart,mem_cut,hh]
  · exact apart_link h

lemma same_eq (hg : Simple G) (b : V → Bool) (x : V) :
    nbr (same G b) x = nbr G x ∩ level b (b x) := by
  ext y
  rw [mem_nbr,mem_inter,mem_nbr,mem_level,show (b y = b x) ↔ (b x = b y) from eq_comm]
  by_cases h : x = y
  · subst y
    have hh : link x x ∉ G := fun h => hg.irrefl x (mem_nbr.mpr h)
    simp [same,hh]
  · exact same_link h

lemma same_degree (hg : Simple G) (b : V → Bool) (x : V) :
    deg (same G b) x = deg (induced G (level b (b x))) x := by
  rw [← card_nbr (hg.sub (same_sub _ _)),same_eq hg,deg_induced hg (mem_level.mpr rfl)]

lemma same_induced (hg : Simple G) (b : V → Bool) (v : Bool) :
    induced (same G b) (level b v) = induced G (level b v) := by
  ext e
  rw [mem_induced,mem_induced]
  refine ⟨fun h => ⟨same_sub G b h.1,h.2⟩,?_⟩
  rintro ⟨he,hsub⟩
  obtain ⟨x,y,h,rfl⟩ := hg.pair he
  obtain ⟨hx,hy⟩ := link_subset.mp hsub
  exact ⟨(same_link h).mpr ⟨he,(mem_level.mp hx).trans (mem_level.mp hy).symm⟩,hsub⟩

end Bits

end

end SpectralFactors
