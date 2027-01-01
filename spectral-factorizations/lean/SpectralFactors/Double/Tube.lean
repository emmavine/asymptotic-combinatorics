module

public import SpectralFactors.Double.Skeleton
public import SpectralFactors.Double.Sheets

@[expose] public section

/-! Boundary formulas over the two edge lifts. -/

namespace SpectralFactors.Double

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {G : Edges V} {e : Finset V}

lemma cut_sum (hs : Simple G) (S : Finset (V × Bool)) :
    (cut (copies G) S).card = ∑ e ∈ G, (cut (sheet e) S).card := by
  have he : cut (copies G) S = G.biUnion (fun e => cut (sheet e) S) := by
    unfold copies cut
    rw [filter_biUnion]
  rw [he,card_biUnion]
  intro e he f hf hne
  apply disjoint_left.mpr
  intro E h₁ h₂
  exact hne ((project_sheet (hs _ he) (cut_sub _ _ h₁)).symm.trans
    (project_sheet (hs _ hf) (cut_sub _ _ h₂)))

def toll (S e : Finset V) : ℕ := if (e ∩ S).card = 1 then 1 else 0

lemma toll_link {x y : V} (h : x ≠ y) (S : Finset V) :
    toll S (link x y) = if (x ∈ S) = (y ∈ S) then 0 else 1 := by
  rw [toll,inter_link h]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx,hy]

lemma toll_total (G : Edges V) (S : Finset V) :
    ∑ e ∈ G, toll S e = (cut G S).card := by
  unfold toll
  rw [← sum_filter]
  simp [cut]

lemma sheet_cut (h : e.card = 2) (S : Finset (V × Bool)) {x y : V}
    (hxy : e = link x y) :
    (cut (sheet e) S).card =
      (if ((x,false) ∈ S) = ((y,true) ∈ S) then 0 else 1) +
      (if ((y,false) ∈ S) = ((x,true) ∈ S) then 0 else 1) := by
  have hne : x ≠ y := by rintro rfl; simp [hxy,link] at h
  rw [← toll_total,hxy,sheet_link hne,sum_pair (arc_ne hne),arc,arc,
    toll_link (by simp),toll_link (by simp)]
  congr 1 <;> split <;> rfl

lemma cut_tube (hs : Simple G) (S : Finset V) :
    (cut (copies G) (tube S)).card = 2 * (cut G S).card := by
  rw [cut_sum hs]
  have h (e) (he : e ∈ G) :
      (cut (sheet e) (tube S)).card = 2 * (if (e ∩ S).card = 1 then 1 else 0) := by
    obtain ⟨x,y,hxy,rfl⟩ := hs.pair he
    rw [sheet_cut (hs _ he) _ (x:=x) (y:=y) rfl,inter_link hxy]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx,hy]
  rw [sum_congr rfl h,← mul_sum,← sum_filter]
  simp [cut]

theorem tubeBoundary : TubeBoundary := by
  intro V _ G U hs _ S hS
  refine ⟨tube_mono hS,tube_card _,?_,cut_tube hs _⟩
  rw [tube_card,tube_card,card_sdiff_of_subset hS]
  omega
end

end SpectralFactors.Double
