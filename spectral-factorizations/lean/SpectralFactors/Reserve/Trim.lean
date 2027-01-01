module

public import SpectralFactors.Reserve.Skeleton

@[expose] public section

/-! Equalizing the internal edge counts by deleting the exact surplus. -/

namespace SpectralFactors.Reserve

open Finset Real
open scoped Classical

noncomputable section

open Bisect

variable {V : Type} {G X Y : Edges V} {U A B : Finset V} {a ε : ℝ}

lemma separated (hs : Simple G) (hd : Disjoint A B) :
    Disjoint (induced G A) (induced G B) := by
  apply disjoint_left.mpr
  intro e h₁ h₂
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [hs _ (induced_sub _ _ h₁)]; decide)
  exact disjoint_left.mp hd ((mem_induced.mp h₁).2 hx) ((mem_induced.mp h₂).2 hx)

lemma removed_internal (hs : Simple G) (hd : Disjoint A B)
    (hy : Y ⊆ induced G B) :
    induced (G \ (X ∪ Y)) A = induced G A \ X := by
  ext e
  have hh : e ∈ G → e ⊆ A → e ∉ Y :=
    fun hg ha he => disjoint_left.mp (separated hs hd) (mem_induced.mpr ⟨hg,ha⟩) (hy he)
  simp only [mem_induced,mem_sdiff,mem_union]
  tauto

lemma outside_cut (hs : Simple G) (A : Finset V) :
    Disjoint (cut G A) (induced G A) := by
  apply disjoint_left.mpr
  intro e h₁ h₂
  have h := (mem_cut.mp h₁).2
  rw [inter_eq_left.mpr (mem_induced.mp h₂).2,hs _ (cut_sub _ _ h₁)] at h
  contradiction

lemma removed_cut (hs : Simple G) (hu : Carried G U)
    (hx : X ⊆ induced G A) (hy : Y ⊆ induced G (U \ A)) :
    cut (G \ (X ∪ Y)) A = cut G A := by
  apply Subset.antisymm (cut_mono sdiff_subset _)
  intro e he
  have hn : e ∉ X ∪ Y := by
    intro h
    rcases mem_union.mp h with h | h
    · exact disjoint_left.mp (outside_cut hs _) he (hx h)
    have he' : e ∈ cut G (U \ A) := by rwa [cut_sdiff hs hu]
    exact disjoint_left.mp (outside_cut hs _) he' (hy h)
  exact mem_cut.mpr ⟨mem_sdiff.mpr ⟨cut_sub _ _ he,hn⟩,(mem_cut.mp he).2⟩

lemma imbalance (hs : Simple G) (hu : Carried G U) (h : Half G U A a ε) :
    ((((induced G A).card - (induced G (U \ A)).card : ℕ) : ℝ) +
    (((induced G (U \ A)).card - (induced G A).card : ℕ) : ℝ)) ≤ ε := by
  have hd := h.discrepancy
  rw [← Nat.cast_sum,← Nat.cast_sum,hs.sum_deg_split,hs.sum_deg_split,cut_sdiff hs hu] at hd
  push_cast at hd
  rcases le_total (induced G A).card (induced G (U \ A)).card with hal | har
  · rw [Nat.sub_eq_zero_of_le hal,Nat.cast_zero,Nat.cast_sub hal]
    linarith only [(abs_le.mp hd).1]
  rw [Nat.sub_eq_zero_of_le har,Nat.cast_zero,Nat.cast_sub har]
  linarith only [(abs_le.mp hd).2]

theorem trim (hs : Simple G) (hu : Carried G U) (h : Half G U A a ε) :
    ∃ H ⊆ G, cut H A = cut G A ∧
      (∑ x ∈ A, deg H x) = (∑ x ∈ U \ A, deg H x) ∧
      ∀ x, (deg G x : ℝ) - deg H x ≤ ε := by
  obtain ⟨X,hx,hX⟩ := exists_subset_card_eq
    (Nat.sub_le (induced G A).card (induced G (U \ A)).card)
  obtain ⟨Y,hy,hY⟩ := exists_subset_card_eq
    (Nat.sub_le (induced G (U \ A)).card (induced G A).card)
  have he : X ∪ Y ⊆ G :=
    union_subset (hx.trans (induced_sub _ _)) (hy.trans (induced_sub _ _))
  let H := G \ (X ∪ Y)
  have hh : H ⊆ G := sdiff_subset
  refine ⟨H,hh,removed_cut hs hu hx hy,?_,?_⟩
  · have hs' := hs.sub hh
    rw [hs'.sum_deg_split,hs'.sum_deg_split,cut_sdiff hs' (hu.sub hh)]
    have hi : (induced H A).card = (induced H (U \ A)).card := by
      unfold H
      rw [removed_internal hs sdiff_disjoint.symm hy,union_comm,
        removed_internal hs sdiff_disjoint hx,card_sdiff_of_subset hx,card_sdiff_of_subset hy,
        hX,hY]
      omega
    rw [hi]
  intro x
  have hdeg : deg G x ≤ deg H x + (X ∪ Y).card := by
    have hl : deg (X ∪ Y) x ≤ (X ∪ Y).card := card_le_card (star_sub _ _)
    rw [← deg_sdiff he x]
    exact Nat.add_le_add_left hl _
  have hdeg' : deg G x ≤ deg H x + (X.card + Y.card) :=
    hdeg.trans (Nat.add_le_add_left (card_union_le _ _) _)
  have hc : (deg G x : ℝ) ≤ deg H x + ((X.card : ℝ) + Y.card) := by exact_mod_cast hdeg'
  rw [hX,hY] at hc
  linarith only [hc,imbalance hs hu h]
end

end SpectralFactors.Reserve
