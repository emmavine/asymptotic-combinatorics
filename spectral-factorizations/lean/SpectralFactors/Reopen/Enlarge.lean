module

public import SpectralFactors.Reopen.Skeleton

@[expose] public section

/-! Adjoining vertices that have many neighbors in an expanding core. -/

namespace SpectralFactors.Reopen

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {G : Edges V} {Z T S : Finset V} {h : ℝ}

def depth (G : Edges V) (x : V) (T : Finset V) : ℕ := (nbr G x ∩ T).card

lemma depth_sum (G : Edges V) (S T : Finset V) :
    (∑ x ∈ S, depth G x T) = ∑ y ∈ T, depth G y S := by
  have he (x : V) (U : Finset V) :
      depth G x U = ∑ y ∈ U, if y ∈ nbr G x then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,depth]
    simp
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    by_cases h : y ∈ nbr G x
    · simp [h,nbr_symm.mp h]
    simp [h,mt nbr_symm.mpr h]

lemma depth_mono (G : Edges V) (x : V) (h : S ⊆ T) : depth G x S ≤ depth G x T :=
  card_le_card (inter_subset_inter (Subset.refl _) h)

lemma depth_sub (G : Edges V) (x : V) (hz : Z ⊆ T) :
    depth G x (T \ Z) + depth G x Z = depth G x T := by
  have he : nbr G x ∩ (T \ Z) = (nbr G x ∩ T) \ (nbr G x ∩ Z) := by
    ext y
    simp
    tauto
  unfold depth
  rw [he,card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl _) hz)]

lemma depth_partition (G : Edges V) (x : V) (hz : Z ⊆ T) (S : Finset V) :
    depth G x Z ≤ depth G x (T \ S) + depth G x (S ∩ Z) := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  obtain ⟨hn,hy⟩ := mem_inter.mp hy
  by_cases hs : y ∈ S
  · exact mem_union_right _ (mem_inter.mpr ⟨hn,mem_inter.mpr ⟨hs,hy⟩⟩)
  exact mem_union_left _ (mem_inter.mpr ⟨hn,mem_sdiff.mpr ⟨hz hy,hs⟩⟩)

/-- Count the old boundary and all new-to-old incidences, charging the
latter to the new boundary or to an old vertex on the same side. -/
lemma old_new (hs : Simple G) (hz : Z ⊆ T) (hS : S ⊆ T) :
    (cut (induced G Z) (S ∩ Z)).card + (∑ x ∈ S \ Z, depth G x Z) ≤
      (cut (induced G T) S).card + ∑ x ∈ S ∩ Z, depth G x (T \ Z) := by
  have aux : Z \ (S ∩ Z) ⊆ T \ S := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hz hx,fun hs => hh (mem_inter.mpr ⟨hs,hx⟩)⟩
  have h₁ : (cut (induced G Z) (S ∩ Z)).card ≤
      ∑ x ∈ S ∩ Z, depth G x (T \ S) := by
    rw [cut_card_induced hs inter_subset_right]
    exact sum_le_sum fun x _ => depth_mono _ x aux
  have h₂ := sum_le_sum (s:=S \ Z) (fun x _ => depth_partition G x hz S)
  rw [sum_add_distrib,depth_sum G _ (S ∩ Z)] at h₂
  have h₃ := sum_le_sum (s:=S ∩ Z) (fun x _ =>
    depth_mono G x (sdiff_subset_sdiff hS (Subset.refl Z)))
  have ht : (cut (induced G T) S).card =
      (∑ x ∈ S \ Z, depth G x (T \ S)) + ∑ x ∈ S ∩ Z, depth G x (T \ S) := by
    rw [cut_card_induced hs hS]
    have he : S \ Z = S \ (S ∩ Z) := by ext; simp
    rw [he,sum_sdiff inter_subset_left]
    rfl
  omega

lemma extend_side (hs : Simple G) (hz : Z ⊆ T)
    (he : Expands (induced G Z) Z (2*h))
    (hl : ∀ x ∈ T, h ≤ depth G x Z)
    (hu : ∀ x ∈ T, (depth G x T : ℝ) ≤ depth G x Z + h)
    (hS : S ⊆ T) (hsmall : (S ∩ Z).card ≤ (Z \ (S ∩ Z)).card) :
    h * S.card ≤ (cut (induced G T) S).card := by
  have h₁ := he (S ∩ Z) inter_subset_right
  rw [min_eq_left hsmall] at h₁
  have h₂ := sum_le_sum (s:= S \ Z) (fun x hx => hl x (hS (mem_sdiff.mp hx).1))
  have h₃ := sum_le_sum (s:= S ∩ Z) (fun x hx =>
    show (depth G x (T \ Z) : ℝ) ≤ h by
      have hh := hu x (hS (mem_inter.mp hx).1)
      rw [← depth_sub G x hz,Nat.cast_add] at hh
      linarith)
  rw [sum_const,nsmul_eq_mul] at h₂ h₃
  have hh : ((cut (induced G Z) (S ∩ Z)).card : ℝ) +
      (∑ x ∈ S \ Z, (depth G x Z : ℝ)) ≤
      ((cut (induced G T) S).card : ℝ) + ∑ x ∈ S ∩ Z, (depth G x (T \ Z) : ℝ) :=
    by exact_mod_cast old_new hs hz hS
  rw [← card_sdiff_add_card_inter S Z,Nat.cast_add]
  linarith only [h₁,h₂,h₃,hh]

theorem enlarge (hs : Simple G) (hz : Z ⊆ T) (hp : 0 ≤ h)
    (he : Expands (induced G Z) Z (2*h))
    (hl : ∀ x ∈ T, h ≤ depth G x Z)
    (hu : ∀ x ∈ T, (depth G x T : ℝ) ≤ depth G x Z + h) :
    Expands (induced G T) T h := by
  intro S hS
  rcases le_total (S ∩ Z).card (Z \ (S ∩ Z)).card with hh | hh
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) hp).trans
      (extend_side hs hz he hl hu hS hh)
  have heq : (T \ S) ∩ Z = Z \ (S ∩ Z) := by
    ext x
    simp only [mem_sdiff,mem_inter]
    grind
  have heq' : Z \ ((T \ S) ∩ Z) = S ∩ Z := by
    rw [heq]
    ext x
    simp
    tauto
  have hh' : ((T \ S) ∩ Z).card ≤ (Z \ ((T \ S) ∩ Z)).card := by rwa [heq',heq]
  have h' := extend_side hs hz he hl hu sdiff_subset hh'
  rw [cut_sdiff (hs.induced T) (induced_carried _ _)] at h'
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) hp).trans h'
end

end SpectralFactors.Reopen
