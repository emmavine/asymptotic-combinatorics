module

public import SteinerMaxima.Geometry.Cardinality
public import SteinerMaxima.Geometry.Ratio

@[expose] public section

/-! Simple and ordered double incidences of marked blocks in a class. -/

namespace SteinerMaxima.Geometry

open Finset SteinerMatchings
open scoped BigOperators Classical

noncomputable section

variable {d n p r : ℕ} {o : Bool} {E F : System n}
  {x y : Fin n → Fin r → ZMod p}

variable {M D : System n} {B C : Finset (Fin n)}

def hit (B : Finset (Fin n)) (M : System n) : ℝ := if B ∈ M then 1 else 0

def pair (B C : Finset (Fin n)) (M : System n) : ℝ :=
  if B ∈ M ∧ C ∈ M ∧ C ≠ B then 1 else 0

def singles (D M : System n) : ℝ := ∑ B ∈ D, hit B M

def doubles (D M : System n) : ℝ := ∑ B ∈ D, ∑ C ∈ D, pair B C M

theorem pair_nonneg (B C : Finset (Fin n)) (M : System n) : 0 ≤ pair B C M := by
  unfold pair
  split <;> norm_num

theorem doubles_nonneg (D M : System n) : 0 ≤ doubles D M :=
  sum_nonneg fun B _ => sum_nonneg fun C _ => pair_nonneg B C M

theorem marked (hB : B ∈ D) (hm : B ∈ M) (hC : C ∈ D) (hm' : C ∈ M)
    (hne : C ≠ B) : 1 ≤ doubles D M := by
  have hh : 1 ≤ ∑ A ∈ D, pair B A M := by
    have hu := single_le_sum (f := fun A => pair B A M)
      (fun A _ => pair_nonneg B A M) hC
    have h1 : pair B C M = 1 := if_pos ⟨hm,hm',hne⟩
    rwa [h1] at hu
  exact hh.trans (single_le_sum (f := fun X => ∑ A ∈ D, pair X A M)
    (fun X _ => sum_nonneg fun A _ => pair_nonneg X A M) hB)

theorem lost_le (hm : M ∈ full d E) :
    singles (E \ F) M ≤ (if M ∉ full d F then 1 else 0) + doubles (E \ F) M := by
  by_cases hh : ∃ B ∈ E \ F, B ∈ M
  · obtain ⟨B,hB,hbm⟩ := hh
    have hne : M ∉ full d F := fun hf => (mem_sdiff.mp hB).2 ((full_iff.mp hf).1.1 hbm)
    rw [if_pos hne,singles,← add_sum_erase _ _ hB,hit,if_pos hbm]
    refine add_le_add le_rfl ?_
    have hl : ∑ C ∈ (E \ F).erase B, hit C M ≤
        ∑ C ∈ E \ F, pair B C M := by
      calc
        _ ≤ ∑ C ∈ (E \ F).erase B, pair B C M := by
          refine sum_le_sum fun C hC => ?_
          simp [pair,hit,hbm,(mem_erase.mp hC).1]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          (fun C _ _ => pair_nonneg B C M)
    exact hl.trans (single_le_sum (f := fun X => ∑ C ∈ E \ F, pair X C M)
      (fun X _ => sum_nonneg fun C _ => pair_nonneg X C M) hB)
  · push Not at hh
    have hz : singles (E \ F) M = 0 := sum_eq_zero fun B hb => if_neg (hh B hb)
    rw [hz]
    exact add_nonneg (by split <;> norm_num) (doubles_nonneg _ _)

theorem gained_le (hn : 10 ≤ n) (hf : Family d p r n o) (hx : Coordinates o x)
    (he : IsDesign d E) (hm : M ∈ full d E) :
    (if M ∉ full d (blocks d x) then (1:ℝ) else 0) ≤ doubles (E \ blocks d x) M := by
  by_cases h : M ∉ full d (blocks d x)
  · rw [if_pos h]
    have hnot : ¬ M ⊆ blocks d x := by
      intro hs
      exact h (full_iff.mpr ⟨⟨hs,(full_iff.mp hm).1.2⟩,(full_iff.mp hm).2⟩)
    obtain ⟨B,hbm,hb⟩ := not_subset.mp hnot
    have hB := mem_sdiff.mpr ⟨(full_iff.mp hm).1.1 hbm,hb⟩
    obtain ⟨C,hC,hcm,hne⟩ := another_error hn hf hx he hm hbm hB
    exact marked hB hbm hC hcm hne
  · rw [if_neg h]
    exact doubles_nonneg _ _

theorem indicator_sum (A B : Finset (System n)) :
    ∑ M ∈ A, (if M ∉ B then (1:ℝ) else 0) = ((A \ B).card:ℝ) := by
  rw [← sum_filter,show A.filter (fun M => M ∉ B) = A \ B from by ext; simp]
  simp

theorem incidence_le (hn : 10 ≤ n) (hf : Family d p r n o) (hg : Model d p r o F)
    (he : IsDesign d E) (hle : classes d F ≤ classes d E) :
    ∑ M ∈ full d F, singles (F \ E) M ≤
      (∑ M ∈ full d E, doubles (E \ F) M) + ∑ M ∈ full d F, doubles (F \ E) M := by
  have hc : (full d F \ full d E).card ≤ (full d E \ full d F).card := by
    change (full d F).card ≤ (full d E).card at hle
    have hh := card_sdiff_add_card (full d F) (full d E)
    have hh' := card_sdiff_add_card (full d E) (full d F)
    rw [union_comm] at hh'
    omega
  have h1 := sum_le_sum (s := full d F) (fun _ hm => lost_le (F := E) hm)
  rw [sum_add_distrib,indicator_sum] at h1
  refine h1.trans (add_le_add ((Nat.cast_le.mpr hc).trans ?_) le_rfl)
  obtain ⟨a,ha,rfl⟩ := hg
  rw [← indicator_sum]
  exact sum_le_sum fun _ hm => gained_le hn hf ha he hm

end

end SteinerMaxima.Geometry
