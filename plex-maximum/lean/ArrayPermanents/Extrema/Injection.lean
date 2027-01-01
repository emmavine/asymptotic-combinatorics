module

public import ArrayPermanents.Extrema.MarkEstimate

@[expose] public section

/-! Success sets of two equal labels are disjoint subsets of the same mark. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {D γ : ℝ} {i j : Fin d}

def success (a : Labels d n G) (p : Coord d n) := (star p).filter (fun x => defect a x = 0)

theorem success_sum (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (a : Labels d n G) (p : Coord d n) :
    ∑ x ∈ success a p, toss w x = 1 - rate w a p := by
  rw [eq_sub_iff_add_eq,success,sum_filter,rate,← sum_add_distrib,← star_total (by omega) hn hw p]
  exact sum_congr rfl fun x _ => by
    by_cases h : defect a x = 0 <;> simp [h,outside]

theorem success_mark (a : Labels d n G) (i : Fin d) (t : Fin n) :
    success a (i,t) ⊆ marked a i (a i t) := by
  intro x hx
  obtain ⟨hu,hv⟩ := mem_filter.mp hx
  have ht : x i = t := (mem_star _ _).mp hu
  rw [mem_marked,hv,ht,sub_self]

theorem injection (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : NearlyRegular a 1 D) (hD : (1+D)*D/n < γ)
    (hr : ∀ p, rate w a p ≤ 1/2-γ/2) : InjectiveLabels a := by
  intro i t u he
  by_contra hb
  have hs : Disjoint (success a (i,t)) (success a (i,u)) := by
    refine disjoint_left.mpr fun x ht hu => hb ?_
    have ht' : x i = t := (mem_star _ _).mp (mem_filter.mp ht).1
    have hu' : x i = u := (mem_star _ _).mp (mem_filter.mp hu).1
    exact ht'.symm.trans hu'
  have hu : success a (i,u) ⊆ marked a i (a i t) := by rw [he]; exact success_mark _ _ _
  have hh := sum_le_sum_of_subset_of_nonneg (union_subset (success_mark a i t) hu)
    (fun x _ _ => toss_nonneg hw x)
  rw [sum_union hs,success_sum hd hn hw,success_sum hd hn hw] at hh
  have h := (abs_le.mp (mark_estimate hd hn hw ha i (a i t))).2
  linarith [hr (i,t),hr (i,u)]

theorem missing_labels (ha : InjectiveLabels a) (hq : n < Fintype.card G) :
    ∃ b : Fin d → G, ∀ i t, a i t ≠ b i := by
  have he (i : Fin d) : ∃ y, ∀ t, a i t ≠ y := by
    by_contra! h
    have hh := Fintype.card_le_of_surjective (a i) h
    rw [Fintype.card_fin] at hh
    omega
  choose b hb using he
  exact ⟨b,hb⟩

theorem regular_of_inj (ha : InjectiveLabels a) (hq : Fintype.card G ≤ n) : Regular a 1 := by
  intro i y
  have hc : Fintype.card (Fin n) = Fintype.card G := by
    have hh := Fintype.card_le_of_injective (a i) (ha i)
    rw [Fintype.card_fin] at hh ⊢
    omega
  have hs := Fintype.bijective_iff_injective_and_card (f:=a i)
  obtain ⟨t,rfl⟩ := (hs.mpr ⟨ha i,hc⟩).2 y
  refine card_eq_one.mpr ⟨t,?_⟩
  ext u
  simp [(ha i).eq_iff]

end

end ArrayPermanents.Extrema
