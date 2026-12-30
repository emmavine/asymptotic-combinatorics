module

public import ArrayPermanents.Extrema.Collisions

@[expose] public section

/-! Retained marks. Only three fixed directions are needed, in every dimension. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {D : ℝ} {i j k : Fin d} {b : Fin d → G} {I : Finset (Fin d)}

def blocked (a : Labels d n G) (b : Fin d → G) (I : Finset (Fin d)) (E : Finset (Coord d n))
    (i : Fin d) (p : Coord d n) :=
  star p \ ordinary (E.erase p) ∪ (I.erase i).biUnion (doubleMark a b p i)

def retained (a : Labels d n G) (b : Fin d → G) (I : Finset (Fin d)) (E : Finset (Coord d n))
    (i : Fin d) :=
  marked a i (b i) \ E.biUnion (blocked a b I E i)

theorem retained_sub (i : Fin d) : retained a b I E i ⊆ marked a i (b i) := sdiff_subset

theorem retained_single (hx : x ∈ retained a b I E i) (hp : p ∈ E) (hx' : x ∈ star p) :
    x ∈ ordinary (E.erase p) := by
  by_contra ht
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
    ⟨p,hp,mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx',ht⟩))⟩)

theorem retained_unique (hx : x ∈ retained a b I E i) (hs : x ∉ ordinary E)
    (hj : j ∈ I) (hy : x ∈ retained a b I E j) : i = j := by
  obtain ⟨p,hp,hx'⟩ := outside_star hs
  by_contra h
  have hh : x ∈ doubleMark a b p i j :=
    (mem_doubleMark _).mpr ⟨hx',retained_sub _ hx,retained_sub _ hy⟩
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
    ⟨p,hp,mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm h,hj⟩,hh⟩))⟩)

theorem union_mass (hw : Polystochastic w) (S T : Finset (Cell d n)) :
    ∑ x ∈ S ∪ T, toss w x ≤ (∑ x ∈ S, toss w x) + ∑ x ∈ T, toss w x := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => toss_nonneg hw x)

theorem blocked_bound (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : InjectiveLabels a) (b : Fin d → G) (hi : I.card = 3)
    (E : Finset (Coord d n)) (i : Fin d) (p : Coord d n) :
    ∑ x ∈ blocked a b I E i p, toss w x ≤ (E.card + 3 : ℝ) / n := by
  rw [blocked,add_div]
  refine (union_mass hw _ _).trans (add_le_add (conflicts hd hn hw p E) ?_)
  refine (union_bound _ (toss_nonneg hw) _ (I.erase i) (doubleMark a b p i)
    (fun _ hx => mem_biUnion.mp hx)).trans ?_
  refine (sum_le_sum fun j hj => double_bound hd hn hw ha (mem_erase.mp hj).1.symm b p).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card (erase_subset i I)).trans_eq hi)
    (by positivity)

theorem retained_lower (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : InjectiveLabels a) (hr : NearlyRegular a 1 D) (b : Fin d → G) (hi : I.card = 3)
    (h : (1+D)*D/n + E.card*((E.card + 3 : ℝ)/n) ≤ 1/100) (i : Fin d) :
    99/100 ≤ ∑ x ∈ retained a b I E i, toss w x := by
  let S := marked a i (b i)
  let T := E.biUnion (blocked a b I E i)
  have he : S ⊆ retained a b I E i ∪ T := by
    intro x hx
    by_cases ht : x ∈ T
    · exact mem_union.mpr (Or.inr ht)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,ht⟩))
  have hs := (sum_le_sum_of_subset_of_nonneg he (fun x _ _ => toss_nonneg hw x)).trans
    (union_mass hw _ _)
  have ht := (union_bound _ (toss_nonneg hw) T E (blocked a b I E i)
    (fun _ hx => mem_biUnion.mp hx)).trans
    (sum_le_sum fun p _ => blocked_bound hd hn hw ha b hi E i p)
  rw [sum_const,nsmul_eq_mul] at ht
  have hu := (abs_le.mp (mark_estimate hd hn hw hr i (b i))).1
  dsimp only [S] at hs
  linarith

end

end ArrayPermanents.Extrema
