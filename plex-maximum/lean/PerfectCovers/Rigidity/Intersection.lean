module

public import PerfectCovers.Rigidity.Incidence

@[expose] public section

/-! On a star only intersections with other exceptional stars can change the centered defect. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

open PerfectCovers.Half

def conflicts (L : Square n) (E : Finset (Coord n)) (v : Coord n) : Finset (Cell n) :=
  (E.erase v).biUnion fun w => cells L v ∩ cells L w

def overlaps (L : Square n) (E : Finset (Coord n)) : Finset (Cell n) :=
  E.biUnion (conflicts L E)

theorem conflicts_card (hL : IsLatin L) (v : Coord n) : (conflicts L E v).card ≤ E.card := by
  refine le_trans (card_biUnion_le_card_mul (E.erase v)
    (fun w => cells L v ∩ cells L w) 1 ?_) ?_
  · intro w hw
    exact cells_inter_le hL (Ne.symm (mem_erase.mp hw).1)
  rw [mul_one]
  exact card_le_card (erase_subset _ _)

theorem overlaps_card (d : Data L a E C δ) : (overlaps L E).card ≤ C^2 := by
  refine le_trans (card_biUnion_le_card_mul E (conflicts L E) E.card
    (fun v _ => conflicts_card d.latin v)) ?_
  rw [sq]
  exact Nat.mul_le_mul d.bound d.bound

theorem mem_ordinary {p : Cell n} : p ∈ ordinary L E ↔ ∀ i, vertex L p i ∉ E := by
  simp [ordinary]

theorem outside_star {p : Cell n} (hp : p ∉ ordinary L E) :
    ∃ v ∈ E, p ∈ cells L v := by
  rw [mem_ordinary] at hp
  push Not at hp
  obtain ⟨i,hi⟩ := hp
  exact ⟨vertex L p i,hi,incident L p i⟩

theorem defect_ordinary (u : Majorities L a E δ μ) {p : Cell n} (hp : p ∈ ordinary L E) :
    defect L (a - μ) p = defect L a p := by
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply,u.outside _ (mem_ordinary.mp hp i),sub_zero]

theorem defect_single (u : Majorities L a E δ μ) {v : Coord n} {p : Cell n}
    (hp : p ∈ cells L v) (hc : p ∉ conflicts L E v) :
    defect L (a - μ) p = defect L a p - μ v := by
  have he : ∑ i, μ (vertex L p i) = μ v := by
    rw [sum_eq_single_of_mem v.1 (mem_univ _),mem_cells.mp hp]
    intro i _ hi
    apply u.outside
    intro hv
    have hn : vertex L p i ≠ v := fun h => hi (congrArg Prod.fst h)
    exact hc (mem_biUnion.mpr ⟨_,mem_erase.mpr ⟨hn,hv⟩,mem_inter.mpr ⟨hp,incident _ _ _⟩⟩)
  simp only [defect,Pi.sub_apply,sum_sub_distrib,he]

theorem bad_difference (d : Data L a E C δ) (u : Majorities L a E δ μ) (v : Coord n) :
    (badStar L (a - μ) v).card ≤ (centered L a μ v).card + C := by
  have hs : badStar L (a - μ) v ⊆ centered L a μ v ∪ conflicts L E v := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    by_cases h : p ∈ conflicts L E v
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_filter.mpr ⟨hm,by rwa [← defect_single u hm h]⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((conflicts_card d.latin v).trans d.bound) _))

theorem star_margin (d : Data L a E C δ) (u : Majorities L a E δ μ) (v : Coord n) :
    ((badStar L (a - μ) v).card : ℝ) + 2*C < (1/2)*n := by
  have he : ((badStar L (a - μ) v).card : ℝ) ≤ ((centered L a μ v).card:ℝ) + C := by
    exact_mod_cast bad_difference d u v
  by_cases hv : v ∈ E
  · linarith [u.small _ hv,d.gap]
  have h : centered L a μ v = badStar L a v := by
    simp [centered,badStar,u.outside v hv]
  rw [h] at he
  have hC : (100:ℝ)*C ≤ n := by exact_mod_cast (show 100*C ≤ n by have := d.sparse; omega)
  have hn : (100:ℝ) ≤ n := by exact_mod_cast d.large
  linarith [d.localRate _ hv]

end

end PerfectCovers.Rigidity
