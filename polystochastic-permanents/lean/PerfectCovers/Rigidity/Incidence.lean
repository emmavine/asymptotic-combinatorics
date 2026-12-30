module

public import PerfectCovers.Rigidity.Skeleton
public import PerfectCovers.Half.Incidence

@[expose] public section

/-! Coordinate fibers and intersections of stars in a Latin square. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open PerfectCovers.Half

variable {n : ℕ} {L : Square n} {i j : Fin 3} {p q : Cell n} {v w : Coord n}

def index (L : Square n) (i : Fin 3) (p : Cell n) : Fin n := (vertex L p i).2

theorem mem_part (x : Fin n) : p ∈ cells L (i,x) ↔ index L i p = x := by
  rw [mem_cells]
  exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩

theorem incident (L : Square n) (p : Cell n) (i : Fin 3) : p ∈ cells L (vertex L p i) :=
  mem_cells.mpr rfl

theorem next_ne (i : Fin 3) : i ≠ i+1 := by fin_cases i <;> decide
theorem last_ne (i : Fin 3) : i ≠ i+2 := by fin_cases i <;> decide
theorem next_last_ne (i : Fin 3) : i+1 ≠ i+2 := by fin_cases i <;> decide

theorem pair_unique (hL : IsLatin L) (hij : i ≠ j) (hi : index L i p = index L i q)
    (hj : index L j p = index L j q) : p = q :=
  (pair_bij hL hij).1 (Prod.ext hi hj)

theorem pair_exists (hL : IsLatin L) (hij : i ≠ j) (x y : Fin n) :
    ∃ p, index L i p = x ∧ index L j p = y := by
  obtain ⟨p,hp⟩ := (pair_bij hL hij).2 (x,y)
  exact ⟨p,congrArg Prod.fst hp,congrArg Prod.snd hp⟩

theorem star_inj (hL : IsLatin L) (hij : i ≠ j) (x : Fin n) :
    Set.InjOn (index L j) ↑(cells L (i,x)) := by
  intro p hp q hq h
  exact pair_unique hL hij (((mem_part x).mp hp).trans ((mem_part x).mp hq).symm) h

theorem cells_inter_le (hL : IsLatin L) (hne : v ≠ w) :
    (cells L v ∩ cells L w).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpv,hpw⟩ := mem_inter.mp hp
  obtain ⟨hqv,hqw⟩ := mem_inter.mp hq
  have h : v.1 ≠ w.1 := by
    intro he
    exact hne ((mem_cells.mp hpv).symm.trans ((congrArg (vertex L p) he).trans (mem_cells.mp hpw)))
  exact pair_unique hL h
    (congrArg Prod.snd ((mem_cells.mp hpv).trans (mem_cells.mp hqv).symm))
    (congrArg Prod.snd ((mem_cells.mp hpw).trans (mem_cells.mp hqw).symm))

theorem defect_decompose {G : Type} [AddCommGroup G] (L : Square n) (b : Coord n → G)
    (p : Cell n) (i : Fin 3) : defect L b p =
      b (vertex L p i) + b (vertex L p (i+1)) + b (vertex L p (i+2)) := by
  rw [defect,Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change _ = b (vertex L p 1) + b (vertex L p 2) + b (vertex L p 0)
    ac_rfl
  · change _ = b (vertex L p 2) + b (vertex L p 0) + b (vertex L p 1)
    ac_rfl

end

end PerfectCovers.Rigidity
