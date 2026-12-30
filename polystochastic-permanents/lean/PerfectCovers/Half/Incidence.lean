module

public import PerfectCovers.Rigidity.Statement

@[expose] public section

/-! Latin cells, their stars and two-coordinate projections. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Rigidity

namespace Half

variable {n : ℕ} {L : Square n}

variable {M : Type*} [AddCommMonoid M]

theorem vertex_first (L : Square n) (p : Cell n) (i : Fin 3) : (vertex L p i).1 = i := rfl

theorem mem_cells {v : Coord n} {p : Cell n} :
    p ∈ cells L v ↔ vertex L p v.1 = v := by simp [cells]

theorem pair_bij (hL : IsLatin L) {i j : Fin 3} (hne : i ≠ j) :
    Function.Bijective (fun p : Cell n => ((vertex L p i).2, (vertex L p j).2)) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x,y⟩ ⟨z,t⟩ h
  have hh : ∀ i j : Fin 3, i ≠ j →
      (vertex L (x,y) i).2 = (vertex L (z,t) i).2 →
      (vertex L (x,y) j).2 = (vertex L (z,t) j).2 →
      (x,y) = (z,t) := by
    have hr (e : x = z) (f : L x y = L z t) : (x,y) = (z,t) := by
      subst z
      exact Prod.ext rfl ((hL.1 x).1 f)
    have hc (e : y = t) (f : L x y = L z t) : (x,y) = (z,t) := by
      subst t
      exact Prod.ext ((hL.2 y).1 f) rfl
    intro a b hab
    fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
    · exact fun h k => Prod.ext h k
    · exact hr
    · exact fun h k => Prod.ext k h
    · exact hc
    · exact fun h k => hr k h
    · exact fun h k => hc k h
  exact hh i j hne (Prod.mk.inj h).1 (Prod.mk.inj h).2

theorem sum_part (L : Square n) (i : Fin 3) (f : Cell n → M) :
    ∑ x, ∑ p ∈ cells L (i,x), f p = ∑ p, f p := by
  simp only [cells,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp [vertex]

theorem sum_star (hL : IsLatin L) (v : Coord n) (j : Fin 3) (hne : v.1 ≠ j)
    (f : Fin n → M) : ∑ p ∈ cells L v, f (vertex L p j).2 = ∑ y, f y := by
  let e := Equiv.ofBijective _ (pair_bij hL hne)
  have he (p : Cell n) : vertex L p v.1 = v ↔ (e p).1 = v.2 := by
    exact ⟨fun h => congrArg Prod.snd h,fun h => Prod.ext rfl h⟩
  rw [cells,sum_filter]
  simp only [he]
  have hs := Equiv.sum_comp e (fun t => if t.1 = v.2 then f t.2 else 0)
  conv_rhs at hs => rw [Fintype.sum_prod_type]
  exact hs.trans (by simp)

theorem card_cells (hL : IsLatin L) (v : Coord n) : (cells L v).card = n := by
  have hh : v.1 ≠ v.1+1 := by generalize v.1 = i; fin_cases i <;> decide
  simpa using sum_star hL v (v.1+1) hh (fun _ => (1:ℕ))

theorem sum_pair (hL : IsLatin L) {i j : Fin 3} (hne : i ≠ j) (f : Fin n → Fin n → M) :
    ∑ p, f (vertex L p i).2 (vertex L p j).2 = ∑ x, ∑ y, f x y := by
  have he := Equiv.sum_comp (Equiv.ofBijective _ (pair_bij hL hne)) (fun t => f t.1 t.2)
  conv_rhs at he => rw [Fintype.sum_prod_type]
  exact he

end Half

end

end PerfectCovers
