module

public import PerfectCovers.Maximum.Statement

@[expose] public section

/-! Separate lower and upper inputs for each congruence class. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Maximum

theorem first_branch (hu : UniversalUpper) (hl : NearExample) : MaximumAdmissibleOrders := by
  intro δ hd
  obtain ⟨N,hN,h⟩ := hu δ hd
  obtain ⟨M,hM,g⟩ := hl δ hd
  exact ⟨max N M,by omega, fun m hm ha => ⟨h m (by omega),g m (by omega) ha⟩⟩

theorem second_branch (hu : ExceptionalUpper) (hl : ExceptionalLower) : HalfMaximum := by
  intro δ hd
  obtain ⟨N,hN,h⟩ := hu δ hd
  obtain ⟨M,hM,g⟩ := hl δ hd
  exact ⟨max N M,by omega, fun m hm ha => ⟨h m (by omega) ha,g m (by omega) ha⟩⟩

theorem all_orders (hL : MaximumAdmissibleOrders) (hH : HalfMaximum) : MaximumAllOrders := by
  intro δ hd
  obtain ⟨N,hN,h⟩ := hL δ hd
  obtain ⟨M,hM,g⟩ := hH δ hd
  refine ⟨max N M,by omega,?_⟩
  intro m hm
  split
  · rename_i he
    exact g m (by omega) he
  · rename_i he
    exact h m (by omega) (classes _ he)

theorem upper_of_half_stability (hf : HalfStability)
    (hn : ∀ n : ℕ, n % 4 = 2 → ∀ A : Square n, ¬ Admissible A) : ExceptionalUpper := by
  intro δ hd
  obtain ⟨C,_,N,hN,h⟩ := hf δ hd
  refine ⟨N,hN,?_⟩
  intro m hm he S hS
  by_contra! hgt
  obtain ⟨A,hA,_⟩ := h m hm S hS hgt.le
  exact hn m he A hA

theorem sufficient (hu : UniversalUpper) (hl : NearExample) (hb : ExceptionalLower)
    (hn : ∀ n : ℕ, n % 4 = 2 → ∀ A : Square n, ¬ Admissible A) (hf : HalfStability) :
    MaximumAllOrders :=
  all_orders (first_branch hu hl) (second_branch (upper_of_half_stability hf hn) hb)

end Maximum

end

end PerfectCovers
