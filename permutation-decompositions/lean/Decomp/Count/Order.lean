module

public import Decomp.Count.Basic

@[expose] public section

/-!
# Ordered and unordered decompositions

`card_ordered`: the number of families `(C₁, …, C_t, M)` as in `IsExactDecomposition`, `t = ⌊d / 2⌋`, is `t!` times `numDec G d`. So `numDec` counts the
decompositions without order.
-/

namespace Decomp.Count

open Finset Decomp

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ}

/-- The ordered decompositions. -/
def ordSet (G : SimpleGraph V) (d : ℕ) : Set ((Fin (d / 2) → SimpleGraph V) × SimpleGraph V) := {p | IsExactDecomposition G d p.1 p.2}

theorem card_ordered [Nonempty V] : (ordSet G d).ncard = (d / 2).factorial * numDec G d := by
  classical
  have key : (ordSet G d).toFinset.card = (d / 2).factorial * (decSet G d).toFinset.card := by
    have maps : ∀ p ∈ (ordSet G d).toFinset, (Set.range p.1, p.2) ∈ (decSet G d).toFinset := fun p hp =>
      Set.mem_toFinset.2 (isDec_range (Set.mem_toFinset.1 hp))
    rw [card_eq_sum_card_fiberwise maps, mul_comm, ← smul_eq_mul]
    refine sum_const_nat fun q hq => ?_
    obtain ⟨S, M⟩ := q
    have h : IsDec G d S M := Set.mem_toFinset.1 hq
    have cS : Fintype.card S = d / 2 := by rw [← h.card, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    let e₀ : Fin (d / 2) ≃ S := (Fintype.equivFinOfCardEq cS).symm
    have e1 : (d / 2).factorial = (univ : Finset (Fin (d / 2) ≃ S)).card := by
      rw [card_univ, Fintype.card_equiv e₀, Fintype.card_fin]
    rw [e1]
    symm
    refine card_bij (fun e _ => (fun i => (e i).1, M)) (fun e _ => ?_) (fun e _ e' _ he => ?_) fun p hp => ?_
    · refine mem_filter.2 ⟨Set.mem_toFinset.2 ?_, ?_⟩
      · refine ⟨fun i => h.hamilton _ (e i).2, h.matching_odd, h.matching_even, fun x y => ?_, fun i j x y a b => ?_, fun i => h.matching_disjoint _ (e i).2⟩
        · rw [h.cover]
          refine or_congr_left ⟨fun ⟨C, hC, a⟩ => ⟨e.symm ⟨C, hC⟩, by simpa using a⟩, fun ⟨i, a⟩ => ⟨_, (e i).2, a⟩⟩
        · exact e.injective (Subtype.ext (h.cycles_disjoint _ (e i).2 _ (e j).2 x y a b))
      · refine Prod.ext ?_ rfl
        ext C
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hC => ⟨e.symm ⟨C, hC⟩, by simp⟩⟩
    · refine Equiv.ext fun i => Subtype.ext ?_
      exact congrFun (Prod.mk.inj he).1 i
    · obtain ⟨C, M'⟩ := p
      obtain ⟨a, b⟩ := mem_filter.1 hp
      have hC : IsExactDecomposition G d C M' := Set.mem_toFinset.1 a
      obtain ⟨b1, b2⟩ := Prod.mk.inj b
      subst b2
      have inj : Function.Injective C := fun i j hij => by
        obtain ⟨x, y, e⟩ := cyc_edge (hC.hamilton i)
        exact hC.cycles_disjoint i j x y e (hij ▸ e)
      have mem : ∀ i, C i ∈ S := fun i => b1 ▸ Set.mem_range_self i
      refine ⟨Equiv.ofBijective (fun i => ⟨C i, mem i⟩) ⟨fun i j hij => inj (congrArg Subtype.val hij), fun ⟨D, hD⟩ => ?_⟩, mem_univ _, rfl⟩
      rw [← b1] at hD
      obtain ⟨i, hi⟩ := hD
      exact ⟨i, Subtype.ext hi⟩
  rw [numDec, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', key]

end Decomp.Count
