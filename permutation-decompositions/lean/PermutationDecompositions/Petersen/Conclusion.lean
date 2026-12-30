module

public import PermutationDecompositions.Statement

@[expose] public section

/-! The Petersen graph on pairs and its Cartesian powers. -/

namespace PermutationDecompositions.Petersen

open Finset
open scoped Classical

theorem order : Fintype.card PairVertex = 10 := by
  rw [← card_univ]
  calc
    _ = ((univ : Finset (Fin 5)).powersetCard 2).card := by
      refine card_bij (fun x _ => x.val) (fun x _ =>
        mem_powersetCard.mpr ⟨subset_univ _, x.property⟩) (fun _ _ _ _ e => Subtype.ext e) ?_
      intro t ht
      exact ⟨⟨t, (mem_powersetCard.mp ht).2⟩, mem_univ _, rfl⟩
    _ = 10 := by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide

theorem power_order (r : ℕ) : Fintype.card (Fin r → PairVertex) = 10^r := by
  rw [Fintype.card_fun, Fintype.card_fin, order]

private theorem adjacent (x y : PairVertex) :
    petersen.Adj x y ↔ y.val ⊆ x.valᶜ := by
  rw [subset_compl_iff_disjoint_left]
  refine ⟨fun h => h.2, fun hd => ⟨?_, hd⟩⟩
  intro he
  subst y
  have hempty := (disjoint_self_iff_empty x.val).mp hd
  have := x.property
  simp [hempty] at this

theorem degree (x : PairVertex) : (petersen.neighborSet x).ncard = 3 := by
  let N := univ.filter (petersen.Adj x)
  have he : petersen.neighborSet x = (N : Set PairVertex) := by
    ext y
    simp [N]
  rw [he, Set.ncard_coe_finset]
  calc
    _ = (x.valᶜ.powersetCard 2).card := by
      refine card_bij (fun y _ => y.val) (fun y hy =>
        mem_powersetCard.mpr ⟨(adjacent x y).mp (mem_filter.mp hy).2, y.property⟩)
        (fun _ _ _ _ e => Subtype.ext e) ?_
      intro t ht
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
      exact ⟨⟨t, hc⟩, mem_filter.mpr ⟨mem_univ _, (adjacent _ _).mpr hs⟩, rfl⟩
    _ = 3 := by rw [card_powersetCard, card_compl, Fintype.card_fin, x.property]; decide

theorem connected : petersen.Connected := by
  refine (SimpleGraph.connected_iff _).mpr
    ⟨?_, Fintype.card_pos_iff.mp (by rw [order]; decide)⟩
  intro x y
  by_cases hd : Disjoint x.val y.val
  · exact ((adjacent x y).mpr (subset_compl_iff_disjoint_left.mpr hd)).reachable
  have hs : 2 ≤ (x.val ∪ y.val)ᶜ.card := by
    have hh := card_union_add_card_inter x.val y.val
    have hpos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
    rw [x.property, y.property] at hh
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨z, hz, hcard⟩ := exists_subset_card_eq hs
  have hdis := subset_compl_iff_disjoint_left.mp hz
  have hxz : petersen.Adj x ⟨z, hcard⟩ :=
    (adjacent _ _).mpr (subset_compl_iff_disjoint_left.mpr
      (hdis.mono_left subset_union_left))
  have hyz : petersen.Adj y ⟨z, hcard⟩ :=
    (adjacent _ _).mpr (subset_compl_iff_disjoint_left.mpr
      (hdis.mono_left subset_union_right))
  exact hxz.reachable.trans hyz.symm.reachable

theorem power : ManyFactors → PetersenPowers := by
  intro h ε hε
  obtain ⟨r₀, hr₀⟩ := h 1 (1/2) (by norm_num) (by norm_num) (by norm_num) ε hε
  refine ⟨max r₀ 10, fun r hr => ?_⟩
  have hr' : (10:ℝ) ≤ r := by exact_mod_cast (le_of_max_le_right hr : 10 ≤ r)
  have he : (∑ _i : Fin r, (3:ℕ)) = 3*r := by simp [Nat.mul_comm]
  rw [← he]
  refine hr₀ r (le_of_max_le_left hr) (fun _ => PairVertex) (fun _ => petersen)
    (fun _ => 3) (fun _ => connected) (fun _ => by decide) (fun _ => degree) ?_ ?_
  · intro i
    rw [order, Real.rpow_one]
    norm_num
    exact le_of_max_le_right hr
  · intro i
    rw [he, show (1:ℝ)-1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    push_cast
    linarith

end PermutationDecompositions.Petersen
