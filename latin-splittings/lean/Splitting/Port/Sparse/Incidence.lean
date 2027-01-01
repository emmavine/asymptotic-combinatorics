module

/- Adapted from ProperPlex/Sparse/Incidence.lean of the library ProperPlex. -/

public import Splitting.Port.CellBounds.Main

/-! # Isolated active incidences on a set of letters -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier.Sparse

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w M : ℕ} [NeZero M] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V M}

theorem touch_degree (hl : LinearTriples A) (L : Finset V) {v : V} (hv : v ∉ L) :
    ((touching A L).filter fun e => v ∈ A e).card ≤ L.card := by
  have hc : (touching A L).filter (fun e => v ∈ A e) ⊆
      L.biUnion (fun u => (star A v).filter fun e => u ∈ A e) := by
    intro e he
    obtain ⟨hl, hm⟩ := mem_filter.mp he
    obtain ⟨u, hu, he⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_star.mpr hm, mem_star.mp he⟩⟩
  apply (card_le_card hc).trans
  apply card_biUnion_le.trans
  simpa [codegree] using sum_le_sum (s := L) fun u hu => hl v u (by rintro rfl; contradiction)

/-- Active cells containing v and no other letter of L. -/
def isolated (A : E → Finset V) (X L : Finset V) (v : V) : Finset E :=
  (star A v ∩ active A X) \ touching A (L.erase v)

theorem mem_isolated {e : E} {v : V} :
    e ∈ isolated A X L v ↔
      v ∈ A e ∧ e ∈ active A X ∧ ∀ u ∈ A e, u ≠ v → u ∉ L := by
  constructor
  · intro he
    obtain ⟨ha, hn⟩ := mem_sdiff.mp he
    obtain ⟨hv, hx⟩ := mem_inter.mp ha
    exact ⟨mem_star.mp hv, hx, fun u hu hne hl =>
      hn (mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hne, hl⟩, mem_star.mpr hu⟩)⟩
  · rintro ⟨hv, hx, hh⟩
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_star.mpr hv, hx⟩, fun h => ?_⟩
    obtain ⟨u, hu, he⟩ := mem_biUnion.mp h
    exact hh u (mem_star.mp he) (mem_erase.mp hu).1 (mem_erase.mp hu).2

theorem isolated_disjoint (A : E → Finset V) (X L : Finset V) :
    (↑L : Set V).PairwiseDisjoint (isolated A X L) := by
  intro v _ u hu hne
  exact disjoint_left.mpr fun _ he hf =>
    (mem_isolated.mp he).2.2 _ (mem_isolated.mp hf).1 hne.symm hu

theorem isolated_card (hg : Geometry A n ρ q w) (X L : Finset V) (v : V) :
    ρ ≤ (isolated A X L v).card + X.card + L.card := by
  have hs : star A v ⊆ isolated A X L v ∪ (star A v \ active A X) ∪
      (touching A (L.erase v)).filter (fun e => v ∈ A e) := by
    intro e he
    by_cases ht : e ∈ touching A (L.erase v)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, mem_star.mp he⟩)
    by_cases ha : e ∈ active A X
    · exact mem_union_left _ (mem_union_left _
        (mem_sdiff.mpr ⟨mem_inter.mpr ⟨he, ha⟩, ht⟩))
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨he, ha⟩))
  rw [← hg.reg v]
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add_left (linear_star_loss hg.three hg.linear X v) _))
    ((touch_degree hg.linear _ (notMem_erase v L)).trans (card_le_card (erase_subset _ _)))

theorem isolated_many (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hx : X.card ≤ r ^ 24) (hl : 24 * L.card ≤ n) (v : V) :
    (n : ℝ) / 4 ≤ (isolated A X L v).card := by
  have h₁ := isolated_card hg X L v
  have h₂ := hs.pow_budget (by have := hs.large; omega : 24 ≤ r) (by decide : 24 < 1000)
  have h₃ := hg.degree_lo
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show n ≤ (isolated A X L v).card * 4 by omega)

end ProperPlex.Fourier.Sparse

end
