module

public import SpectralFactors.Trees.Balls

@[expose] public section

/-! Smallest witnesses for failure of edge expansion. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Trees

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}
variable [Fintype V]

/-- A smallest bad side is connected and has large internal minimum degree. -/
theorem witness (h : Simple G) (hu : Carried G U) {b : ℝ} (hf : ¬Expands G U b) :
    ∃ S ⊆ U, S.card ≤ (U \ S).card ∧ (cut G S).card < b * S.card ∧
      Joined (nbr G) S ∧ ∀ x ∈ S, (deg G x : ℝ) < 2 * (nbr G x ∩ S).card + b := by
  rw [expands_small h hu] at hf
  push Not at hf
  let Bad (S : Finset V) := S.card ≤ (U \ S).card ∧ (cut G S).card < b * S.card
  have hn : (U.powerset.filter Bad).Nonempty := by
    obtain ⟨S,hs,hc,hl⟩ := hf
    exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,hc,hl⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image _ Finset.card hn
  obtain ⟨hs,hc,hl⟩ := mem_filter.mp hS
  have hsu := mem_powerset.mp hs
  have hpos : S.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hl
    simp at hl
    exact (Nat.cast_nonneg _).not_gt hl
  have minor (P : Finset V) (hp : P ⊆ S) (ht : P ≠ S) :
      b * P.card ≤ (cut G P).card := by
    have hlt : P.card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hp,ht⟩)
    have hsize : P.card ≤ (U \ P).card :=
      hlt.le.trans (hc.trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) hp)))
    by_contra! hbad
    exact (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr (hp.trans hsu),hsize,hbad⟩)).not_gt hlt
  refine ⟨S,hsu,hc,hl,⟨hpos,?_⟩,?_⟩
  · intro P hp hne ht
    by_contra! hd
    have hneq : S \ P ≠ S := by
      obtain ⟨x,hx⟩ := hne
      exact fun he => (mem_sdiff.mp (show x ∈ S \ P by rw [he]; exact hp hx)).2 hx
    have hcut := cut_union (S:=P) (T:=S \ P) h sdiff_disjoint.symm hd
    rw [union_sdiff_of_subset hp] at hcut
    have hbound := add_le_add (minor P hp ht) (minor _ sdiff_subset hneq)
    rw [← mul_add, ← Nat.cast_add, ← Nat.cast_add, ← hcut, Nat.add_comm,
      card_sdiff_add_card_eq_card hp] at hbound
    exact hl.not_ge hbound
  · intro x hx
    have ht : S.erase x ≠ S := fun he => notMem_erase x S (he.symm ▸ hx)
    have hbound := minor _ (erase_subset x S) ht
    have he : ((cut G (S.erase x)).card : ℝ) + deg G x =
        (cut G S).card + 2 * (nbr G x ∩ S).card := by exact_mod_cast cut_erase h hx
    have hnum : ((S.erase x).card : ℝ) + 1 = S.card := by
      exact_mod_cast card_erase_add_one hx
    linarith only [he,hl,hbound,congrArg (b * ·) hnum]

end Trees

end

end SpectralFactors
