module

public import PlexMaximum.Groups.Estimate
public import PlexMaximum.Groups.Obstruction
public import PlexMaximum.Edits.Groups

@[expose] public section

/-! The relative group estimate applies to arbitrary abelian labellings. -/

namespace PlexMaximum.Groups

open LatinPlexes (Square table full fullScale)
open Finset
open scoped Classical

noncomputable section

variable {n r : ℕ}

/-- The sum condition in additive notation implies the product condition in the quotient. -/
theorem multiplicative_condition {G : Type} [AddCommGroup G] [Fintype (Multiplicative G)]
    (a : Fin n ≃ G) (hs : r • (∑ i, a i) = 0) : GroupCondition r (Multiplicative G) := by
  have he : (∏ x : Multiplicative G, x)^r = 1 := by
    rw [← Equiv.prod_comp (a.trans Multiplicative.ofAdd) (fun x => x)]
    exact congrArg Multiplicative.ofAdd hs
  change (∏ g : Multiplicative G, Group.Abelianization.of g)^r = 1
  rw [← map_prod,← map_pow,he,map_one]

/-- Row and column labels transport the cells to the table with the symbol labels. -/
theorem relabel_table {G : Type} [AddCommGroup G] {L : Square n} (a b c : Fin n ≃ G)
    (hc : ∀ i j, c (L i j) = a i + b j) :
    full L r = full (table (Multiplicative.toAdd.trans c.symm)) r := by
  refine Edits.full_relabel (a.trans c.symm) (b.trans c.symm) (Equiv.refl _) ?_
  intro i j
  change c.symm (c (c.symm (a i)) + c (c.symm (b j))) = L i j
  rw [c.apply_symm_apply,c.apply_symm_apply,← hc,c.symm_apply_apply]

theorem sharp_of_estimate (h : PlexMaximum.GroupEstimate r) : PlexMaximum.Sharp r := by
  intro ε he
  obtain ⟨N,hN,ht⟩ := h ε he
  refine ⟨N,hN,?_⟩
  intro n hn L hL
  obtain ⟨G,hG,a,b,c,hc,hs⟩ := hL
  let _ : AddCommGroup G := hG
  let e : Multiplicative G ≃ Fin n := Multiplicative.toAdd.trans c.symm
  let _ : Fintype (Multiplicative G) := Fintype.ofEquiv _ e.symm
  have hcard : Nat.card (Abelianization (Multiplicative G)) = n := by
    exact (Nat.card_congr (Group.Abelianization.equivOfComm (H := Multiplicative G)).symm.toEquiv).trans
      ((Nat.card_congr e).trans (by simp))
  have hh := ht n hn (Multiplicative G) e (multiplicative_condition a hs)
  rw [relabel_table a b c hc]
  simpa only [hcard,top,e] using hh

/-- All admissible isotopes attain the main term, uniformly at each fixed positive index. -/
theorem sharp {r : ℕ} (hr : 1 ≤ r) : PlexMaximum.Sharp r :=
  sharp_of_estimate (group_estimate hr)

end

end PlexMaximum.Groups
