module

public import PlexMaximum.Statement
public import LatinPlexes.Upper.Cells

@[expose] public section

/-! A group obstruction obtained by counting the images of the three sets of labels. -/

namespace PlexMaximum.Groups

open LatinPlexes (Square Cell plexes label degree table full)
open Finset
open scoped Classical

noncomputable section

variable {n r : ℕ}

/-- For each of the three labels, every value occurs with the given multiplicity. -/
theorem product_labels {L : Square n} {S : Finset (Cell n)} (hs : S ∈ plexes L r (r*n))
    (i : Fin 3) {C : Type*} [CommMonoid C] (f : Fin n → C) :
    ∏ p ∈ S, f (label L i p) = (∏ x, f x)^r := by
  rw [← prod_fiberwise' S (label L i) f,← prod_pow]
  refine prod_congr rfl fun x _ => ?_
  rw [prod_const]
  change f x ^ degree L S i x = _
  rw [LatinPlexes.Upper.tight.mp hs]

/-- Every full plex satisfies the sum condition in the abelianization.
There is no lower bound on the index in this implication. -/
theorem group_necessity {r n : ℕ} {G : Type} [Group G] [Fintype G] (e : G ≃ Fin n)
    (hp : 0 < LatinPlexes.full (LatinPlexes.table e) r) : PlexMaximum.GroupCondition r G := by
  obtain ⟨S,hS⟩ := card_pos.mp hp
  let f (x : Fin n) : Group.Abelianization G := Group.Abelianization.of (e.symm x)
  let b := (∏ x, f x)^r
  have hc (p : Cell n) : f (label (table e) 2 p) =
      f (label (table e) 0 p) * f (label (table e) 1 p) := by
    change f (table e p.1 p.2) = f p.1 * f p.2
    simp only [f,table,Equiv.symm_apply_apply,map_mul]
  have hb : b = b * b := by
    calc
      b = ∏ p ∈ S, f (label (table e) 2 p) := (product_labels hS 2 f).symm
      _ = (∏ p ∈ S, f (label (table e) 0 p)) * (∏ p ∈ S, f (label (table e) 1 p)) := by
        simp only [hc,prod_mul_distrib]
      _ = b * b := congrArg₂ (· * ·) (product_labels hS 0 f) (product_labels hS 1 f)
  have he : b = 1 := mul_right_cancel (hb.symm.trans (one_mul b).symm)
  change (∏ g : G, Group.Abelianization.of g)^r = 1
  rw [← Equiv.prod_comp e.symm (fun g => Group.Abelianization.of g)]
  exact he

end

end PlexMaximum.Groups
