module

public import LatinPlexes.Upper.Cells

@[expose] public section

/-! The two deficient labels recover a marked cell. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Upper

variable {n : ℕ}

theorem erase_eq {L : Square n} {S T : Finset (Cell n)} {r : ℕ}
    (hs : S ∈ plexes L r (r*n)) (ht : T ∈ plexes L r (r*n))
    {a b : Cell n} (ha : a ∈ S) (hb : b ∈ T) (h : S.erase a = T.erase b) :
    a = b ∧ S = T := by
  have same (i : Fin 3) : label L i a = label L i b := by
    rw [← erase_degree hs ha,h]
    exact (erase_degree ht hb _ _).mpr rfl
  have he : a = b := Prod.ext (same 0) (same 1)
  exact ⟨he,by rw [← insert_erase ha,h,he,insert_erase hb]⟩

theorem deletion (L : Square n) (r : ℕ) :
    full L r * (r*n) ≤ count L r (r*n-1) := by
  let F := plexes L r (r*n)
  let pairs := F.sigma fun S => S
  have he : pairs.card = full L r * (r*n) := by
    rw [card_sigma]
    calc
      _ = ∑ _S ∈ F, r*n := sum_congr rfl fun S h => (mem.mp h).1
      _ = _ := by simp [full,count,F]
  rw [← he]
  refine card_le_card_of_injOn (fun p => p.1.erase p.2) ?_ ?_
  · rintro ⟨S,a⟩ hx
    obtain ⟨hs,ha⟩ := mem_sigma.mp hx
    obtain ⟨hc,hd⟩ := mem.mp hs
    refine mem.mpr ⟨(card_erase_of_mem ha).trans (congrArg (· - 1) hc),?_⟩
    intro i x
    unfold degree
    rw [filter_erase]
    exact card_erase_le.trans (hd i x)
  · rintro ⟨S,a⟩ hx ⟨T,b⟩ hy h
    obtain ⟨hs,ha⟩ := mem_sigma.mp hx
    obtain ⟨ht,hb⟩ := mem_sigma.mp hy
    obtain ⟨rfl,rfl⟩ := erase_eq hs ht ha hb h
    rfl

end Upper

end

end LatinPlexes
