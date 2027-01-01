module

public import PlexMaximum.Rare.Lift.Basic

@[expose] public section

/-! Full diagonals, pairs of permutations, and projections of simple lifts. -/

namespace PlexMaximum.Rare.Lift

open Finset LatinPlexes
open NearTransversals (Entry Diagonal)
open scoped Classical

noncomputable section

variable {m n : ℕ}

def entryAt (p : Matching m) (i : Fin m) : Entry m := (i,p.1 i,p.2 i)

def diagram (p : Matching m) : Finset (Entry m) := univ.image (entryAt p)

theorem entry_mem (p : Matching m) (i : Fin m) : entryAt p i ∈ diagram p :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem entry_injective (p : Matching m) : Function.Injective (entryAt p) :=
  fun _ _ h => congrArg Prod.fst h

theorem diagram_card (p : Matching m) : (diagram p).card = m := by
  rw [diagram,card_image_of_injective _ (entry_injective p),card_univ,Fintype.card_fin]

theorem diagram_injective : Function.Injective (diagram (m:=m)) := by
  intro p q he
  have hh (i : Fin m) : entryAt p i = entryAt q i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (show entryAt p i ∈ diagram q by rw [← he]; exact entry_mem p i)
    have hij : j = i := congrArg Prod.fst hj
    subst j
    exact hj.symm
  exact Prod.ext (Equiv.ext fun i => congrArg (fun t => t.2.1) (hh i))
    (Equiv.ext fun i => congrArg (fun t => t.2.2) (hh i))

theorem diagram_exists {D : Finset (Entry m)} (hm : D.card = m) (hd : Diagonal D) :
    ∃ p : Matching m, diagram p = D := by
  have hrow : D.image Prod.fst = univ :=
    eq_univ_of_card _ ((hd.1.trans hm).trans (Fintype.card_fin m).symm)
  have hex (i : Fin m) : ∃ t ∈ D, t.1 = i :=
    mem_image.mp (show i ∈ D.image Prod.fst by rw [hrow]; exact mem_univ _)
  choose f hf hi using hex
  have hinj (a : Fin 3) : Function.Injective fun i => axis a (f i) := by
    intro i j h
    have h₁ := (Fibres.diagonal_iff D).mp hd a (hf i) (hf j) h
    exact (hi i).symm.trans ((congrArg Prod.fst h₁).trans (hi j))
  let perm (a : Fin 3) : Equiv.Perm (Fin m) :=
    Equiv.ofBijective (fun i => axis a (f i))
      ⟨hinj a,Finite.injective_iff_surjective.mp (hinj a)⟩
  let p : Matching m := (perm 1,perm 2)
  have he (i : Fin m) : entryAt p i = f i := Prod.ext (hi i).symm rfl
  refine ⟨p,eq_of_subset_of_card_le ?_ ?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [he]
    exact hf _
  · rw [diagram_card,hm]

/-- Every matching in the family is supported and has a simple projection. -/
def choices (L : Square n) : Finset (Matching (2*n)) :=
  univ.filter fun p => diagram p ∈ simple L 2 (2*n)

def projected (p : Matching (2*n)) : Finset (Cell n) := (diagram p).image cell

variable {L : Square n} {p : Matching (2*n)}

theorem chosen_simple (hp : p ∈ choices L) : diagram p ∈ simple L 2 (2*n) :=
  (mem_filter.mp hp).2

theorem projected_mem (hp : p ∈ choices L) : projected p ∈ plexes L 2 (2*n) :=
  Lifts.projection_mem (chosen_simple hp)

theorem support (hp : p ∈ choices L) (i : Fin (2*n)) :
    L (base i) (base (p.1 i)) = base (p.2 i) :=
  (Fibres.mem_lift.mp (Fibres.mem_simple.mp (chosen_simple hp)).1).2.2 _ (entry_mem p i)

theorem choices_eq (L : Square n) : (choices L).image diagram = simple L 2 (2*n) := by
  ext D
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact chosen_simple hp
  · intro hd
    obtain ⟨hc,hd',_⟩ := Fibres.mem_lift.mp (Fibres.mem_simple.mp hd).1
    obtain ⟨p,rfl⟩ := diagram_exists hc hd'
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩

theorem choices_card (L : Square n) :
    ((choices L).card:ℝ) = (full L 2:ℝ) * (2:ℝ)^(3*n) := by
  have h := Recovery.multiplicity L 2
  rw [← choices_eq,card_image_of_injective _ diagram_injective,show (2:ℕ).factorial = 2 by decide] at h
  exact_mod_cast h.symm

end

end PlexMaximum.Rare.Lift

