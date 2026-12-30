module

public import RainbowMatchings.Read.Blocks
public import NearTransversals.Orderings

@[expose] public section

/-! Orders of tiles and injectivity in the two alphabets. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model Reading Function

namespace Packing

variable {n j m : ℕ} {s : Fin n} {v : Fin j → Tile n}

def Valid (s : Fin n) (e : Tile n) : Prop := e.1 < e.2.1 ∧ e.2.2 ≠ s

theorem mem {F : Finset (Tile n)} :
    F ∈ packings s j ↔ F.card = j ∧ (∀ e ∈ F, Valid s e) ∧ (F : Set (Tile n)).Pairwise compatible := by
  simp [packings,Valid,mem_powersetCard]

theorem occurs (v : Fin j → Tile n) (i : Fin j) : v i ∈ unordered v :=
  mem_image_of_mem _ (mem_univ i)

theorem vertex_mem (v : Fin j → Tile n) (i : Fin j) (r : Fin 2) :
    vertices v (i,r) ∈ ends (v i) := by
  unfold vertices
  fin_cases r <;> simp [ends]

theorem vertex_of_mem (v : Fin j → Tile n) (i : Fin j) {a : Fin n} (ha : a ∈ ends (v i)) :
    ∃ r : Fin 2, vertices v (i,r) = a := by
  simp only [ends,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

theorem forward (hv : unordered v ∈ packings s j) :
    (∀ i, Valid s (v i)) ∧ Injective (vertices v) ∧ Injective (labels v) := by
  obtain ⟨hc,ha,hp⟩ := mem.mp hv
  have hi := (unordered_card v).mp hc
  refine ⟨fun i => ha _ (occurs v i),?_,?_⟩
  · rintro ⟨i,r⟩ ⟨k,t⟩ he
    by_cases h : i = k
    · subst k
      have hl := (ha _ (occurs v i)).1
      fin_cases r <;> fin_cases t
      · rfl
      · exact False.elim (hl.ne he)
      · exact False.elim (hl.ne he.symm)
      · rfl
    · have hd := (hp (occurs v i) (occurs v k) (hi.ne h)).1
      exact False.elim (disjoint_left.mp hd (vertex_mem v i r) (he.symm ▸ vertex_mem v k t))
  · intro i k he
    by_contra h
    exact (hp (occurs v i) (occurs v k) (hi.ne h)).2 he

theorem reverse (ha : ∀ i, Valid s (v i)) (hx : Injective (vertices v)) (hc : Injective (labels v)) :
    unordered v ∈ packings s j := by
  apply mem.mpr
  refine ⟨(unordered_card _).mpr (fun i k he => hc (congrArg (fun e => e.2.2) he)),?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ha i
  · intro a hu b hw hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw
    refine ⟨disjoint_left.mpr ?_,fun h => hne (congrArg v (hc h))⟩
    intro x h₁ h₂
    obtain ⟨r,hr⟩ := vertex_of_mem v i h₁
    obtain ⟨t,ht⟩ := vertex_of_mem v k h₂
    exact hne (congrArg v (congrArg Prod.fst (hx (hr.trans ht.symm))))

end Packing

end

end RainbowMatchings
