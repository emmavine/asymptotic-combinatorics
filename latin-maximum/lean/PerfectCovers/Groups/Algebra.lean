module

public import PerfectCovers.Groups.Skeleton

@[expose] public section

/-! Transporting translations along bijections and recovering the Latin property. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ} {A : Square n} {G : Type} [AddCommGroup G]

theorem Isotope.latin (h : Isotope A) : IsLatin A := by
  obtain ⟨H,hH,a,b,c,hc⟩ := h
  let _ : AddCommGroup H := hH
  constructor
  · intro i
    let e := (b.trans (Equiv.addLeft (a i))).trans c.symm
    have he : (fun j => A i j) = e := by
      funext j
      exact c.injective ((hc i j).trans (c.apply_symm_apply _).symm)
    rw [he]
    exact e.bijective
  · intro j
    let e := (a.trans (Equiv.addRight (b j))).trans c.symm
    have he : (fun i => A i j) = e := by
      funext i
      exact c.injective ((hc i j).trans (c.apply_symm_apply _).symm)
    rw [he]
    exact e.bijective

theorem Admissible.latin (h : Admissible A) : IsLatin A := h.isotope.latin

namespace Groups

theorem latin_law : LatinLaw := fun _ _ h => h.latin

theorem same_sum (a b : Fin n ≃ G) : ∑ i, a i = ∑ i, b i := by
  exact Fintype.sum_equiv (a.trans b.symm) _ _ fun i => (b.apply_symm_apply _).symm

def translation (a : Fin n ≃ G) (s : G) : Equiv.Perm (Fin n) :=
  (a.trans (Equiv.addRight s)).trans a.symm

theorem translation_label (a : Fin n ≃ G) (s : G) (i : Fin n) :
    a (translation a s i) = a i + s := a.apply_symm_apply _

theorem translation_to (a : Fin n ≃ G) (i j : Fin n) :
    translation a (a j - a i) i = j := by
  apply a.injective
  rw [translation_label]
  abel

theorem action (a b c : Fin n ≃ G) (hc : ∀ i j, c (A i j) = a i + b j)
    (s t : G) (i j : Fin n) :
    A (translation a s i) (translation b t j) = translation c (s+t) (A i j) := by
  apply c.injective
  rw [hc,translation_label,translation_label,translation_label,hc]
  abel

end Groups

end

end PerfectCovers
