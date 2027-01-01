module

public import BlockLaws.Examples.Encoding

/-! # Three-column orthogonal arrays of strength two and index one -/

@[expose] public section

namespace BlockLaws.Examples

open Finset
noncomputable section

/-- Each ordered pair occurs in exactly one row of each two-column projection. -/
structure OrthogonalArray (n : ℕ) where
  first : Fin (n ^ 2) → Fin n
  second : Fin (n ^ 2) → Fin n
  third : Fin (n ^ 2) → Fin n
  xy : Function.Bijective (fun a => (first a, second a))
  xz : Function.Bijective (fun a => (first a, third a))
  yz : Function.Bijective (fun a => (second a, third a))

variable {n : ℕ}

def OrthogonalArray.contains (A : OrthogonalArray n) : Ternary n :=
  fun x y z => ∃ a, A.first a = x ∧ A.second a = y ∧ A.third a = z

/-- Count actual rows with multiplicity. -/
def OrthogonalArray.entries (A : OrthogonalArray n) : Array3 n 1 :=
  fun x y z _ => ∑ a, if A.first a = x ∧ A.second a = y ∧ A.third a = z then 1 else 0

theorem OrthogonalArray.determined (A : OrthogonalArray n) : Determined A.contains := by
  constructor
  · intro x y
    obtain ⟨a, ha⟩ := A.xy.surjective (x, y)
    obtain ⟨hx, hy⟩ := Prod.mk.inj ha
    refine ⟨A.third a, ⟨a, hx, hy, rfl⟩, ?_⟩
    rintro z ⟨b, hb, hc, rfl⟩
    exact congrArg A.third (A.xy.injective (Prod.ext (hb.trans hx.symm) (hc.trans hy.symm)))
  · intro x z
    obtain ⟨a, ha⟩ := A.xz.surjective (x, z)
    obtain ⟨hx, hz⟩ := Prod.mk.inj ha
    refine ⟨A.second a, ⟨a, hx, rfl, hz⟩, ?_⟩
    rintro y ⟨b, hb, rfl, hc⟩
    exact congrArg A.second (A.xz.injective (Prod.ext (hb.trans hx.symm) (hc.trans hz.symm)))
  · intro y z
    obtain ⟨a, ha⟩ := A.yz.surjective (y, z)
    obtain ⟨hy, hz⟩ := Prod.mk.inj ha
    refine ⟨A.first a, ⟨a, rfl, hy, hz⟩, ?_⟩
    rintro x ⟨b, rfl, hb, hc⟩
    exact congrArg A.first (A.yz.injective (Prod.ext (hb.trans hy.symm) (hc.trans hz.symm)))

theorem OrthogonalArray.entries_eq (A : OrthogonalArray n) :
    A.entries = indicator A.contains := by
  classical
  funext x y z d
  by_cases h : A.contains x y z
  · obtain ⟨a, hx, hy, hz⟩ := h
    have ha : A.contains x y z := ⟨a, hx, hy, hz⟩
    rw [entries, sum_eq_single_of_mem a (mem_univ _)]
    · simp [indicator, ha, hx, hy, hz]
    · intro b _ hne
      refine if_neg (fun hb => hne (A.xy.injective ?_))
      exact Prod.ext (hb.1.trans hx.symm) (hb.2.1.trans hy.symm)
  · simp only [indicator, if_neg h, entries]
    exact sum_eq_zero fun a _ => if_neg (fun ha => h ⟨a, ha⟩)

theorem OrthogonalArray.encoded (A : OrthogonalArray n) : Encoded A.entries :=
  A.entries_eq.symm ▸ A.determined.encoded

end
end BlockLaws.Examples
