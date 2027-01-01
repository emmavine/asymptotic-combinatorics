module

public import BlockLaws.Comparison.Lattice.Intrinsic.Chart
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Set.Finite.Powerset

@[expose] public section

namespace BlockLaws.Comparison.Lattice.Intrinsic
open Finset

noncomputable section

variable {n D Λ : ℕ} {A : Array3 n D} {δ : ℝ} {v : Mark D}

def box (D Λ : ℕ) : Set (Mark D) :=
  Set.Icc (fun _ => -(Λ:ℤ)) (fun _ => (Λ:ℤ))

theorem box_finite (D Λ : ℕ) : (box D Λ).Finite := Set.finite_Icc _ _

/-- All full-rank choices of the frequent marks in the finite box. -/
def Family (D Λ : ℕ) :=
  {S : Set (Mark D) // S ⊆ box D Λ ∧ Module.finrank ℤ (Submodule.span ℤ S) = D}

instance familyFinite (D Λ : ℕ) : Finite (Family D Λ) := by
  have hh : {S : Set (Mark D) | S ⊆ box D Λ ∧ Module.finrank ℤ (Submodule.span ℤ S) = D}.Finite :=
    (box_finite D Λ).powerset.subset (fun _ h => h.1)
  exact hh

def Family.group (F : Family D Λ) := Submodule.span ℤ F.val

theorem Family.rank (F : Family D Λ) : Module.finrank ℤ F.group = D := F.property.2

def Family.frame (F : Family D Λ) : Frame D := Classical.choose (exists_frame F.rank)

theorem Family.realizes (F : Family D Λ) : Realizes F.frame F.group :=
  Classical.choose_spec (exists_frame F.rank)

theorem mark_nonneg (v : Mark D) : 0 ≤ BlockLaws.weight v :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem mark_le {L : ℝ} (h : Bounded A L) (x y z : Fin n) : BlockLaws.weight (A x y z) ≤ L :=
  (single_le_sum (f := fun z => BlockLaws.weight (A x y z))
    (fun z _ => mark_nonneg _) (mem_univ z)).trans (h.2.2 x y)

theorem component_le (v : Mark D) (d : Fin D) : |(v d : ℝ)| ≤ BlockLaws.weight v :=
  single_le_sum (f := fun d => |(v d : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ d)

theorem in_box (h : Bounded A Λ) (x y z : Fin n) : A x y z ∈ box D Λ := by
  have hh (d : Fin D) := abs_le.mp ((component_le (A x y z) d).trans (mark_le h x y z))
  constructor
  · intro d
    change -(Λ:ℤ) ≤ A x y z d
    exact_mod_cast (hh d).1
  · intro d
    change A x y z d ≤ (Λ:ℤ)
    exact_mod_cast (hh d).2

theorem occurs (hn : 0 < n) (hδ : 0 < δ) (hv : v ∈ frequent A δ) :
    ∃ x y z, A x y z = v := by
  by_contra! h
  have h₀ : occurrences A v = 0 := by simp [occurrences,h]
  change δ*(n:ℝ)^2 ≤ occurrences A v at hv
  rw [h₀,Nat.cast_zero] at hv
  exact (by positivity : 0 < δ*(n:ℝ)^2).not_ge hv

def familyOf (hn : 0 < n) (hδ : 0 < δ) (h : Bounded A Λ) (hg : FullRank A δ) :
    Family D Λ :=
  ⟨frequent A δ,fun _ hv => by
    obtain ⟨x,y,z,rfl⟩ := occurs hn hδ hv
    exact in_box h x y z,hg.1⟩

end
end BlockLaws.Comparison.Lattice.Intrinsic
