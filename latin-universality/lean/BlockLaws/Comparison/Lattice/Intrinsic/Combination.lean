module

public import BlockLaws.Comparison.Lattice.Intrinsic.Decode

@[expose] public section

namespace BlockLaws.Comparison.Lattice.Intrinsic
open Finset

noncomputable section

variable {n D Λ : ℕ} {A : Array3 n D} {F : Family D Λ} {δ L : ℝ} {v : Mark D}

def axisMark (d : Fin D) : Mark D := fun e => if d=e then 1 else 0

/-- Each basis vector is a sum of integral multiples of decoded frequent marks. -/
theorem combination (F : Family D Λ) (d : Fin D) :
    ∃ (m : ℕ) (v : Fin m → Mark D) (c : Fin m → ℤ),
      (∀ a, v a ∈ F.val) ∧ ∑ a, c a • decode F.frame (v a) = axisMark d := by
  obtain ⟨m,c,v,hv⟩ := Submodule.mem_span_set'.mp (F.realizes.mem (axisMark d))
  refine ⟨m,fun a => (v a).val,c,fun a => (v a).property,F.frame.injective ?_⟩
  rw [map_sum,← hv]
  apply sum_congr rfl
  intro a _
  rw [map_zsmul,F.realizes.map_decode (Submodule.subset_span (v a).property)]

def ShortCombinations (F : Family D Λ) (L : ℝ) : Prop :=
  ∀ d : Fin D, ∃ (m : ℕ) (v : Fin m → Mark D) (c : Fin m → ℤ),
    (∀ a, v a ∈ F.val) ∧ (∑ a, |(c a : ℝ)|) ≤ L ∧
    ∑ a, c a • decode F.frame (v a) = axisMark d

theorem combination_bound (D Λ : ℕ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ F : Family D Λ, ShortCombinations F L := by
  choose m v c hv hc using fun p : Family D Λ × Fin D => combination p.1 p.2
  let f := fun p : Family D Λ × Fin D => ∑ a, |(c p a : ℝ)|
  obtain ⟨L,hL⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  intro F d
  exact ⟨m (F,d),v (F,d),c (F,d),hv (F,d),
    (hL (show f (F,d) ∈ Set.range f from ⟨_,rfl⟩)).trans (le_max_right _ _),hc (F,d)⟩

theorem occurrences_decode (ha : ∀ x y z, A x y z ∈ F.group) (hv : v ∈ F.group) :
    occurrences (decoded F.frame A) (decode F.frame v) = occurrences A v := by
  have hh (x y z : Fin n) : decoded F.frame A x y z = decode F.frame v ↔ A x y z = v := by
    constructor
    · intro h
      have hh := congrArg F.frame.map h
      rw [decoded,F.realizes.map_decode (ha x y z),F.realizes.map_decode hv] at hh
      exact hh
    · intro h
      rw [decoded,h]
  simp only [occurrences,hh]

theorem decoded_generates (ha : ∀ x y z, A x y z ∈ F.group) (hf : F.val = frequent A δ)
    (h : ShortCombinations F L) : Generates (decoded F.frame A) L δ := by
  intro d
  obtain ⟨m,v,c,hv,hl,hc⟩ := h d
  refine ⟨m,fun a => decode F.frame (v a),c,?_,hl,?_⟩
  · intro a
    rw [occurrences_decode ha (Submodule.subset_span (hv a))]
    change v a ∈ frequent A δ
    rw [← hf]
    exact hv a
  · intro e
    simpa [axisMark] using congrFun hc e

end
end BlockLaws.Comparison.Lattice.Intrinsic
