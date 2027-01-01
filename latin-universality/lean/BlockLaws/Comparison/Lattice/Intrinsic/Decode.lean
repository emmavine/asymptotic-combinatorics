module

public import BlockLaws.Comparison.Lattice.Intrinsic.Family

@[expose] public section

namespace BlockLaws.Comparison.Lattice.Intrinsic
open Finset

noncomputable section

variable {n D Λ : ℕ} {A : Array3 n D} {l : Mark D} {U : Frame D}
    {G : Submodule ℤ (Mark D)} {v : Mark D} {K : ℝ}

/-- The value outside the range is only used to take finite upper bounds. -/
def decode (U : Frame D) (v : Mark D) : Mark D := by
  classical
  exact if h : ∃ t, U.map t = v then h.choose else 0

def decoded (U : Frame D) (A : Array3 n D) : Array3 n D :=
  fun x y z => decode U (A x y z)

theorem Realizes.map_decode (h : Realizes U G) (hv : v ∈ G) :
    U.map (decode U v) = v := by
  rw [decode,dif_pos (h.preimage hv)]
  exact (h.preimage hv).choose_spec

theorem Realizes.decode_map (h : Realizes U G) (x : Mark D) :
    decode U (U.map x) = x := U.injective (h.map_decode (h.mem x))

theorem Realizes.decode_zero (h : Realizes U G) : decode U 0 = 0 := by
  simpa only [map_zero] using h.decode_map 0

theorem Realizes.array (h : Realizes U G) (ha : ∀ x y z, A x y z ∈ G) :
    U.array (decoded U A) = A := by
  funext x y z
  exact h.map_decode (ha x y z)

theorem mark_positive (hv : v ≠ 0) : 0 < BlockLaws.weight v := by
  by_contra! h
  apply hv
  funext d
  have hh := (component_le v d).trans h
  have hz : (v d : ℝ) = 0 := abs_nonpos_iff.mp hh
  exact_mod_cast hz

/-- A common distortion bound for all possible bases and marks in the box. -/
theorem decode_bound (D Λ : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (F : Family D Λ) (v : Mark D), v ∈ box D Λ →
      BlockLaws.weight (decode F.frame v) ≤ K * BlockLaws.weight v := by
  let : Finite (box D Λ) := box_finite D Λ
  let f := fun p : Family D Λ × (box D Λ) =>
    BlockLaws.weight (decode p.1.frame p.2.val) / BlockLaws.weight p.2.val
  obtain ⟨K,hK⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro F v hv
  by_cases hz : v = 0
  · subst v
    rw [F.realizes.decode_zero]
    simp [BlockLaws.weight]
  · apply (div_le_iff₀ (mark_positive hz)).mp
    exact (hK (show f (F,⟨v,hv⟩) ∈ Set.range f from ⟨_,rfl⟩)).trans (le_max_right _ _)

theorem decoded_bounded (hK : 1 ≤ K) (F : Family D Λ)
    (h : ∀ v ∈ box D Λ, BlockLaws.weight (decode F.frame v) ≤ K * BlockLaws.weight v)
    (ha : Bounded A Λ) : Bounded (decoded F.frame A) (K*Λ) := by
  have hh (x y z : Fin n) : BlockLaws.weight (decoded F.frame A x y z) ≤
      K * BlockLaws.weight (A x y z) := h _ (in_box ha x y z)
  have hk := zero_le_one.trans hK
  refine ⟨fun y z => ?_,fun x z => ?_,fun x y => ?_⟩
  · apply (sum_le_sum (fun x _ => hh x y z)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ha.1 y z) hk
  · apply (sum_le_sum (fun y _ => hh x y z)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ha.2.1 x z) hk
  · apply (sum_le_sum (fun z _ => hh x y z)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ha.2.2 x y) hk

theorem decoded_lines (hn : 0 < n) (h : Realizes U G) (ha : ∀ x y z, A x y z ∈ G)
    (hl : Lines A l) : U.map (decode U l) = l ∧ Lines (decoded U A) (decode U l) := by
  have h₁ (y z : Fin n) : ∑ x, A x y z = l := by ext d; simpa using hl.1 y z d
  have h₂ (x z : Fin n) : ∑ y, A x y z = l := by ext d; simpa using hl.2.1 x z d
  have h₃ (x y : Fin n) : ∑ z, A x y z = l := by ext d; simpa using hl.2.2 x y d
  have hmem : l ∈ G := by
    rw [← h₁ ⟨0,hn⟩ ⟨0,hn⟩]
    exact G.sum_mem fun x _ => ha x _ _
  have hu := h.map_decode hmem
  have hv (x y z : Fin n) : U.map (decoded U A x y z) = A x y z := h.map_decode (ha x y z)
  refine ⟨hu,fun y z d => ?_,fun x z d => ?_,fun x y d => ?_⟩
  · have hh : ∑ x, decoded U A x y z = decode U l := U.injective (by
      simp only [map_sum,hv,hu,h₁])
    simpa using congrFun hh d
  · have hh : ∑ y, decoded U A x y z = decode U l := U.injective (by
      simp only [map_sum,hv,hu,h₂])
    simpa using congrFun hh d
  · have hh : ∑ z, decoded U A x y z = decode U l := U.injective (by
      simp only [map_sum,hv,hu,h₃])
    simpa using congrFun hh d

end
end BlockLaws.Comparison.Lattice.Intrinsic
