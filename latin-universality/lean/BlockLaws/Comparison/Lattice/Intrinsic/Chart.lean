module

public import BlockLaws.Comparison.Lattice.Intrinsic.Statement

@[expose] public section

namespace BlockLaws.Comparison.Lattice.Intrinsic
open Matrix

noncomputable section

variable {D i j k : ℕ} {G : Submodule ℤ (Mark D)} {U : Frame D}

structure Realizes (U : Frame D) (G : Submodule ℤ (Mark D)) : Prop where
  range : U.map.range = G.toAddSubgroup
  det : |U.basis.det| = G.toAddSubgroup.index

theorem finite_index (h : Module.finrank ℤ G = D) : 0 < G.toAddSubgroup.index := by
  have hh : Module.finrank ℤ G = Module.finrank ℤ (Mark D) := by
    simpa [Mark] using h
  have : Finite (Mark D ⧸ G) := G.finiteQuotientOfFreeOfRankEq hh
  exact Nat.card_pos (α := Mark D ⧸ G)

/-- Full rank gives an integral basis whose absolute determinant is the
    index of the lattice. Both finiteness and the determinant are over Z. -/
theorem exists_frame (h : Module.finrank ℤ G = D) : ∃ U, Realizes U G := by
  let e : Mark D ≃ₗ[ℤ] G := (Module.finBasisOfFinrankEq ℤ G h).equivFun.symm
  let f : Mark D →ₗ[ℤ] Mark D := G.subtype.comp (e : Mark D →ₗ[ℤ] G)
  let R := LinearMap.toMatrix' f
  let B : RMatrix D := R.map fun x => (x:ℝ)
  have hc : R.det.natAbs = G.toAddSubgroup.index := by
    unfold R
    rw [LinearMap.det_toMatrix']
    exact G.natAbs_det_equiv e
  have hb : |B.det| = (G.toAddSubgroup.index:ℝ) := by
    unfold B
    rw [← Int.cast_det,← hc,Nat.cast_natAbs,Int.cast_abs]
  have hu : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    apply abs_pos.mp
    rw [hb]
    exact_mod_cast finite_index h
  have he (v : Mark D) : realMark (f v) = B.mulVec (realMark v) := by
    funext d
    have hh := (Int.castRingHom ℝ).map_mulVec R v d
    rw [show R.mulVec v = f v from LinearMap.toMatrix'_mulVec f v] at hh
    exact hh
  refine ⟨⟨f.toAddMonoidHom,B,hu,he⟩,?_,hb⟩
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact (e v).property
  · intro hx
    refine ⟨e.symm ⟨x,hx⟩,?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)

theorem Realizes.mem (h : Realizes U G) (v : Mark D) : U.map v ∈ G := by
  change U.map v ∈ G.toAddSubgroup
  rw [← h.range]
  exact ⟨v,rfl⟩

theorem Realizes.preimage (h : Realizes U G) {v : Mark D} (hv : v ∈ G) :
    ∃ x, U.map x = v := by
  change v ∈ G.toAddSubgroup at hv
  rw [← h.range] at hv
  exact hv

theorem Realizes.grid (h : Realizes U G) (x : Output D i j k) :
    OnGrid U x ↔ ∀ c, marks x c ∈ G := by
  constructor
  · rintro ⟨y,rfl⟩ c
    exact h.mem (marks y c)
  · intro hx
    choose y hy using fun c => h.preimage (hx c)
    exact ⟨assemble y,marks_ext hy⟩

end
end BlockLaws.Comparison.Lattice.Intrinsic
