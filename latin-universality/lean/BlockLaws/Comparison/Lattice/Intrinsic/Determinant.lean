module

public import BlockLaws.Comparison.Lattice.Intrinsic.Chart

@[expose] public section

namespace BlockLaws.Comparison.Lattice.Intrinsic
open Matrix Finset

noncomputable section

variable {n D i j k : ℕ} {U : Frame D} {G : Submodule ℤ (Mark D)}
    {A : Array3 n D} {s : Sizes i} {t : Sizes j} {u : Sizes k}

def cellsEquiv (D i j k : ℕ) : (Fin D × Cell i j k) ≃ Block D i j k :=
  ⟨fun p => slot p.1 p.2,fun b => (b.1.1,cell b),fun _ => rfl,fun _ => rfl⟩

/-- Apply the same matrix to each mark in a free table. -/
def expand (R : RMatrix D) : Matrix (Block D i j k) (Block D i j k) ℝ :=
  reindex (cellsEquiv D i j k) (cellsEquiv D i j k) (blockDiagonal fun _ => R)

theorem expand_slot (R : RMatrix D) (b : Block D i j k) (d : Fin D) (c : Cell i j k) :
    expand R b (slot d c) = if cell b=c then R b.1.1 d else 0 := rfl

theorem expand_mulVec (R : RMatrix D) (x : RBlock D i j k) :
    (expand R).mulVec x = axis R x := by
  funext b
  change (∑ b', expand R b b' * x b') = _
  rw [sum_cells,sum_comm]
  simp [expand_slot,ite_mul,axis]

theorem expand_det (R : RMatrix D) (i j k : ℕ) :
    (expand (i := i) (j := j) (k := k) R).det = R.det^(i*j*k) := by
  rw [expand,det_reindex_self,det_blockDiagonal]
  simp [Cell,mul_assoc]

theorem congruence (U : Frame D) (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k) :
    V (U.array A) s t u = expand U.basis * V A s t u * expand U.basisᵀ := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [U.action,← mulVec_mulVec,← mulVec_mulVec,expand_mulVec,expand_mulVec]

theorem physical_det (U : Frame D) (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k) :
    (V (U.array A) s t u).det = (U.basis.det^(i*j*k))^2 * (V A s t u).det := by
  rw [congruence,det_mul,det_mul,expand_det,expand_det,det_transpose]
  ring

theorem physical_det_pos (U : Frame D) (hv : 0 < (V A s t u).det) :
    0 < (V (U.array A) s t u).det := by
  rw [physical_det]
  have h := U.unit.ne_zero
  exact mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ h)) hv

theorem Realizes.sqrt_det (h : Realizes U G) (A : Array3 n D)
    (s : Sizes i) (t : Sizes j) (u : Sizes k) :
    Real.sqrt (V (U.array A) s t u).det =
      (G.toAddSubgroup.index:ℝ)^(i*j*k) * Real.sqrt (V A s t u).det := by
  rw [physical_det,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_pow,h.det]

end
end BlockLaws.Comparison.Lattice.Intrinsic
