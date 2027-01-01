module

public import ProperPlex.Choice.Detect

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

noncomputable section

variable {ι E V : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [DecidableEq V]
  {M l : ℕ} [NeZero M] {A : E → Finset V} {D : Finset E} {δ : ι → E → ℝ}
  {K U : ℝ} {u : ι → ℝ}

/-- Simultaneous correction along all directions, vanishing on the reserved cells
and with zero sum at every letter. The target need only satisfy the short integer tests. -/
theorem correction (hK : 0 < K) (hU : 0 < U)
    (huM : U ≤ (M : ℝ)) (hM : 2 * Fintype.card ι * U ≤ (M : ℝ))
    (hsize : M ^ Fintype.card ι < 2 ^ l) (hv : ∀ i, ∃ z : ℤ, (M : ℝ) * u i = z)
    (h : Compatible A D δ K U u) :
    ∃ w : E → ℝ, (∀ e ∉ D, w e = 0) ∧ (∀ v, starSum A w v = 0) ∧
      (∀ e, |w e| ≤ 4 * (l : ℝ)^2 / K) ∧
      ∀ i, ∃ z : ℤ, |(∑ e, w e * δ i e) - u i - z| ≤ 8 * (l : ℝ)^2 / U := by
  have hm : 0 < (M : ℝ) := hU.trans_le huM
  have he : 1 / (2 * M : ℝ) ≤ 1 / U := by
    gcongr
    linarith
  have hM' : (Fintype.card ι : ℝ) * U * (1/(2*M : ℝ)) ≤ 1/4 := by
    field_simp
    linarith
  obtain ⟨w, hw, hw', he'⟩ :=
    simultaneous (by positivity) (by positivity) hU le_rfl he hM' hsize hv (detects A D δ hK h)
  refine ⟨w,hw.1,hw.2,fun e => ?_,fun i => ?_⟩
  · refine (hw' e).trans_eq ?_
    push_cast
    ring
  · obtain ⟨z,hz⟩ := he' i
    refine ⟨z,hz.trans_eq ?_⟩
    push_cast
    ring

end

end ProperPlex.Transfer
