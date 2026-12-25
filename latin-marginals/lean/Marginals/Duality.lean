module

public import Marginals.Statement

@[expose] public section

/-! # Duality: a point not beaten by any linear form is a mixture -/

namespace Marginals

/-- Separation in finite dimension: if every linear form `l` takes on some `P x` a value at least
`l w`, then `w` is the mean of the points `P x` for some probability weights. -/
theorem exists_weights {ι E : Type*} [Fintype ι] [Fintype E] (P : ι → E → ℝ) (w : E → ℝ)
    (h : ∀ l : E → ℝ, ∃ x, ∑ e, l e * w e ≤ ∑ e, l e * P x e) :
    ∃ p : ι → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ ∀ e, ∑ x, p x * P x e = w e := by
  classical
  let T : (ι → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun p e => ∑ x, p x * P x e
      map_add' := fun p q => by ext e; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c p => by ext e; simp [mul_assoc, Finset.mul_sum] }
  have hconv : Convex ℝ (T '' stdSimplex ℝ ι) := (convex_stdSimplex ℝ ι).linear_image T
  have hcomp : IsCompact (T '' stdSimplex ℝ ι) :=
    (isCompact_stdSimplex ℝ ι).image T.continuous_of_finiteDimensional
  by_cases hw : w ∈ T '' stdSimplex ℝ ι
  · obtain ⟨p, hp, rfl⟩ := hw
    exact ⟨p, hp.1, hp.2, fun e => rfl⟩
  · exfalso
    obtain ⟨f, u, hfu, huw⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hw
    have hf : ∀ v : E → ℝ, f v = ∑ e, f (Pi.single e 1) * v e := by
      intro v
      have := LinearMap.pi_apply_eq_sum_univ (f : (E → ℝ) →ₗ[ℝ] ℝ) v
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
      rw [this]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    obtain ⟨x, hx⟩ := h fun e => f (Pi.single e 1)
    rw [← hf, ← hf] at hx
    have hmem : P x ∈ T '' stdSimplex ℝ ι := by
      refine ⟨Pi.single x 1, single_mem_stdSimplex ℝ x, ?_⟩
      ext e
      simp [T, Pi.single_apply]
    linarith [hfu _ hmem]

/-- A family whose mean is at least `v` has a member which is at least `v`. -/
theorem exists_ge_of_mean {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (v : ℝ)
    (h : (Fintype.card ι : ℝ) * v ≤ ∑ x, f x) : ∃ x, v ≤ f x := by
  have : ∑ _x : ι, v ≤ ∑ x, f x := by simpa using h
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty this
  exact ⟨x, hx⟩

end Marginals
