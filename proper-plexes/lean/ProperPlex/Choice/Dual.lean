module

public import ProperPlex.Choice.Envelope
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

noncomputable section

variable {V E : Type} (D : Finset E) (L : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (y : E → ℝ)

/-- The graph construction keeps the decomposition out of the domain of the functional. -/
theorem extend_cost {K : ℝ} (hK : 0 ≤ K) (hd : ∀ b, K ≤ ∑ e ∈ D, |y e - L b e|) :
    ∃ g : Envelope V E →ₗ[ℝ] ℝ, (∀ b t, g (0,b,t) = t*K) ∧
      ∀ x, |g x| ≤ cost D L y x := by
  obtain ⟨g,hg,hg'⟩ := exists_extension_of_le_sublinear
    ⟨hidden V E, functional V E K⟩ (cost D L y)
    (cost_smul D L y) (cost_add D L y) (bound_functional D L y hK hd)
  refine ⟨g,fun b t => hg ⟨(0,b,t),rfl⟩,fun x => abs_le.mpr ⟨?_,hg' x⟩⟩
  have hh := hg' (-x)
  rw [map_neg,cost_neg] at hh
  exact neg_le.mp hh

theorem dual_map {K : ℝ} (hK : 0 ≤ K) (hd : ∀ b, K ≤ ∑ e ∈ D, |y e - L b e|) :
    ∃ f : (E → ℝ) →ₗ[ℝ] ℝ,
      (∀ z, |f z| ≤ ∑ e ∈ D, |z e|) ∧ (∀ b, f (L b) = 0) ∧ f y = K := by
  obtain ⟨g,hg,hg'⟩ := extend_cost D L y hK hd
  let f := g.comp (LinearMap.inl ℝ (E → ℝ) ((V → ℝ) × ℝ))
  have hs (b : V → ℝ) (t : ℝ) : f (L b + t • y) = t * K := by
    let x : Envelope V E := (-(L b + t • y),b,t)
    have hz : embedding L y x = 0 := by
      change -(L b + t • y) + L b + t • y = 0
      abel
    have hh := hg' x
    rw [cost_zero D L y hz, abs_nonpos_iff] at hh
    have he : x = (0,b,t) - (L b + t • y,0,0) := by
      simp [x]
    rw [he,map_sub,hg, sub_eq_zero] at hh
    exact hh.symm
  refine ⟨f,fun z => ?_,fun b => ?_,?_⟩
  · have hh := hg' (z,0,0)
    change |g (z,0,0)| ≤ _
    simpa [cost,embedding] using hh
  · simpa using hs b 0
  · simpa using hs 0 1

variable [Fintype E] [DecidableEq E]

theorem dual_coordinates (f : (E → ℝ) →ₗ[ℝ] ℝ) (z : E → ℝ) :
    ∑ e, f (Pi.single e 1) * z e = f z := by
  have he : ∑ e, z e • (Pi.single e (1 : ℝ) : E → ℝ) = z := by
    funext a
    simp only [Finset.sum_apply]
    rw [sum_eq_single_of_mem a (mem_univ a)]
    · simp
    intro b _ hb
    simp [Pi.single_eq_of_ne hb.symm]
  calc
    _ = f (∑ e, z e • (Pi.single e (1 : ℝ) : E → ℝ)) := by
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = _ := congrArg f he

theorem coefficient_cost (e : E) :
    ∑ a ∈ D, |(Pi.single e (1 : ℝ) : E → ℝ) a| = if e ∈ D then 1 else 0 := by
  simp [Pi.single_apply, apply_ite abs, abs_one, abs_zero, sum_ite_eq']

theorem dual_weights {K : ℝ} (hK : 0 ≤ K) (hd : ∀ b, K ≤ ∑ e ∈ D, |y e - L b e|) :
    ∃ w : E → ℝ, (∀ e, |w e| ≤ 1) ∧ (∀ e ∉ D, w e = 0) ∧
      (∀ b, ∑ e, w e * (L b e) = 0) ∧ ∑ e, w e * y e = K := by
  obtain ⟨f,hf,hf',hy⟩ := dual_map D L y hK hd
  refine ⟨fun e => f (Pi.single e 1),fun e => ?_,fun e he => ?_,fun b => ?_,?_⟩
  · apply (hf _).trans
    rw [coefficient_cost]
    split <;> norm_num
  · have hh := hf (Pi.single e 1)
    rw [coefficient_cost, if_neg he, abs_nonpos_iff] at hh
    exact hh
  · rw [dual_coordinates, hf']
  · rw [dual_coordinates, hy]

end

end ProperPlex.Transfer
