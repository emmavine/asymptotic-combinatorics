module

public import ArcMarginals.Realization.Steps

@[expose] public section

/-!
# Matrix concentration for a product of independent sectors
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Landmarks

open Finset Matrix

noncomputable section

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

lemma psd_sum {β : Type*} (s : Finset β) (A : β → Mat) (h : ∀ x ∈ s, (A x).PosSemidef) :
    (∑ x ∈ s, A x).PosSemidef := by
  induction s using Finset.cons_induction with
  | empty => simpa using PosSemidef.zero
  | cons a s ha ih =>
    rw [sum_cons]
    exact (h a (mem_cons_self _ _)).add (ih fun x hx => h x (mem_cons_of_mem hx))

/-- The change of variables for one sector. -/
lemma normalize (E : Mat) (hE : E.PosSemidef) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ S T : Mat, S * T = 1 ∧ T * S = 1 ∧ Sᴴ * S = E + δ • 1 ∧ (1 - Tᴴ * E * T).PosSemidef ∧
      (δ⁻¹ • 1 - Tᴴ * T).PosSemidef := by
  have one : (δ • (1 : Mat)).PosDef := PosDef.one.smul δ0
  have G : (E + δ • (1 : Mat)).PosDef := PosDef.posSemidef_add hE one
  obtain ⟨S, hS, e⟩ : ∃ S : Mat, IsUnit S ∧ E + δ • 1 = Sᴴ * S := by
    open scoped MatrixOrder in
    exact CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 G.isStrictlyPositive
  have det : IsUnit S.det := (isUnit_iff_isUnit_det S).1 hS
  have h1 : S * S⁻¹ = 1 := mul_nonsing_inv S det
  have h2 : S⁻¹ * S = 1 := nonsing_inv_mul S det
  have h3 : S⁻¹ᴴ * Sᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have key : S⁻¹ᴴ * (E + δ • 1) * S⁻¹ = 1 := by
    rw [e, ← Matrix.mul_assoc S⁻¹ᴴ, h3, Matrix.one_mul, h1]
  have split : S⁻¹ᴴ * E * S⁻¹ + δ • (S⁻¹ᴴ * S⁻¹) = 1 := by
    rw [← key, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  refine ⟨S, S⁻¹, h1, h2, e.symm, ?_, ?_⟩
  · have : 1 - S⁻¹ᴴ * E * S⁻¹ = δ • (S⁻¹ᴴ * S⁻¹) := by rw [← split]; abel
    rw [this]
    exact (posSemidef_conjTranspose_mul_self _).smul δ0.le
  · have : δ⁻¹ • 1 - S⁻¹ᴴ * S⁻¹ = δ⁻¹ • (S⁻¹ᴴ * E * S⁻¹) := by
      conv_lhs => rw [← split]
      rw [smul_add, smul_smul, inv_mul_cancel₀ δ0.ne', one_smul]
      abel
    rw [this]
    exact (hE.conjTranspose_mul_mul_same _).smul (inv_nonneg.2 δ0.le)

/-- One sector: with probability at least `1 - p`, `∑ A(u, h u) ≤ Cm (E + δ)`. -/
lemma sector_conc {ρ χ : Type} [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ]
    (W : ρ → χ → ℝ) (W0 : ∀ u v, 0 ≤ W u v) (ν : (ρ ≃ χ) → ℝ) (ν0 : ∀ h, 0 ≤ ν h)
    (Cm η δ p : ℝ) (δ0 : 0 < δ) (η0 : 0 ≤ η)
    (H : ∀ A : ρ → χ → Mat, (∀ u v, (A u v).PosSemidef ∧ ((η * δ⁻¹) • 1 - A u v).PosSemidef) →
      (1 - ∑ u, ∑ v, W u v • A u v).PosSemidef →
      prob ν (fun h => ¬ (Cm • 1 - ∑ u, A u (h u)).PosSemidef) ≤ p)
    (A : ρ → χ → Mat) (hA : ∀ u v, (A u v).PosSemidef ∧ (η • 1 - A u v).PosSemidef) :
    prob ν (fun h => ¬ (Cm • (∑ u, ∑ v, W u v • A u v + δ • 1) - ∑ u, A u (h u)).PosSemidef) ≤ p := by
  classical
  set E : Mat := ∑ u, ∑ v, W u v • A u v with hE
  have Epsd : E.PosSemidef :=
    psd_sum _ _ fun u _ => psd_sum _ _ fun v _ => (hA u v).1.smul (W0 u v)
  obtain ⟨S, T, ST, TS, SS, EI, TT⟩ := normalize E Epsd δ0
  set A' : ρ → χ → Mat := fun u v => Tᴴ * A u v * T with hA'
  have h1 : ∀ u v, (A' u v).PosSemidef ∧ ((η * δ⁻¹) • 1 - A' u v).PosSemidef := by
    intro u v
    refine ⟨(hA u v).1.conjTranspose_mul_mul_same _, ?_⟩
    have e : (η * δ⁻¹) • 1 - A' u v
        = η • (δ⁻¹ • 1 - Tᴴ * T) + Tᴴ * (η • 1 - A u v) * T := by
      simp only [hA', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, smul_sub, smul_smul]
      abel
    rw [e]
    exact (TT.smul η0).add ((hA u v).2.conjTranspose_mul_mul_same _)
  have h2 : (1 - ∑ u, ∑ v, W u v • A' u v).PosSemidef := by
    have e : ∑ u, ∑ v, W u v • A' u v = Tᴴ * E * T := by
      simp only [hE, hA', Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e]; exact EI
  refine le_trans ?_ (H A' h1 h2)
  unfold prob
  refine sum_le_sum fun h _ => ?_
  split_ifs with a b b
  · exact le_rfl
  · refine absurd (fun good => a ?_) b
    have := good.conjTranspose_mul_mul_same S
    have e : Sᴴ * (Cm • 1 - ∑ u, A' u (h u)) * S = Cm • (E + δ • 1) - ∑ u, A u (h u) := by
      have T1 : Sᴴ * Tᴴ = 1 := by rw [← conjTranspose_mul, TS, conjTranspose_one]
      have back : ∀ u, Sᴴ * A' u (h u) * S = A u (h u) := by
        intro u
        simp only [hA']
        rw [← Matrix.mul_assoc Sᴴ, ← Matrix.mul_assoc Sᴴ, T1, Matrix.one_mul, Matrix.mul_assoc,
          TS, Matrix.mul_one]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, SS,
        Matrix.mul_sum, Matrix.sum_mul]
      simp only [back]
    rwa [e] at this
  · exact ν0 h
  · exact le_rfl

/-! ## Marginalization over a product law -/

section Prod

variable {I : Type*} [Fintype I] [DecidableEq I] {Mt : I → Type*} [∀ i, Fintype (Mt i)]
  [∀ i, DecidableEq (Mt i)]

lemma sum_pi_mass (ν : ∀ i, Mt i → ℝ) (ν1 : ∀ i, ∑ a, ν i a = 1) :
    ∑ m : ∀ i, Mt i, ∏ i, ν i (m i) = 1 := by
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => ν1 i

lemma sum_pi_one (ν : ∀ i, Mt i → ℝ) (ν1 : ∀ i, ∑ a, ν i a = 1) (s : I) (g : Mt s → ℝ) :
    ∑ m : ∀ i, Mt i, (∏ i, ν i (m i)) * g (m s) = ∑ a, ν s a * g a := by
  classical
  set f : ∀ i, Mt i → ℝ := Function.update ν s (fun a => ν s a * g a) with hf
  have e : ∀ m : ∀ i, Mt i, (∏ i, ν i (m i)) * g (m s) = ∏ i, f i (m i) := by
    intro m
    rw [← mul_prod_erase univ (fun i => f i (m i)) (mem_univ s),
      ← mul_prod_erase univ (fun i => ν i (m i)) (mem_univ s)]
    have : ∏ i ∈ univ.erase s, f i (m i) = ∏ i ∈ univ.erase s, ν i (m i) :=
      prod_congr rfl fun i hi => by rw [hf, Function.update_of_ne (ne_of_mem_erase hi)]
    rw [this, hf, Function.update_self]
    ring
  rw [sum_congr rfl fun m _ => e m, ← Fintype.prod_sum,
    ← mul_prod_erase univ (fun i => ∑ a, f i a) (mem_univ s)]
  have : ∏ i ∈ univ.erase s, ∑ a, f i a = 1 := prod_eq_one fun i hi => by
    rw [hf, Function.update_of_ne (ne_of_mem_erase hi)]; exact ν1 i
  rw [this, mul_one, hf, Function.update_self]

end Prod

end

end Realization.Landmarks
