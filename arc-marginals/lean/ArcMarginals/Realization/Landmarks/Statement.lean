module

public import ArcMarginals.Realization.Steps

@[expose] public section

/-!
# Couplings and landmarks with the concentration constant as a parameter
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization

open Finset Filter Topology Matrix

open Classical in
/-- `StepCouplings` with the concentration constant `Cm`. -/
def StepCouplingsC (Cm : ℝ) : Prop :=
  ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧
  ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∃ C₁ : ℝ, ∀ cd : ℝ, 0 < cd → ∀ nn : ℕ → ℕ,
    ∀ e : ℝ, 1 ≤ e → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∃ Lm : ℝ → ℝ → ℝ, ∃ nm : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ρ χ : Type) [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ] (W : ρ → χ → ℝ),
      SectorData a B D cd nn n W →
      ∃ (μ : (ρ ≃ χ) → ℝ) (K : (ρ ≃ χ) → Toolbox.Circuit ρ → ℝ) (Us : Toolbox.Circuit ρ → Finset ρ)
        (near : ρ → Finset ρ),
        (∀ h, 0 ≤ μ h) ∧ (∀ h : ρ ≃ χ, (∀ u, W u (h u) ≠ 0) → 0 < μ h) ∧ (∀ h c, 0 ≤ K h c) ∧
        (∀ h c, K h c ≠ 0 → AdmLength c (circL B D n) ∧ ∀ u ∈ c.rows, W u (h (c.σ u)) ≠ 0) ∧
        (∀ h c, (∀ u, W u (h u) ≠ 0) → μ h * K h c = μ (c.act h) * K (c.act h) c.rev) ∧
        (∀ c, Us c.rev = Us c ∧ ((Us c).card : ℝ) ≤ (n : ℝ) ^ C₁) ∧
        (∀ c, AdmLength c (circL B D n) → c.rows ⊆ Us c) ∧
        (∀ h h' c, (∀ u, W u (h u) ≠ 0) → (∀ u, W u (h' u) ≠ 0) → (∀ u ∈ Us c, h u = h' u) →
          K h c = K h' c) ∧
        (∀ x, ((near x).card : ℝ) ≤ (n : ℝ) ^ C₁ ∧ ∀ c, x ∈ Us c → ∃ u ∈ near x, u ∈ c.rows) ∧
        (∀ h : ρ ≃ χ, (∀ u, W u (h u) ≠ 0) → ∃ (_ : Fintype (Toolbox.Circuit ρ)),
          (∀ u, |∑ c ∈ univ.filter (fun c : Toolbox.Circuit ρ => u ∈ c.rows), K h c - theta| ≤ ε n) ∧
          (∀ u v, |∑ c ∈ univ.filter (fun c : Toolbox.Circuit ρ => u ∈ c.rows ∧ c.σ u = v), K h c -
              theta * W u (h v)| ≤ ε n * W u (h v)) ∧
          (∀ u, ∑ c ∈ univ.filter (fun c : Toolbox.Circuit ρ => u ∈ c.rows), K h c ≤ C₂) ∧
          ∀ S : Finset ρ, (S.card : ℝ) ≤ (n : ℝ) ^ e → ∃ Ex : Finset ρ,
            (Ex.card : ℝ) ≤ ε n * S.card ∧
            (∀ u, u ∉ Ex → ∀ r, r ∉ Ex → c * W u (h r) ≤
              ∑ c ∈ univ.filter (fun c : Toolbox.Circuit ρ => u ∈ c.rows ∧ c.σ u = r ∧
                ∀ v ∈ c.rows, v ∈ S → v = u ∨ v = r), K h c) ∧
            ∀ u, u ∉ Ex → ∑ v ∈ S ∪ Ex, W u (h v) ≤ 1 / 2) ∧
        (∀ u v, |prob (muHat W μ) (fun h => h u = v) - W u v| ≤ ε n * W u v) ∧
        (∀ h, muHat W μ h ≤ Real.exp ((1 + ε n) * Fintype.card ρ) * ∏ u, W u (h u)) ∧
        (∀ c' M₂ : ℝ, nm c' M₂ ≤ n → ∀ d : ℕ, (d : ℝ) ≤ Real.exp ((n : ℝ) ^ c') →
          ∀ A : ρ → χ → Matrix (Fin d) (Fin d) ℝ,
            (∀ u v, (A u v).PosSemidef ∧ ((n : ℝ) ^ (-(Lm c' M₂)) • 1 - A u v).PosSemidef) →
            (1 - ∑ u, ∑ v, W u v • A u v).PosSemidef →
            prob (muHat W μ) (fun h => ¬ (Cm • 1 - ∑ u, A u (h u)).PosSemidef) ≤
              Real.exp (-(n : ℝ) ^ M₂))

theorem stepCouplingsC_ten : StepCouplingsC 10 = StepCouplings := rfl

open Classical in
/-- `MatrixConc` with the constant `Cm`. -/
def MatrixConcC {ι : Type} [Fintype ι] [DecidableEq ι] (Cm : ℝ) (R : Finset (ι × ι)) (Ps : ι → ι → ℝ)
    (μ : Equiv.Perm ι → ℝ) (n : ℕ) (Lm : ℝ → ℝ → ℝ) (nm : ℝ → ℝ → ℕ) : Prop :=
  ∀ c' M₂ : ℝ, nm c' M₂ ≤ n → ∀ d : ℕ, (d : ℝ) ≤ Real.exp ((n : ℝ) ^ c') →
    ∀ A : ι → ι → Matrix (Fin d) (Fin d) ℝ,
      (∀ x y, (A x y).PosSemidef ∧ ((n : ℝ) ^ (-(Lm c' M₂)) • 1 - A x y).PosSemidef) →
      (1 - ∑ x, ∑ y, Ps x y • A x y).PosSemidef →
      prob μ (fun h => ¬ (Cm • 1 - ∑ x ∈ univ \ exits R, A x (h x)).PosSemidef) ≤
        Real.exp (-(n : ℝ) ^ M₂)

/-- `StepLandmarks` with the concentration constant `Cm`. -/
def StepLandmarksC (Cm : ℝ) : Prop :=
  ∀ (a B D cd d M : ℝ) (t : ℕ), 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → 0 < cd → 0 < d → 0 < M → Even t →
    d + 2 < a * t / 8 → ∃ k₀ : ℕ, ∃ sx : ℝ, 0 < sx ∧ ∀ k ≥ k₀, ∀ c C : ℝ, 0 < c → 0 < C → ∀ nn : ℕ → ℕ,
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ Lm : ℝ → ℝ → ℝ, ∃ nm : ℝ → ℝ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (lev : ι → ZMod k) (R : Finset (ι × ι)) (Ps : ι → ι → ℝ)
      (A Z : Finset ι), LandmarkData a B D cd nn n lev R Ps → Access R Ps A Z n t d c C →
      ∃ (μ : Equiv.Perm ι → ℝ) (J : Equiv.Perm ι × Equiv.Perm ι × Finset ι → ℝ),
        ProductLawOK R Ps (ε n) μ ∧ MatrixConcC Cm R Ps μ n Lm nm ∧ RepairOK R Ps n M sx (ε n) μ J

theorem stepLandmarksC_ten : StepLandmarksC 10 = StepLandmarks := rfl

/-- A sharper concentration constant for one sector gives back `StepCouplings`. -/
theorem stepCouplings_of_C {Cm : ℝ} (hC : Cm ≤ 10) (h : StepCouplingsC Cm) : StepCouplings := by
  classical
  obtain ⟨C₂, c, h2, hc, H⟩ := h
  refine ⟨C₂, c, h2, hc, fun a B D ha ha1 hB hD => ?_⟩
  obtain ⟨C₁, H⟩ := H a B D ha ha1 hB hD
  refine ⟨C₁, fun cd hcd nn e he => ?_⟩
  obtain ⟨ε, hε, Lm, nm, n₀, H⟩ := H cd hcd nn e he
  refine ⟨ε, hε, Lm, nm, n₀, fun n hn ρ χ _ _ _ _ W hW => ?_⟩
  obtain ⟨μ, K, Us, near, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := H n hn ρ χ W hW
  refine ⟨μ, K, Us, near, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12,
    fun c' M₂ hnm d hd A hA hsum => le_trans ?_ (p13 c' M₂ hnm d hd A hA hsum)⟩
  unfold prob
  refine sum_le_sum fun x _ => ?_
  have nonneg : 0 ≤ muHat W μ x := by
    unfold muHat
    refine div_nonneg ?_ (sum_nonneg fun h' _ => p1 h')
    split_ifs
    · exact p1 x
    · exact le_rfl
  split_ifs with h1 h2 h2
  · exact le_rfl
  · refine absurd (fun hp => h1 ?_) h2
    have e : (10 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - ∑ u, A u (x u) =
        (Cm • 1 - ∑ u, A u (x u)) + (10 - Cm) • 1 := by
      rw [sub_smul]; abel
    rw [e]
    exact hp.add (Matrix.PosSemidef.one.smul (sub_nonneg.2 hC))
  · exact nonneg
  · exact le_rfl

end Realization
