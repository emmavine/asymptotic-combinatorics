module

public import ArcMarginals.Toolbox.Landmarks.Sectors
public import ArcMarginals.Toolbox.Circuits.Final

@[expose] public section

/-!
# Reversible circuits for one sector, and the resulting frame
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 800000

namespace Toolbox.Landmarks

open Finset SimpleGraph ArcMarginals Toolbox Filter Topology

noncomputable section

open scoped Classical

instance circuitFintype (ρ : Type) [Fintype ρ] [DecidableEq ρ] : Fintype (Circuit ρ) :=
  Fintype.ofInjective (fun c => (c.σ, c.rows)) fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    cases a; cases b; simp_all

lemma circuit_fix {ρ : Type} [Fintype ρ] [DecidableEq ρ] (c : Circuit ρ) {u : ρ}
    (h : u ∉ c.rows) : c.σ u = u := by
  rcases c.valid with ⟨_, h2⟩ | ⟨h1, _⟩
  · rw [h2, Equiv.Perm.mem_support, not_not] at h; exact h
  · rw [h1]; rfl

lemma circuit_mem {ρ : Type} [Fintype ρ] [DecidableEq ρ] (c : Circuit ρ) {u : ρ}
    (h : u ∈ c.rows) : c.σ u ∈ c.rows := by
  rcases c.valid with ⟨_, h2⟩ | ⟨h1, _⟩
  · rw [h2] at h ⊢; exact Equiv.Perm.apply_mem_support.2 h
  · rw [h1]; exact h

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- The reversible circuits of one bistochastic matrix. -/
structure CircOut {ρ χ : Type} [Fintype ρ] [DecidableEq ρ] (W : ρ → χ → ℝ) (L Smax : ℕ)
    (C₁ C₂ c ε : ℝ) (n : ℕ) where
  mu : (ρ ≃ χ) → ℝ
  K : (ρ ≃ χ) → Circuit ρ → ℝ
  Us : Circuit ρ → Finset ρ
  near : ρ → Finset ρ
  mu0 : ∀ h, 0 < mu h
  K0 : ∀ h c, 0 ≤ K h c
  adm : ∀ h c, K h c ≠ 0 → c.rows.card = 1 ∨ (L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L)
  nz : ∀ h c, K h c ≠ 0 → ∀ u ∈ c.rows, W u (h (c.σ u)) ≠ 0
  bal : ∀ h c, (∀ u, W u (h u) ≠ 0) → mu h * K h c = mu (c.act h) * K (c.act h) c.rev
  Urev : ∀ c, Us c.rev = Us c
  Ucard : ∀ c, ((Us c).card : ℝ) ≤ (n : ℝ) ^ C₁
  rowsU : ∀ c : Circuit ρ, (c.rows.card = 1 ∨ (L ≤ c.rows.card ∧ c.rows.card ≤ 2 * L)) →
    c.rows ⊆ Us c
  loc : ∀ h h' c, (∀ u, W u (h u) ≠ 0) → (∀ u, W u (h' u) ≠ 0) → (∀ u ∈ Us c, h u = h' u) →
    K h c = K h' c
  nearc : ∀ x, ((near x).card : ℝ) ≤ (n : ℝ) ^ C₁
  nears : ∀ x c, x ∈ Us c → ∃ u ∈ near x, u ∈ c.rows
  sum_le : ∀ h, (∀ u, W u (h u) ≠ 0) → ∀ u,
    ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows), K h c ≤ C₂
  step_le : ∀ h, (∀ u, W u (h u) ≠ 0) → ∀ u v,
    ∑ c ∈ univ.filter (fun c : Circuit ρ => u ∈ c.rows ∧ c.σ u = v), K h c ≤ C₂ * W u (h v)
  avail : ∀ h, (∀ u, W u (h u) ≠ 0) → ∀ S : Finset ρ, S.card ≤ Smax → ∃ Ex : Finset ρ,
    (Ex.card : ℝ) ≤ ε * S.card ∧
    (∀ u, u ∉ Ex → ∀ r, r ∉ Ex → c * W u (h r) ≤
      ∑ e ∈ univ.filter (fun e : Circuit ρ => u ∈ e.rows ∧ e.σ u = r ∧
        ∀ v ∈ e.rows, v ∈ S → v = u ∨ v = r), K h e) ∧
    ∀ u, u ∉ Ex → ∑ v ∈ S ∪ Ex, W u (h v) ≤ 1 / 2

/-! ## The global frame -/

/-- Positions used by the dispersion estimates. -/
structure Geo (F_P : ι → ι → ℝ) (pd pa : ι → V n) (η : ℝ) : Prop where
  step : Proofs.StepHyp n 2 η F_P pd pa
  outdeg : ∀ u, (Nat.card {v // F_P u v ≠ 0} : ℝ) ≤ 2 * n
  indeg : ∀ u, (Nat.card {v // F_P v u ≠ 0} : ℝ) ≤ 2 * n

end

end Toolbox.Landmarks
