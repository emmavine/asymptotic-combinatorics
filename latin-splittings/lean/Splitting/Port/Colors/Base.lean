module

/- Adapted from ProperPlex/Colors/Base.lean of the library ProperPlex. -/

public import Splitting.Statement
public import ProperPlex.Probabilities.Single
public import ProperPlex.Counting.Lower

/-! # Simultaneous probabilities for ordered colours -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {m : ℕ}

/-- A law for the independent colours, with b distinguished.
No congruence for the phase of the distinguished colour is required. -/
structure Law (A : E → Finset V) (n r ρ : ℕ) (α : ℝ) (k : Fin m → ℕ) (b : Fin m)
    (D G : Finset E) (p : E → Fin m → ℝ) : Prop where
  nonneg : ∀ e i, 0 ≤ p e i
  total : ∀ e, ∑ i, p e i = 1
  lower : ∀ e ∈ D, ∀ i, α / 4 ≤ p e i
  zero : ∀ e ∉ D, ∀ i, i ≠ b → p e i = 0
  stars : ∀ i v, starSum A (fun e => p e i) v = (k i : ℝ)
  typical : ∀ e ∈ G, ∀ i, |p e i - (k i : ℝ) / ρ| ≤ 100 * m / (r : ℝ) ^ 3
  phases : ∀ i, i ≠ b → ∀ φ : V → ℝ, restrictedEnergy A D φ ≤ (r : ℝ) ^ 4 →
    Fits (fun e => p e i) (k i) φ (residual A φ) (1 / (n : ℝ) ^ 10)

/-- Threshold for the construction of the law and the cost of each cell. -/
def colorOrder (α : ℝ) (m : ℕ) (η : ℝ) : ℕ :=
  max ⌈400 * ((m : ℝ) + 1) / α⌉₊ ⌈200 * ((m : ℝ) + 1) / (α * η)⌉₊

variable {A : E → Finset V} {n r ρ : ℕ} {α η : ℝ} {k : Fin m → ℕ} {b : Fin m}
    {D G : Finset E} {p : E → Fin m → ℝ}

namespace Law

theorem le_one (h : Law A n r ρ α k b D G p) (e : E) (i : Fin m) : p e i ≤ 1 :=
  (single_le_sum (f := p e) (fun j _ => h.nonneg e j) (mem_univ i)).trans_eq (h.total e)

theorem forced (h : Law A n r ρ α k b D G p) {e : E} (he : e ∉ D) : p e b = 1 := by
  have ht := h.total e
  rw [sum_eq_single b (fun i _ hi => h.zero e he i hi) (by simp)] at ht
  exact ht

/-- Only the central mass estimate remains once the cost has been bounded. -/
theorem witness (h : Law A n r ρ α k b D G p)
    (hc : ∃ d : E → ℝ, (∀ e i, p e i ≤ ((k i : ℝ) / ρ) * Real.exp (d e)) ∧
      (∑ e, d e) ≤ η * Fintype.card E)
    (hm : Real.exp (-η * Fintype.card E) ≤ mass A k p) : ProductWitness A ρ k η := by
  obtain ⟨d, hd, hsum⟩ := hc
  exact ⟨p, d, h.nonneg, h.total, hd, hsum, hm⟩

end Law

end ProperPlex

end
