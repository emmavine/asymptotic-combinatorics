module

public import SteinerMatchings.Matrices.Measure

@[expose] public section

/-! A geometric majorant for the tail and adjustable gain at a fixed order. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Scalar

def scale (d R n N : ℕ) : ℝ := √(((d+R:ℕ):ℝ)*N/n)

def units (n p : ℕ) : ℝ := if p = 0 then 1 else n

def size (C : ℝ) (d R n j p : ℕ) : ℝ :=
  units n p * C^(j+p) * scale d R n (j+p)^p

def gain (H : ℝ) (N : ℕ) : ℝ := if H^6 ≤ N then H else 1

structure Ready (d : ℕ) (H β τ : ℝ) : Prop where
  one : 1 ≤ H
  tiny : β ≤ 1/16
  pay : 128 * d * (H^6 * β) ≤ 1
  pair : Matrices.Faint d H τ

def Uniform (d R : ℕ) (C α t B : ℝ) : Prop :=
  ∀ (n j p : ℕ) (τ : ℝ), 0 < n → (p = 0 ∨ 2 ≤ p) →
    0 < j+p → j+p ≤ ⌊α*n⌋₊ → 0 ≤ τ → τ ≤ t →
    ∃ H, Ready d H (scale d R n (j+p)) τ ∧
      size C d R n j p ≤ B * (1/2:ℝ)^j * (gain H (j+p))^j

def Fixed (d R : ℕ) (C α : ℝ) : Prop :=
  ∀ (j : ℕ) (K e : ℝ), 0 ≤ K → 0 < e → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (p : ℕ) (τ : ℝ), (p = 0 ∨ 2 ≤ p) → 0 < j+p → j+p ≤ ⌊α*n⌋₊ →
    0 ≤ τ → (n:ℝ)*τ ≤ K →
    ∃ H, Ready d H (scale d R n (j+p)) τ ∧
      size C d R n j p ≤ e * (if p ≤ 2 then H else 1)

def Parameters : Prop :=
  ∀ (d R : ℕ) (C : ℝ), 4 ≤ d → 1 ≤ C →
    ∃ α t B : ℝ, 0 < α ∧ α ≤ 1/100 ∧ 0 < t ∧ t ≤ 1/4 ∧ 0 < B ∧
      Uniform d R C α t B ∧ Fixed d R C α

end Scalar

end

end SteinerMatchings
