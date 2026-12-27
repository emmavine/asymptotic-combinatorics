module

public import Mathlib

@[expose] public section

/-!
# Finite processes

All laws are finite sums: a process is a kernel on histories (lists), and the expectation is computed step by step.
`MartingaleCLT`, `AzumaBound` and `LinearRecursion` are proved in `Schedules/Martingale.lean`.
-/

namespace Schedules

open Finset Equiv Filter
open scoped Topology

/-! ## Finite processes -/

/-- A process with values in `α`: `p h a` is the probability that `a` follows the history `h`. -/
structure Kern (α : Type) [Fintype α] where
  p : List α → α → ℝ
  nonneg : ∀ h a, 0 ≤ p h a
  sum_one : ∀ h, ∑ a, p h a = 1

namespace Kern

variable {α : Type} [Fintype α] (K : Kern α)

/-- `E n f h`: the expectation of `f` after `n` more steps from the history `h`. -/
def E {F : Type*} [AddCommMonoid F] [Module ℝ F] : ℕ → (List α → F) → List α → F
  | 0, f, h => f h
  | n + 1, f, h => ∑ a, K.p h a • E n f (h ++ [a])

open scoped Classical in
/-- The probability of an event about the first `n` values. -/
noncomputable def pr (n : ℕ) (P : List α → Prop) : ℝ := K.E n (fun h => if P h then (1 : ℝ) else 0) []

/-- Conditional mean of a function of the next value. -/
def mean (f : α → ℝ) (h : List α) : ℝ := ∑ a, K.p h a * f a

end Kern

/-- `Σ_{t < |h|} ξ(history before t, value at t)`. -/
def pathSum {α : Type} (ξ : List α → α → ℝ) (h : List α) : ℝ := ∑ t : Fin h.length, ξ (h.take t) (h.get t)

/-! ## Three facts on finite processes -/

/-- Martingale central limit theorem, triangular array, in characteristic functions: centred increments, the sum of the
conditional variances tends to `v` in `L^1` and the sum of the conditional fourth moments to zero. -/
def MartingaleCLT : Prop :=
  ∀ (α : ℕ → Type) [∀ n, Fintype (α n)] (K : ∀ n, Kern (α n)) (T : ℕ → ℕ) (ξ : ∀ n, List (α n) → α n → ℝ)
    (v : ℝ), 0 ≤ v →
    (∀ n h, h.length < T n → (K n).mean (ξ n h) h = 0) →
    Tendsto (fun n => (K n).E (T n)
      (fun h => |(∑ t ∈ range (T n), (K n).mean (fun a => ξ n (h.take t) a ^ 2) (h.take t)) - v|) []) atTop (𝓝 0) →
    Tendsto (fun n => (K n).E (T n)
      (fun h => ∑ t ∈ range (T n), (K n).mean (fun a => ξ n (h.take t) a ^ 4) (h.take t)) []) atTop (𝓝 0) →
    ∀ u : ℝ, Tendsto (fun n => (K n).E (T n) (fun h => Complex.exp (Complex.I * (u * pathSum (ξ n) h : ℝ))) [])
      atTop (𝓝 (Complex.exp (-((u ^ 2 * v / 2 : ℝ) : ℂ))))

/-- Azuma-Hoeffding for centred increments bounded by `c`. -/
def AzumaBound : Prop :=
  ∀ (α : Type) [Fintype α] (K : Kern α) (T : ℕ) (ξ : List α → α → ℝ) (c x : ℝ), 0 < c → 0 ≤ x →
    (∀ h, h.length < T → K.mean (ξ h) h = 0) →
    (∀ h a, h.length < T → K.p h a ≠ 0 → |ξ h a| ≤ c) →
    K.pr T (fun h => x ≤ |pathSum ξ h|) ≤ 2 * Real.exp (-x ^ 2 / (2 * T * c ^ 2))

/-- Lemma 7 of the paper: linear recursions with small errors. `good h` is the regularity event at the history `h`. -/
def LinearRecursion : Prop :=
  ∀ (α : Type) [Fintype α] (K : Kern α) (T : ℕ) (Z : List α → ℝ) (lam d z : ℕ → ℝ) (ε : List α → ℝ)
    (good : List α → Prop) [DecidablePred good] (B Lam eps var : ℝ),
    (∀ t < T, 0 ≤ lam t ∧ lam t ≤ 1 / 2) → ∑ t ∈ range T, lam t ≤ Lam →
    (∀ h, h.length ≤ T → |Z h| ≤ B) → (∀ t ≤ T, |z t| ≤ B) → z 0 = Z [] →
    (∀ t < T, z (t + 1) = (1 - lam t) * z t + d t) →
    (∀ h, h.length < T → good h →
      K.mean (fun a => Z (h ++ [a])) h = (1 - lam h.length) * Z h + d h.length + ε h) →
    (∀ t < T, K.E t (fun h => if good h then |ε h| else 0) [] ≤ eps) →
    (∀ t < T, K.E t (fun h => if good h then
      K.mean (fun a => (Z (h ++ [a]) - K.mean (fun b => Z (h ++ [b])) h) ^ 2) h else 0) [] ≤ var) →
    ∀ t ≤ T, K.E t (fun h => |Z h - z t|) [] ≤
      Real.exp (2 * Lam) * (t * eps + Real.sqrt (t * var)) +
        2 * B * K.pr t (fun h => ∃ s < t, ¬ good (h.take s))

/-- First round of the block `a` (rounds are numbered from `0`). -/
def blockStart {l : ℕ} (ℓ : Fin l → ℕ) (a : Fin l) : ℕ := ∑ b ∈ Iio a, ℓ b

end Schedules
