module

public import SteinerMatchings.Signs.Scale

@[expose] public section

/-! Reducing the phase obstruction to three finite statements. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n J : ℕ}

/-- The product of a column on a specified set of slots. -/
def entry (σ : Fin n → ℝ) (s : Finset (Fin d)) (x : Word d n) : ℝ :=
  ∏ i ∈ s, σ (x i)

/-- The expected absolute deviation from a prescribed sign on a whole word. -/
def defect (q : Word d n → ℝ) (σ : Fin n → ℝ) (t : ℝ) : ℝ :=
  av q fun x => |entry σ univ x - t|

structure SignFamily (q : Word d n → ℝ) (J : ℕ) where
  col : Fin J → Fin n → ℝ
  target : Fin J → ℝ
  unit : ∀ i z, |col i z| = 1
  unit_target : ∀ i, |target i| = 1
  budget : ∀ i, (n : ℝ) * defect q (col i) (target i) ≤ 1 / 128

structure SmallSums {q : Word d n → ℝ} (A : SignFamily q J) (τ : ℝ) : Prop where
  column : ∀ i, |∑ z, A.col i z| ≤ 4 * τ * n
  pair : ∀ i j, i ≠ j → |∑ z, A.col i z * A.col j z| ≤ 4 * τ * n

structure Balanced {q : Word d n → ℝ} (A : SignFamily q J) : Prop where
  column : ∀ i, ∑ z, A.col i z = 0
  pair : ∀ i j, i ≠ j → ∑ z, A.col i z * A.col j z = 0

def Rounding (q : Word d n → ℝ) (τ η : ℝ) : Prop :=
  ∀ (J : ℕ) (φ : Fin J → Fin n → ℂ),
    (∀ i x, ‖φ i x‖ = 1) →
    (∀ i, ‖∑ x, φ i x‖ ≤ η * n) →
    (∀ i j, i ≠ j → ‖∑ x, conj (φ i x) * φ j x‖ ≤ η * n) →
    (∀ i, (1-η) * n ≤ ‖∑ x, (φ i x)^2‖) →
    (∀ i, (n : ℝ) * (∑ x, q x * ‖(∏ l, φ i (x l)) - 1‖^2) ≤ η) →
    ∃ A : SignFamily q J, SmallSums A τ

def Balancing (q : Word d n → ℝ) (τ : ℝ) : Prop :=
  ∀ J (A : SignFamily q J), SmallSums A τ → Balanced A

def Obstruction (q : Word d n → ℝ) (η : ℝ) : Prop :=
  n % d = 2 → ∀ J : ℕ, (1-η) * n ≤ (J : ℝ) → (J : ℝ) ≤ (1+η) * n →
    ∀ A : SignFamily q J, Balanced A → False

theorem gap_of (d : ℕ) (hd : 4 ≤ d)
    (hr : ∀ {n τ η} {q : Word d n → ℝ}, Scale d n τ η → DistinctLaw q → Rounding q τ η)
    (hb : ∀ {n τ η} {q : Word d n → ℝ}, Scale d n τ η → DistinctLaw q → Balancing q τ)
    (ho : ∀ {n τ η} {q : Word d n → ℝ}, Scale d n τ η → DistinctLaw q → Obstruction q η) :
    PhaseGap d := by
  obtain ⟨τ, η, he, N, hdN, hN⟩ := Scale.choose d hd
  refine ⟨η, he, N, hdN, ?_⟩
  intro n hn hmod q hq J hJl hJu φ hu hm hc hs hp
  have H := hN n hn
  obtain ⟨A, hA⟩ := hr H hq J φ hu hm hc hs hp
  exact ho H hq hmod J hJl hJu A (hb H hq J A hA)

end

end SteinerMatchings.Signs
