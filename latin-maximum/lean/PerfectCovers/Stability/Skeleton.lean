module

public import PerfectCovers.Stability.Statement

@[expose] public section

/-! A finite reconstruction argument separated from the asymptotic extraction. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

def ManyPeaks (L : Square n) (κ : ℝ) : Prop :=
  ∃ A : Finset (Point n), 9*n ≤ 10*A.card ∧
    (∀ u ∈ A, Peak (graph L) (κ/n) u) ∧
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v → Apart (κ/n) u v)

structure Phases (I : Type) (n : ℕ) where
  f : I → Fin n → ℂ
  g : I → Fin n → ℂ
  h : I → Fin n → ℂ
  f_unit : ∀ i x, ‖f i x‖ = 1
  g_unit : ∀ i x, ‖g i x‖ = 1
  h_unit : ∀ i x, ‖h i x‖ = 1

variable {I : Type} [Fintype I]

def rowLoss (L : Square n) (P : Phases I n) (x : Fin n) : ℝ :=
  ∑ i, ∑ y, ‖P.h i (L x y) - P.f i x * P.g i y‖^2

structure Accurate (L : Square n) (P : Phases I n) (κ : ℝ) : Prop where
  size : 9*n ≤ 10*Fintype.card I
  corr : ∀ i j, i ≠ j → ‖∑ y, conj (P.g i y) * P.g j y‖ ≤ 36*κ
  loss : ∑ x, rowLoss L P x ≤ 120*κ*Fintype.card I*n

def Separated (P : Phases I n) : Prop :=
  ∀ y z, y ≠ z → (Fintype.card I:ℝ) ≤ ∑ i, ‖P.g i y - P.g i z‖^2

structure NormalRows (L : Square n) where
  base : Equiv.Perm (Fin n)
  row : Fin n → Equiv.Perm (Fin n)
  eval : ∀ x y, base (row x y) = L x y
  latin : ∀ y, Function.Bijective fun x => row x y

def miss (R : Fin n → Equiv.Perm (Fin n)) (x z y : Fin n) : ℝ :=
  if R x (R z y) = R z (R x y) then 0 else 1

def mistakes (R : Fin n → Equiv.Perm (Fin n)) (x z : Fin n) := ∑ y, miss R x z y

def AlmostCommuting (R : Fin n → Equiv.Perm (Fin n)) (q : ℝ) : Prop :=
  ∃ d : Fin n → ℝ, (∀ x, 0 ≤ d x) ∧ (∑ x, d x) ≤ q*n ∧
    ∀ x z, mistakes R x z ≤ d x + d z

def ManyPhases (L : Square n) (κ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : Phases I n), Accurate L P κ ∧ Separated P

def GoodRows (L : Square n) (κ : ℝ) : Prop :=
  ∃ U : NormalRows L, AlmostCommuting U.row (3840*κ)

def Close (L : Square n) (κ : ℝ) : Prop :=
  ∃ A : Square n, Isotope A ∧ (editDistance L A : ℝ) ≤ 30720*κ*n

theorem finite_steps (h : ManyPeaks L κ)
    (hp : ManyPeaks L κ → ManyPhases L κ)
    (hr : ManyPhases L κ → GoodRows L κ)
    (hc : GoodRows L κ → Close L κ) : Close L κ := hc (hr (hp h))

def Inverse (P : {n : ℕ} → Square n → ℝ → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ κ ≤ δ ∧ κ ≤ 1/1000000 ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
      (1-κ/100)*latinTop n ≤ (count L n:ℝ) → P L κ

theorem pass_inverse (h : Inverse ManyPeaks)
    (hp : ∀ n, 0 < n → ∀ L : Square n, IsLatin L → ∀ κ : ℝ, 0 < κ → κ ≤ 1/1000000 →
      ManyPeaks L κ → ManyPhases L κ)
    (hr : ∀ n, 0 < n → ∀ L : Square n, IsLatin L → ∀ κ : ℝ, 0 < κ → κ ≤ 1/1000000 →
      ManyPhases L κ → GoodRows L κ)
    (hc : ∀ n, 0 < n → ∀ L : Square n, IsLatin L → ∀ κ : ℝ, 0 < κ → κ ≤ 1/1000000 →
      GoodRows L κ → Close L κ) : Inverse Close := by
  intro δ hd
  obtain ⟨κ,hk,hl,hs,N,hN,h⟩ := h δ hd
  refine ⟨κ,hk,hl,hs,N,hN,?_⟩
  intro n hn L hL he
  have hn' := hN.trans hn
  exact finite_steps (h n hn L hL he) (hp n hn' L hL κ hk hs)
    (hr n hn' L hL κ hk hs) (hc n hn' L hL κ hk hs)

theorem assemble (h : Inverse ManyPeaks)
    (hfinite : Inverse ManyPeaks → Inverse Close)
    (htransfer : EditBound → Inverse Close → ForwardStability)
    (hc : EditBound) (hr : ReverseStability) : StableTables :=
  ⟨htransfer hc (hfinite h),hr⟩

end Stability

end

end PerfectCovers
