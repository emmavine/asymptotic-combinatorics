module

public import SpectralFactors.Rows.Build

@[expose] public section

/-! Random letters supported on one or two local coordinates. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows

namespace Letters

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U : ℝ} {x y : V} {P : FinProd}

/-- A random symbol per vertex, with bounded local dependence. -/
structure Code (P : FinProd) (B : ℕ) (μ : V → X → ℝ) (η : ℝ) where
  loc : V → Finset P.ι
  word : V → P.Outcome → X
  dep : ∀ x, P.DependsOn (word x) (loc x)
  size : ∀ x, (loc x).card ≤ 2
  width : ∀ c, (univ.filter (fun x => c ∈ loc x)).card ≤ 4*B
  small : Fintype.card X ≤ 4
  pos : 0 < η
  bound : ∀ x a, 0 ≤ μ x a ∧ μ x a ≤ 1
  norm : ∀ x, ∑ a, μ x a = 1
  single : ∀ x a, |P.prob (fun ω => word x ω = a) - μ x a| ≤ 12*η
  pair : ∀ x y a b, x ≠ y →
    |P.prob (fun ω => word x ω = a ∧ word y ω = b) - μ x a * μ y b| ≤ 12*η

def plain (p : V → ℝ) (x : V) (b : Bool) := side (p x) b

def dual (p : V → ℝ) (x : V) (a : Bool × Bool) :=
  side (p x) a.1 * side (p x) a.2

lemma range (h : Margin p η) (x : V) (b : Bool) :
    0 ≤ side (p x) b ∧ side (p x) b ≤ 1 := by
  obtain ⟨hl,hu⟩ := h.both x b
  constructor <;> linarith [h.pos]

lemma plain_sum (p : V → ℝ) (x : V) : ∑ b, side (p x) b = 1 := by
  simp [Fintype.sum_bool]

lemma dual_sum (p : V → ℝ) (x : V) : ∑ a, dual p x a = 1 := by
  simp only [Fintype.sum_prod_type,dual,← mul_sum,plain_sum,mul_one]

variable (R : Survey P I A B k p η) (h : Margin p η)

lemma used (i : I) (c : P.ι) :
    (univ.filter (fun x => c ∈ ({R.key i x} : Finset P.ι))).card ≤ 2*B := by
  have hh : univ.filter (fun x => c ∈ ({R.key i x} : Finset P.ι)) =
      univ.filter (fun x => R.key i x = c) := by
    ext x; simp [eq_comm]
  rw [hh]
  exact R.width i c

def row (R : Survey P I A B k p η) (h : Margin p η) (i : I) :
    Code P B (plain p) η where
  loc x := {R.key i x}
  word := R.bit i
  dep := R.dep i
  size _ := by simp
  width c := (used R i c).trans (by omega)
  small := by simp
  pos := h.pos
  bound := range h
  norm := plain_sum p
  single x a := (R.single i x a).trans (by linarith [h.pos])
  pair x y a b hn := (R.pair i x y a b hn).trans (by linarith [h.pos])

end Letters

end

end SpectralFactors
