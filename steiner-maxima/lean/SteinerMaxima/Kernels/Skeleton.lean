module

public import SteinerMaxima.Kernels.Input

@[expose] public section

/-! Separate the two arities and the two uses of the same coefficient table. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

def Formula (d : ℕ) (E : System n) (v : Vec (Fin n)) (t : Shift.Table n) : Prop :=
  ∀ z, Laws.form (Laws.completion d E) z =
    (value (Laws.completion d E) v:ℂ) * (herm v z)^d +
      (n:ℂ)⁻¹ * (T2 (two t) (Directions.scaled z) * (herm v z)^(d-2) +
        T3 (three t) (Directions.scaled z) * (herm v z)^(d-3) +
        T4 (four t) (Directions.scaled z) * (herm v z)^(d-4))

structure Witness (d : ℕ) (E : System n) (v : Vec (Fin n)) (t : Shift.Table n) : Prop where
  regular : Rank.Regular (Directions.scaled v) t (1-value (Laws.completion d E) v)
  profile : Laws.linear v = 0 → Rank.Profile (Directions.scaled v) t
    (1-value (Laws.completion d E) v) (d.choose 2) (Series.bonus d)
  short : d = 3 → four t = 0
  identity : Formula d E v t

def Build (d : ℕ) : Prop :=
  ∀ {n : ℕ}, 10 ≤ n → ∀ {E : System n}, IsDesign d E →
    ∀ {ε : ℝ}, ε ≤ 1/10^100 → ∀ {v}, Peak (Laws.completion d E) ε v →
    ∃ t, Witness d E v t

theorem sufficient (h3 : Build 3) (h4 : Build 4) : KernelExpansion := by
  intro m hm b hl hu F hF e _ he y hy _
  have hb : Build b := by interval_cases b; exact h3; exact h4
  obtain ⟨s,hs⟩ := hb hm hF he hy
  exact ⟨s,hs.regular,hs.profile,hs.short,hs.identity⟩

/-- Conditions inherited from a stationary unit vector. -/
structure Point (u : Phase n) (a : ℝ) : Prop where
  pos : 0 < n
  high : 3/4 ≤ a
  low : a ≤ 1
  tiny : 1-a ≤ 1/10^100
  unit : ∑ x, ‖u x‖^2 = (n:ℝ)
  bounded : ∀ x, ‖u x‖ ≤ 2
  total : ∑ x, |delta u x| ≤ 10*n*(1-a)

/-- The last contraction of the two-place average is the stationary equation. -/
structure Pair (u : Phase n) (a : ℝ) (B : Vec2 n) : Prop where
  sym : Sym2 B
  last : ∀ x, ∑ y, B x y * u y = (n:ℂ)*a*conj (u x)
  bounded : ∀ x y, ‖B x y‖ ≤ 4
  energy : ∑ x, ∑ y, ‖B x y‖^2 ≤ (n:ℝ)^2
  diag : ∑ x, u x = 0 → ∀ x, B x x = 0

structure Triple (u : Phase n) (B : Vec2 n) (C : Vec3 n) : Prop where
  sym : Sym3 C
  last : ∀ x y, ∑ z, C x y z * u z = (n:ℂ)*B x y

structure Quad (u : Phase n) (C : Vec3 n) (D : Vec4 n) : Prop where
  sym : Sym4 D
  last : ∀ x y z, ∑ w, D x y z w * u w = (n:ℂ)*C x y z

end

end SteinerMaxima.Kernels
