module

public import PerfectCovers.Rounding.Skeleton
public import PerfectCovers.Rounding.Rays

@[expose] public section

/-! A separated family with approximate operations carries an exact abelian group law. -/

namespace PerfectCovers.Half.Round

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {u v w z : Point n}
  {A B : Finset (Point n)} {K M N P R δ ε : ℝ}

variable {H : Type} {s : H → Point n}

/-- Approximate multiplication and inversion on the family, without assuming any
associativity, commutativity, or cancellation laws on its index type. -/
structure Operations (s : H → Point n) (M : ℝ) (zero : H)
    (inv : H → H) (op : H → H → H) : Prop where
  flat : ∀ g, Half.flat (s g)
  bound : 0 ≤ M
  unique : ∀ g h, Rays (16*M) (s g) (s h) → g = h
  unit : Rays M (s zero) 1
  inverse : ∀ g, Rays M (s (inv g)) (conjugate (s g))
  mul : ∀ g h, Rays M (s (op g h)) (s g * s h)

namespace Operations

variable {e : H} {neg : H → H} {op : H → H → H}
  (a : Operations s M e neg op)

include a

theorem comm (g h : H) : op g h = op h g := by
  have hh := a.mul h g
  rw [mul_comm] at hh
  exact a.unique _ _ (((a.mul g h).trans hh.symm).mono (by linarith [a.bound]))

theorem left_unit (g : H) : op e g = g := by
  have hh := a.unit.mul_right (a.flat g)
  rw [one_mul] at hh
  exact a.unique _ _ (((a.mul e g).trans hh).mono (by linarith [a.bound]))

theorem left_inverse (g : H) : op (neg g) g = e := by
  have hh := (a.inverse g).mul_right (a.flat g)
  rw [(a.flat g).conj_mul] at hh
  have h := ((a.mul (neg g) g).trans hh).trans a.unit.symm
  exact a.unique _ _ (h.mono (by linarith [a.bound]))

theorem assoc (g h k : H) : op (op g h) k = op g (op h k) := by
  have h1 := (a.mul (op g h) k).trans ((a.mul g h).mul_right (a.flat k))
  have h2 := (a.mul g (op h k)).trans ((a.mul h k).mul_left (a.flat g))
  rw [mul_assoc] at h1
  exact a.unique _ _ ((h1.trans h2.symm).mono (by linarith))

theorem group : ∃ _ : AddCommGroup H, ∀ g h : H, Rays M (s (g+h)) (s g * s h) := by
  let _ : Add H := ⟨op⟩
  let _ : Zero H := ⟨e⟩
  let _ : Neg H := ⟨neg⟩
  let _ : AddCommGroup H :=
    { AddGroup.ofLeftAxioms a.assoc a.left_unit a.left_inverse with add_comm := a.comm }
  exact ⟨inferInstance,a.mul⟩

end Operations

end

end PerfectCovers.Half.Round
