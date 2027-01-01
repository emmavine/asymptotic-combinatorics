module

public import ProperPlex.Window.Errors
public import ProperPlex.Window.Quadratic

@[expose] public section

namespace ProperPlex.Window
open Finset

noncomputable section

open Stein
variable {Ω J : Type} [Fintype J] {L R N : ℝ} {B : Box Ω J}

structure Controlled (B : Box Ω J) (N R L : ℝ) : Prop where
  number : (Fintype.card J : ℝ) ≤ L*N^2
  xs : ∀ a ω, ω ∈ B.S → |B.X a ω| ≤ radius N R
  coeff : ∀ a, |B.A a| ≤ 1
  entry : ∀ a b, |B.σ a b| ≤ L/N
  row : ∀ a, ∑ b, |B.σ a b| ≤ L
  symm : ∀ a b, B.σ a b = B.σ b a

structure SmallTilt (B : Box Ω J) (N R L : ℝ) (c : J → ℝ) : Prop where
  mean : |B.mean c| ≤ L/R
  energy : ∑ a, c a^2 ≤ L*R^4
  size : ∑ a, |c a| ≤ L*N*R^2

theorem Controlled.bounds (h : Ready N R L) (hb : Controlled B N R L) :
    Bounds B L (radius N R) (L/N) :=
  ⟨h.one,h.radius_pos.le,h.radius_le, div_nonneg h.pos.le h.n_pos.le,h.compare,hb.xs,
    hb.coeff,hb.entry,hb.row,hb.symm⟩

theorem positive [DecidableEq Ω] (h : Ready N R L) (hb : Controlled B N R L)
    (hs : ∀ a, ∃ s : Shift B (step N) (slack N) (radius N R) a, s.Boundary)
    {c : J → ℝ} (hc : SmallTilt B N R L c) :
    gain L ≤ (B.E fun ω => Box.char (B.F ω + B.quad c ω)).re := by
  have ht : Steps B (step N) (slack N) (radius N R) := ⟨h.steps hb.number,hs⟩
  exact box_positive (hb.bounds h) (fun _ => ht.relations (hb.bounds h) h.slope)
    (h.cost_bound hb.number) (h.cubic_bound hb.number) c
    (h.quadratic_bound _ hc.mean hc.energy hc.size)

end

end ProperPlex.Window
