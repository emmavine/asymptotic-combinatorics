module

/- Adapted from ProperPlex/Central/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Central.Control

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Selection Probabilities Fourier Covariance Window Stein
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Γ : Gauges A ok}
  {U : Directions b A q w D p} {M : ℕ} [NeZero M] {L : ℝ} {a z : Domain b V M}
  {e : E} {i j : Fin m}

def expansion (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (a x : Domain b V M) : ℂ :=
  Box.char (cubicPhase A D p x + mixedPhase A D p a x)

theorem expansion_norm (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (a x : Domain b V M) : ‖expansion A D p a x‖ = 1 :=
  Box.norm_char _

theorem weighted (Γ : Gauges A ok) (hs : Scale n r) (hl : Law A n r ρ α k b D G p)
    (U : Directions b A q w D p) (a : Domain b V M) :
    let B := model Γ hs hl U M
    (B.E fun x => Box.char (B.F x + B.quad (tilt A D p a) x)).re =
      (∑ x ∈ box Γ b M (width n r), gridWeight A k p x * (expansion A D p a x).re) /
        boxMass A k p Γ b M (width n r) := by
  dsimp only
  simp_rw [Box.E,cubic_phase,mixed_phase]
  rw [Complex.re_sum,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change gridWeight A k p x / boxMass A k p Γ b M (width n r) *
    (expansion A D p a x).re = _
  ring

theorem positive_sum (Γ : Gauges A ok) (hs : Scale n r) (hl : Law A n r ρ α k b D G p)
    (U : Directions b A q w D p) (a : Domain b V M)
    (hr : Ready n r L) (hb : Controlled (model Γ hs hl U M) n r L)
    (hz : ∀ j, ∃ s : Shift (model Γ hs hl U M) (step n) (slack n) (radius n r) j, s.Boundary)
    (hc : SmallTilt (model Γ hs hl U M) n r L (tilt A D p a)) :
    gain L * boxMass A k p Γ b M (width n r) ≤
      ∑ x ∈ box Γ b M (width n r), gridWeight A k p x * (expansion A D p a x).re := by
  have hh := Window.positive hr hb hz hc
  have ht := weighted Γ hs hl U a
  dsimp only at ht
  rw [ht,le_div_iff₀ (zero_lt_one.trans_le
    (one_le_boxMass A k hl.total Γ b M hr.width_pos.le))] at hh
  exact hh

end

end ProperPlex.Central
