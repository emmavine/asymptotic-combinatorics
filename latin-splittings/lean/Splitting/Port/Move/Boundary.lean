module

/- Adapted from ProperPlex/Move/Boundary.lean of the library ProperPlex. -/

public import Splitting.Port.Move.Jet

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

variable {K : ℝ}

variable {f : E} {N R P : ℝ} {h : Fine (n : ℝ) r M}

theorem Rounded.boundary (hz : Rounded n (U.u e i) z) (h : Fine (n : ℝ) r M)
    (ht : triples A) (hs : Scale n r) (hl : Law A n r ρ α k b D G p)
    (hr : Ratio A k p Γ n r z e i) (hb : Border A k p Γ n r b M) :
    (hz.shift h ht hs hl hr).Boundary := by
  let S := box Γ b M (width n r)
  let Z := boxMass A k p Γ b M (width n r)
  let w := gridWeight A k p (b := b) (M := M)
  have hz' : 0 < Z := zero_lt_one.trans_le (one_le_boxMass A k hl.total Γ b M h.width_pos.le)
  have he (a : Domain b V M) : |w a / Z| = w a / Z :=
    abs_of_nonneg (div_nonneg (gridWeight_nonneg _ _ _ a) hz'.le)
  change (∑ a ∈ shiftSet z S \ S, |w a / Z|) +
    (∑ a ∈ S \ shiftSet z S, |w a / Z|) ≤ _
  simp_rw [he]
  rw [← sum_div,← sum_div,← add_div,div_le_iff₀ hz']
  exact (sum_boundary_le h.width_pos.le (hz.mem h Γ) w (gridWeight_nonneg A k p)).trans
    (hb.trans (mul_le_mul_of_nonneg_right h.boundary hz'.le))

end

end ProperPlex.Central
