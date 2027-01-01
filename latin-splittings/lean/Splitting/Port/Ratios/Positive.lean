module

/- Adapted from ProperPlex/Ratios/Positive.lean of the library ProperPlex. -/

public import Splitting.Port.Ratios.Main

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

variable {T : ℝ} {w₁ w₂ : E → ℝ}

structure Adequate (m : ℕ) (α L : ℝ) : Prop extends Majorizes m α L where
  one : 1 ≤ L
  total : totalC m α ≤ L
  trace : traceC m α ≤ L

theorem adequate_exists (m : ℕ) (α : ℝ) : ∃ L, Adequate m α L := by
  let L := max (max (max (m : ℝ) (48 * pointC α)) (16*m*totalC m α))
    (max (max 1 (totalC m α)) (traceC m α))
  have hl : max (max (max (m : ℝ) (48 * pointC α)) (16*m*totalC m α))
    (max (max 1 (totalC m α)) (traceC m α)) ≤ L := le_rfl
  simp only [max_le_iff] at hl
  exact ⟨L,⟨hl.1.1.1,hl.1.1.2,hl.1.2⟩,hl.2.1.1,hl.2.1.2,hl.2.2⟩

theorem central_polynomial (h : Fine (n : ℝ) r M) (hs : Scale n r)
    (ha : 0 < α) (hu : α ≤ 1) (hL : Adequate m α L) (hr : Ready n r L)
    (hV : Fintype.card V ≤ 3*n) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hh : Splitting.Sizes α ρ ok k) (hl : Law A n r ρ α k b (active A X) G p)
    (hb : Border A k p Γ n r b M)
    (he : action A (active A X) p (angles a) ≤ α^2 * (r : ℝ)^4)
    (hz : Stationary A (active A X) p a (1 / (r : ℝ))) :
    gain L * boxMass A k p Γ b M (width n r) ≤ ∑ z ∈ box Γ b M (width n r),
      gridWeight A k p z * (expansion A (active A X) p a z).re := by
  obtain ⟨U⟩ := exists_directions hg hs hc ha hu hl
  have hw := controlled Γ hs hg hc hV ha hu hl U M hL.toMajorizes
  have hstep := shifts h hs ha hu (hL.colors.trans hr.bound) (hL.total.trans hr.bound)
    hV hg hc hl U hb
  have ht := small_tilt Γ hs ha hu hg hc hV hh hl U hL.one hL.colors hL.trace he hz
  exact positive_sum Γ hs hl U a hr hw hstep ht

end

end ProperPlex.Central
