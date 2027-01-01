module

/- Adapted from ProperPlex/Linear/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Linear.Product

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

open Transfer

variable {g : Domain b V M}

def tail5 (A : E → Finset V) (D : Finset E) (a : Domain b V M) (T : ℝ) :=
  ∑ e ∈ D, 12 * (envelope A a e + T)^5

theorem Low.character (hs : Scale n r) (h : Fine (n : ℝ) r M) (ht : triples A)
    (hl : Law A n r ρ α k b D G p) (hk : ∀ i, ok (k i))
    (hz : z ∈ box Γ b M (width n r)) (ha : Low A D r a) :
    NearPhase (integrand A k p (angles (a+z))) (Box.char (third A D p a z))
      (tail5 A D a (96*width n r) + 8*m/(n : ℝ)^10) := by
  obtain ⟨y,hy⟩ := decomposition h ht hl hk hz a
  have hw := h.width_pos
  have hc (e) (he : e ∈ D) :
      NearPhase (centerChar (p e) (together A p a z e))
        (Box.char (cubicCell (p e) (together A p a z e)))
        (12 * (envelope A a e + 96*width n r)^5) := by
    have hu := envelope_nonneg A a e
    have hv := (ha.envelope_le he).trans (short_scale hs)
    refine ⟨Box.norm_char _,character_error (hl.nonneg e) (hl.total e)
      (together_zero hl a z e) (fun i => ?_) (by positivity)
      (by linarith only [hv,h.width_upper])⟩
    exact (abs_add_le _ _).trans (add_le_add (noise_le_envelope hl a e i)
      (noise_box hs ht hl (in_double hw.le hz) e i))
  have ho := (NearPhase.prod D hc).mul (ha.wave hl y)
  rw [mul_one,NearPhase.phase_char] at ho
  rw [hy]
  exact ho

end

end ProperPlex.Central
