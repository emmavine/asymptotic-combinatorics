module

/- Adapted from ProperPlex/Low/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Low.Trace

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

theorem small_tilt (Γ : Gauges A ok) (hs : Scale n r) (ha : 0 < α) (hu : α ≤ 1)
    (hg : Geometry A n ρ q w) (hc : Common A n r X G) (hV : Fintype.card V ≤ 3*n)
    (hh : Splitting.Sizes α ρ ok k) (hl : Law A n r ρ α k b (active A X) G p)
    (U : Directions b A q w (active A X) p)
    (h1 : 1 ≤ L) (hm : (m : ℝ) ≤ L) (ht : traceC m α ≤ L)
    (he : action A (active A X) p (angles a) ≤ α^2 * (r : ℝ)^4)
    (hz : Stationary A (active A X) p a (1 / (r : ℝ))) :
    SmallTilt (model Γ hs hl U M) n r L (tilt A (active A X) p a) := by
  have h := Low.of_action ha hc hl he
  have hsq := tilt_sq hs hl hu ha h he
  refine ⟨?_,hsq.trans (le_mul_of_one_le_left (by positivity) h1),?_⟩
  · rw [Box.mean,Fintype.sum_prod_type]
    exact (trace_bound hs ha hu hg hc hV hh hl U hsq (h.tilt_sum hs hg.three hl hz)).trans
      (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _))
  · exact (size_all hg hsq).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity))

end

end ProperPlex.Central
