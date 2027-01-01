module

/- Adapted from ProperPlex/Cubic/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Cubic.Real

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

/-- Local comparison summed over a whole translated box. -/
theorem low_box (h : Fine (n : ℝ) r M) (hs : Scale n r)
    (ha : 0 < α) (hu : α ≤ 1) (hL : Adequate m α L) (hr : Ready n r L)
    (hV : Fintype.card V ≤ 3*n) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hh : Splitting.Sizes α ρ ok k) (hl : Law A n r ρ α k b (active A X) G p)
    (hb : Border A k p Γ n r b M) (a : Domain b V M)
    (he : action A (active A X) p (angles a) ≤ α^2 * (r : ℝ)^4)
    (hz : Stationary A (active A X) p a (1 / (r : ℝ))) :
    Real.exp (-action A (active A X) p (angles a) / 2) * (gain L / 2) *
      boxMass A k p Γ b M (width n r) ≤ ∑ z ∈ box Γ b M (width n r),
        (integrand A k p (angles (a+z))).re := by
  have hp := central_polynomial h hs ha hu hL hr hV hg hc hh hl hb he hz
  have hi := Low.of_action ha hc hl he
  have hbox := sum_le_sum (s := box Γ b M (width n r)) (fun z hz' =>
    hi.re_lower hs h hg hl (hL.colors.trans hr.bound) (fun i => (hh.2 i).2) hr hz hz')
  apply le_trans _ hbox
  simp_rw [mul_assoc (Real.exp _) (gridWeight A k p _) _, ← mul_sum]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  unfold boxMass at *
  linarith only [hp]

end

end ProperPlex.Central
