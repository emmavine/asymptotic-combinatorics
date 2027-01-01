module

/- Adapted from ProperPlex/Uniform/Boxes.lean of the library ProperPlex. -/

public import Splitting.Port.Uniform.Scale
public import Splitting.Port.Tails.Main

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

variable {η : ℝ}

variable [NeZero n]

/-- Every low class contributes a positive real part on its full central box. -/
theorem Large.boxes (h : Large α m η L n r) (ha : 0 < α) (hL : Adequate m α L)
    (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hk : Splitting.Sizes α ρ ok k) (hp : Law A n r ρ α k b (active A X) G p)
    (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (u : Domain b V (modulus n)) (hu : u ∈ s.centers)
    (he : action A (active A X) p (angles u) ≤ α^2 * (r : ℝ)^4) :
    Real.exp (-action A (active A X) p (angles u) / 2) * (gain L / 2) *
      boxMass A k p Γ b (modulus n) (width n r) ≤ ∑ z ∈ box Γ b (modulus n) (width n r),
        (integrand A k p (angles (u+z))).re := by
  have hb : Border A k p Γ n r b (modulus n) :=
    s.annulus h.scale ha h.tails hg hc hp (fun i => (hk.2 i).2) hv hgrid
  have hz : Stationary A (active A X) p u (1/(r : ℝ)) :=
    s.stationary h.scale (tailOrder_m h.tails) hv hg hp hu
  have hα := admissible_le hk (hg.degree_pos h.scale.n_pos) b
  exact low_box h.fine h.scale ha hα hL h.ready hv hg hc hk hp hb u he hz

end

end ProperPlex.Central
