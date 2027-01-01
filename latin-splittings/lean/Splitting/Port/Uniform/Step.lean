module

/- Adapted from ProperPlex/Uniform/Step.lean of the library ProperPlex. -/

public import Splitting.Port.Uniform.Boxes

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

/-- The finite summation step, separated from the choice of the two incidence structures. -/
def Combine (α : ℝ) (m : ℕ) (η L : ℝ) (n r : ℕ) [NeZero n] : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {ρ q w : ℕ} {b : Fin m} {A : E → Finset V} {k : Fin m → ℕ} {G : Finset E}
    {X : Finset V} {p : E → Fin m → ℝ} {ok : ℕ → Prop} {Γ : Gauges A ok}
    (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m))),
    Geometry A n ρ q w → Common A n r X G → Law A n r ρ α k b (active A X) G p →
    Splitting.Sizes α ρ ok k → Fintype.card V ≤ 3*n → GridGauges Γ b (modulus n) →
    (∀ u ∈ s.centers, action A (active A X) p (angles u) ≤ α^2 * (r : ℝ)^4 →
      Real.exp (-action A (active A X) p (angles u) / 2) * (gain L / 2) *
        boxMass A k p Γ b (modulus n) (width n r) ≤ ∑ z ∈ box Γ b (modulus n) (width n r),
          (integrand A k p (angles (u+z))).re) →
    Real.exp (-η * Fintype.card E) ≤ mass A k p

theorem Large.mass [NeZero n] (h : Large α m η L n r) (ha : 0 < α) (hL : Adequate m α L)
    (hj : Combine α m η L n r)
    (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hk : Splitting.Sizes α ρ ok k) (hp : Law A n r ρ α k b (active A X) G p)
    (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m))) :
    Real.exp (-η * Fintype.card E) ≤ ProperPlex.mass A k p :=
  hj s hg hc hp hk hv hgrid (h.boxes ha hL hg hc hk hp hv hgrid s)

end

end ProperPlex.Central
