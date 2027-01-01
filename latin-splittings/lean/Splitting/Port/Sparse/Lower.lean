module

/- Adapted from ProperPlex/Sparse/Lower.lean of the library ProperPlex. -/

public import Splitting.Port.Sparse.Split
public import Splitting.Port.Sparse.Energy

/-! # Lower bounds for the action of a sparse perturbation -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier.Sparse

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w M : ℕ} [NeZero M] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V M}

theorem Split.minimum (t : Split L z y r h) (s : Classes A D p Γ n r b M K C)
    (hs : Scale n r) (hu : u ∈ s.centers) :
    action A D p (angles u) ≤ action A D p (angles (u + z)) :=
  (s.perturb_zero hu (t.left.trans (by exact_mod_cast hs.le_pow (by decide : 2 ≤ 10)))).1

theorem Split.lower (t : Split L z y r h)
    (s : Classes A (active A X) p Γ n r b M K C) (hu : u ∈ s.centers)
    (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (ha : 0 < α) (hp : Law A n r ρ α k b (active A X) G p) (hh : width n r / 4 ≤ h) :
    α ^ 2 * ((n : ℝ) * distSq (angles z)) / 16 ≤ action A (active A X) p (angles (u + z)) := by
  have he := action_support hs hg hc.letters (t.few hs hh) ha hp t.vanish
  have hd := action_sub hp.nonneg A (active A X) (u + z) u
  rw [add_sub_cancel_left] at hd
  linarith only [he, hd, t.minimum s hs hu]

theorem Split.lower_card (t : Split L z y r h)
    (s : Classes A (active A X) p Γ n r b M K C) (hu : u ∈ s.centers)
    (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (ha : 0 < α) (hp : Law A n r ρ α k b (active A X) G p) (hh : width n r / 4 ≤ h) :
    α ^ 2 * L.card * (r : ℝ) ^ 4 / 256 ≤ action A (active A X) p (angles (u + z)) := by
  apply le_trans _ (t.lower s hu hs hg hc ha hp hh)
  linarith only [mul_le_mul_of_nonneg_left (t.cost hs hh) (sq_nonneg α)]

end ProperPlex.Fourier.Sparse

end
