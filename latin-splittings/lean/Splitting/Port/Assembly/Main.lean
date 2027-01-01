module

/- Adapted from ProperPlex/Assembly/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Assembly.Sum

/-! # Final mass estimate from positive low-box sums -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K L η : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

/-- The box comparison may be supplied just at the selected class centres. -/
theorem mass_lower_of_centers (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (ht : ∑ i, k i = ρ) (hη : 0 < η) (hR : massOrder m L η ≤ r)
    (hlow : ∀ u ∈ s.centers, action A (active A X) p (angles u) ≤ α ^ 2 * (r : ℝ) ^ 4 →
        Real.exp (-action A (active A X) p (angles u) / 2) * (gain L / 2) *
          boxMass A k p Γ b (modulus n) (width n r) ≤
            ∑ y ∈ box Γ b (modulus n) (width n r), (integrand A k p (angles (u + y))).re) :
    Real.exp (-η * Fintype.card E) ≤ mass A k p := by
  apply le_trans _ (mass_exponential_of_centers s hs ha hr hg hc hp hk hv hgrid ht
    (massOrder_cost hR) hlow)
  rw [Real.exp_le_exp]
  linarith only [massOrder_volume hs hg hη hR]

/-- Supply the low-box estimate with its boundary and stationarity hypotheses.
Both hypotheses are discharged for the working decomposition. -/
theorem mass_lower (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (ht : ∑ i, k i = ρ) (hη : 0 < η) (hR : massOrder m L η ≤ r)
    (hlow : (∑ a ∈ box Γ b (modulus n) (2 * width n r) \ box Γ b (modulus n) (width n r / 2),
        gridWeight A k p a) ≤ (1 / (n : ℝ) ^ 100) * boxMass A k p Γ b (modulus n) (width n r) →
      ∀ u : Domain b V (modulus n), action A (active A X) p (angles u) ≤ α ^ 2 * (r : ℝ) ^ 4 →
      (∀ x : Angles b V, (∀ i v, |x i v| ≤ 1) →
        |slope A (active A X) p (angles u) x| ≤ 1 / (r : ℝ)) →
        Real.exp (-action A (active A X) p (angles u) / 2) * (gain L / 2) *
          boxMass A k p Γ b (modulus n) (width n r) ≤
            ∑ y ∈ box Γ b (modulus n) (width n r), (integrand A k p (angles (u + y))).re) :
    Real.exp (-η * Fintype.card E) ≤ mass A k p := by
  refine mass_lower_of_centers s hs ha hr hg hc hp hk hv hgrid ht hη hR ?_
  intro u hu he
  exact hlow (s.annulus hs ha hr hg hc hp hk hv hgrid) u he
    (s.stationary hs (tailOrder_m hr) hv hg hp hu)

end ProperPlex.Fourier

end
