module

/- Adapted from ProperPlex/Assembly/Sum.lean of the library ProperPlex. -/

public import Splitting.Port.Assembly.Loss
public import Splitting.Port.Assembly.Members

/-! # Positive lower bound for the unnormalized real Fourier sum -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K L η : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem sum_lower_of_centers (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (hL : cost L + 100 ≤ (r : ℝ))
    (hlow : ∀ u ∈ s.centers, action A (active A X) p (angles u) ≤ α ^ 2 * (r : ℝ) ^ 4 →
        Real.exp (-action A (active A X) p (angles u) / 2) * (gain L / 2) *
          boxMass A k p Γ b (modulus n) (width n r) ≤
            ∑ y ∈ box Γ b (modulus n) (width n r), (integrand A k p (angles (u + y))).re) :
    gain L / 4 * boxMass A k p Γ b (modulus n) (width n r) ≤
      ∑ a : Domain b V (modulus n), (integrand A k p (angles a)).re := by
  let H := level A (active A X) p n r b (modulus n) (cutoff m)
  let f (a : Domain b V (modulus n)) := (integrand A k p (angles a)).re
  let Z := boxMass A k p Γ b (modulus n) (width n r)
  have hz : 0 ≤ Z := zero_le_one.trans
    (one_le_boxMass _ _ hp.total _ _ _ (growth_of_scale hs).width_pos.le)
  have hl := s.level_lower hs ha hr hg hc hp hk hv hgrid hlow
  have he := s.loss hs ha hr hL hz
  have hh : -(Real.exp (-6 * tailCost α r) * Z) ≤ ∑ a ∈ univ \ H, f a :=
    (neg_le_neg (above_relative hs hv hp Γ)).trans (integrand_sum_neg _ _ _ _)
  have hs' := sum_sdiff (f := f) (subset_univ H)
  unfold H f Z at *
  linarith only [hl, he, hh, hs']

theorem mass_exponential_of_centers (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (ht : ∑ i, k i = ρ) (hL : cost L + 100 ≤ (r : ℝ))
    (hlow : ∀ u ∈ s.centers, action A (active A X) p (angles u) ≤ α ^ 2 * (r : ℝ) ^ 4 →
        Real.exp (-action A (active A X) p (angles u) / 2) * (gain L / 2) *
          boxMass A k p Γ b (modulus n) (width n r) ≤
            ∑ y ∈ box Γ b (modulus n) (width n r), (integrand A k p (angles (u + y))).re) :
    Real.exp (-(400 * (m : ℝ) + 1) * n * r) ≤ mass A k p := by
  rw [le_mass_iff hg.reg ht (modulus_gt hs.n_pos hg.degree_hi) b p]
  apply (mass_grid hs hv b).trans
  apply (gain_quarter hL).trans
  exact (le_mul_of_one_le_right (div_nonneg (gain_pos L).le (by norm_num))
    (one_le_boxMass A k hp.total Γ b (modulus n) (growth_of_scale hs).width_pos.le)).trans
      (sum_lower_of_centers s hs ha hr hg hc hp hk hv hgrid hL hlow)

end ProperPlex.Fourier

end
