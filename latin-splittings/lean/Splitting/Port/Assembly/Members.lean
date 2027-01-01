module

/- Adapted from ProperPlex/Assembly/Members.lean of the library ProperPlex. -/

public import Splitting.Port.Assembly.Compare

/-! # Summation over the classes, keeping only the gain at zero -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K L η : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem Classes.member_lower (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (hlow : ∀ u ∈ s.centers, action A (active A X) p (angles u) ≤ α ^ 2 * (r : ℝ) ^ 4 →
        Real.exp (-action A (active A X) p (angles u) / 2) * (gain L / 2) *
          boxMass A k p Γ b (modulus n) (width n r) ≤
            ∑ y ∈ box Γ b (modulus n) (width n r), (integrand A k p (angles (u + y))).re) (hu : u ∈ s.centers) :
    (if u = 0 then gain L / 2 * boxMass A k p Γ b (modulus n) (width n r) else 0) -
        Real.exp (-5 * tailCost α r) * boxMass A k p Γ b (modulus n) (width n r) ≤
      ∑ a ∈ s.members u, (integrand A k p (angles a)).re := by
  by_cases hh : action A (active A X) p (angles u) ≤ α ^ 2 * (r : ℝ) ^ 4
  · have hb := s.box_compare hs ha hr hg hc hp hk hv hgrid hu
    have hl := hlow u hu hh
    split
    · next hu =>
      subst u
      rw [angles_zero, action_zero, neg_zero, zero_div, Real.exp_zero, one_mul] at hl
      linarith only [hb, hl]
    · have h₁ := zero_le_one.trans
        (one_le_boxMass A k hp.total Γ b (modulus n) (growth_of_scale hs).width_pos.le)
      have h₂ := gain_pos L
      have h₃ := le_trans (by positivity) hl
      linarith only [hb, h₃]
  · have hz : u ≠ 0 := by
      rintro rfl
      rw [angles_zero, action_zero] at hh
      exact hh (by positivity)
    rw [if_neg hz, zero_sub]
    exact (neg_le_neg (s.high hs ha hr hg hc hp hk hv hgrid hu (le_of_not_ge hh))).trans
      (integrand_sum_neg _ _ _ _)

theorem Classes.level_lower (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (hlow : ∀ u ∈ s.centers, action A (active A X) p (angles u) ≤ α ^ 2 * (r : ℝ) ^ 4 →
        Real.exp (-action A (active A X) p (angles u) / 2) * (gain L / 2) *
          boxMass A k p Γ b (modulus n) (width n r) ≤
            ∑ y ∈ box Γ b (modulus n) (width n r), (integrand A k p (angles (u + y))).re) :
    gain L / 2 * boxMass A k p Γ b (modulus n) (width n r) -
        s.centers.card * (Real.exp (-5 * tailCost α r) * boxMass A k p Γ b (modulus n) (width n r)) ≤
      ∑ a ∈ level A (active A X) p n r b (modulus n) (cutoff m),
        (integrand A k p (angles a)).re := by
  rw [s.sum_level]
  have h := sum_le_sum (s := s.centers) fun u hu =>
    s.member_lower hs ha hr hg hc hp hk hv hgrid hlow hu
  rwa [sum_sub_distrib, sum_ite_eq', if_pos s.zero, sum_const, nsmul_eq_mul] at h

end ProperPlex.Fourier

end
