module

/- Adapted from ProperPlex/Tails/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Tails.High

/-! # The boundary cost and the stationarity condition on every class centre -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem exp_tail_inv (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) :
    Real.exp (-5 * tailCost α r) ≤ 1 / (n : ℝ) ^ 100 := by
  have hn := (growth_of_scale hs).n_pos
  rw [neg_mul, Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (scale_exp hs) _).trans
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_ofNat]
  linarith only [tailCost_linear hs ha hr, tailCost_one hs ha hr]

theorem Classes.annulus (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n)) :
    (∑ a ∈ box Γ b (modulus n) (2 * width n r) \ box Γ b (modulus n) (width n r / 2),
      gridWeight A k p a) ≤ (1 / (n : ℝ) ^ 100) *
        boxMass A k p Γ b (modulus n) (width n r) :=
  (s.annulus_exp hs ha hr hg hc hp hk hv hgrid).trans (mul_le_mul_of_nonneg_right
    (exp_tail_inv hs ha hr) (zero_le_one.trans (one_le_boxMass _ _ hp.total _ _ _
      (growth_of_scale hs).width_pos.le)))

theorem Classes.boundary (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (hz : z ∈ box Γ b (modulus n) (width n r / 2)) :
    (∑ a ∈ shiftSet z (box Γ b (modulus n) (width n r)) \ box Γ b (modulus n) (width n r),
      gridWeight A k p a) +
    (∑ a ∈ box Γ b (modulus n) (width n r) \ shiftSet z (box Γ b (modulus n) (width n r)),
      gridWeight A k p a) ≤
        (1 / (n : ℝ) ^ 100) * boxMass A k p Γ b (modulus n) (width n r) :=
  (sum_boundary_le (growth_of_scale hs).width_pos.le hz _ (gridWeight_nonneg A k p)).trans
    (s.annulus hs ha hr hg hc hp hk hv hgrid)

theorem slope_scale (hs : Scale n r) (hm : m ≤ r) :
    96 * m * (n : ℝ) ^ 2 / modulus n ≤ 1 / (r : ℝ) := by
  have hn := hs.n_pos
  have hM : (0 : ℝ) < modulus n := by unfold modulus; positivity
  rw [div_le_div_iff₀ hM (growth_of_scale hs).r_pos, one_mul]
  have h : 96 * m * n ^ 2 * r ≤ modulus n := by
    calc
      _ ≤ n * n * n ^ 2 * n := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (le_trans (by have := hs.large; omega : 96 ≤ r) hs.r_le) (hm.trans hs.r_le))) hs.r_le
      _ = n ^ 5 := by ring
      _ ≤ n ^ 100 := Nat.pow_le_pow_right hs.n_pos (by decide)
      _ ≤ _ := by unfold modulus; omega
  exact_mod_cast h

theorem Classes.stationary (s : Classes A D p Γ n r b (modulus n) K C)
    (hs : Scale n r) (hm : m ≤ r) (hv : Fintype.card V ≤ 3 * n) (hg : Geometry A n ρ q w)
    (hp : Law A n r ρ α k b D G p) (hu : u ∈ s.centers) :
    ∀ x : Angles b V, (∀ i v, |x i v| ≤ 1) → |slope A D p (angles u) x| ≤ 1 / (r : ℝ) :=
  fun _ hx => (s.slope_bound hu hs.r_pos hg.reg hg.degree_hi hv hp hx).trans (slope_scale hs hm)

end ProperPlex.Fourier

end
