module

/- Adapted from ProperPlex/Sparse/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Sparse.Errors

/-! # Weight bounds for sparse and for uniformly small translations -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier.Sparse

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem tilt_small (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hp : Law A n r ρ α k b D G p) (hy : ∀ i v, |angles y i v| ≤ 2 * width n r)
    (u : Domain b V (modulus n)) :
    gridWeight A k p (u + y) ≤ gridWeight A k p y * Real.exp
      (-action A D p (angles u) / 16 - slope A D p (angles u) (angles y) / 2 + 1 / 2) := by
  have hw := (growth_of_scale hs).width_pos
  apply (gridWeight_tilt hp u (Congruent.refl (angles y))
    (increment_abs_le hg.three (by positivity) hy) (growth_of_scale hs).width_increment).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (add_le_add_right (sixth_error hs hg D) _)) (gridWeight_nonneg _ _ _ _)

theorem slope_small (s : Classes A D p Γ n r b (modulus n) K C) (hu : u ∈ s.centers)
    (hs : Scale n r) (hm : m ≤ r) (hv : Fintype.card V ≤ 3 * n) (hg : Geometry A n ρ q w)
    (hp : Law A n r ρ α k b D G p) (hy : ∀ i v, |angles y i v| ≤ 2 * width n r) :
    |slope A D p (angles u) (angles y)| ≤ 1 :=
  (s.slope_bound hu hs.r_pos hg.reg hg.degree_hi hv hp
    (fun i v => (hy i v).trans (by linarith only [(growth_of_scale hs).width_small]))).trans
      (slope_unit hs hm)

theorem box_weight (s : Classes A D p Γ n r b (modulus n) K C) (hu : u ∈ s.centers)
    (hs : Scale n r) (hm : m ≤ r) (hv : Fintype.card V ≤ 3 * n) (hg : Geometry A n ρ q w)
    (hp : Law A n r ρ α k b D G p) (hk : ∀ i, ok (k i))
    (hy : y ∈ box Γ b (modulus n) (2 * width n r)) :
    gridWeight A k p (u + y) ≤
      gridWeight A k p y * Real.exp (1 - action A D p (angles u) / 16) := by
  obtain ⟨g, hg', hx⟩ := mem_box.mp hy
  have he : gridWeight A k p (u + (y - g)) = gridWeight A k p (u + y) := by
    rw [← gridWeight_gauge hg' hk p (u + (y - g)), add_assoc, sub_add_cancel]
  have hw : gridWeight A k p (y - g) = gridWeight A k p y := by
    rw [← gridWeight_gauge hg' hk p (y - g), sub_add_cancel]
  rw [← he, ← hw]
  apply (tilt_small hs hg hp hx u).trans
  apply mul_le_mul_of_nonneg_left _ (gridWeight_nonneg _ _ _ _)
  rw [Real.exp_le_exp]
  linarith only [(abs_le.mp (slope_small s hu hs hm hv hg hp hx)).1]

theorem Split.weight (t : Split L z y r h)
    (s : Classes A (active A X) p Γ n r b (modulus n) K C) (hu : u ∈ s.centers)
    (hs : Scale n r) (hm : m ≤ r) (hv : Fintype.card V ≤ 3 * n) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (ha : 0 < α) (hp : Law A n r ρ α k b (active A X) G p)
    (hh : width n r / 4 ≤ h) (hh' : h ≤ width n r) (ha' : 10 ^ 10 ≤ α ^ 2 * r) :
    gridWeight A k p (u + z + y) ≤ gridWeight A k p y * Real.exp
      (1 - action A (active A X) p (angles u) / 64 - α ^ 2 * L.card * (r : ℝ) ^ 4 / 16384) := by
  have hy (i v) : |angles y i v| ≤ 2 * width n r :=
    (t.light i v).trans (hh'.trans (by linarith only [(growth_of_scale hs).width_pos]))
  apply (tilt_small hs hg hp hy (u + z)).trans
  apply mul_le_mul_of_nonneg_left _ (gridWeight_nonneg _ _ _ _)
  rw [Real.exp_le_exp]
  linarith only [(abs_le.mp (slope_small s hu hs hm hv hg hp hy)).1, t.minimum s hs hu,
    (abs_le.mp (t.absorb s hu hs hg hc ha hp hh ha')).1, t.lower_card s hu hs hg hc ha hp hh]

end ProperPlex.Fourier.Sparse

end
