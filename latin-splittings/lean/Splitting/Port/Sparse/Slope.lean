module

/- Adapted from ProperPlex/Sparse/Slope.lean of the library ProperPlex. -/

public import Splitting.Port.Sparse.Bend
public import Splitting.Port.Sparse.Split

/-! # Variation of the linear term on cells touching the support -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier.Sparse

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w M : ℕ} [NeZero M] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V M}

theorem Split.agree (t : Split L z y r h) (u : Domain b V M) {e : E}
    (he : e ∉ touching A L) (i j : Fin m) :
    d A (angles (u + z)) e i j = d A (angles u) e i j := by
  have hc (a : Fin m) : cell A (angles (u + z)) e a = cell A (angles u) e a := by
    by_cases ha : a = b
    · simp [ha]
    simp only [cell, extend_ne _ ha, cellSum]
    refine sum_congr rfl fun v hv => ?_
    have hl : v ∉ L := fun hl => he (mem_biUnion.mpr ⟨v, hl, mem_star.mpr hv⟩)
    rw [angles_apply, Pi.add_apply, t.support _ v hl, add_zero, angles_apply]
  rw [d, d, hc, hc]

theorem Split.slope_restrict (t : Split L z y r h) (u : Domain b V M) (A : E → Finset V)
    (D : Finset E) (p : E → Fin m → ℝ) :
    slope A D p (angles (u + z)) (angles y) - slope A D p (angles u) (angles y) =
      slope A (D ∩ touching A L) p (angles (u + z)) (angles y) -
        slope A (D ∩ touching A L) p (angles u) (angles y) := by
  simp only [slope, ← sum_sub_distrib]
  exact (sum_subset inter_subset_left fun e hd he =>
    by simp [t.agree u (fun ht => he (mem_inter.mpr ⟨hd, ht⟩))]).symm

theorem scalar_diff (x y t : ℝ) :
    |x * t - y * t| ≤ (x ^ 2 + y ^ 2) / 128 + 64 * t ^ 2 := by
  rw [abs_le]
  constructor
  · linarith only [sq_nonneg (x + 64 * t), sq_nonneg (y - 64 * t)]
  · linarith only [sq_nonneg (x - 64 * t), sq_nonneg (y + 64 * t)]

theorem slope_diff (hp : ∀ e i, 0 ≤ p e i) (A : E → Finset V) (D : Finset E)
    (θ φ η : Angles b V) :
    |slope A D p θ η - slope A D p φ η| ≤
      (action A D p θ + action A D p φ) / 64 + 64 * bend A D p η := by
  have h (e : E) (i j : Fin m) :
      |p e i * p e j * d A θ e i j * increment A η e i j -
        p e i * p e j * d A φ e i j * increment A η e i j| ≤
      (p e i * p e j * d A θ e i j ^ 2 + p e i * p e j * d A φ e i j ^ 2) / 128 +
        64 * (p e i * p e j * increment A η e i j ^ 2) := by
    have hn := mul_nonneg (hp e i) (hp e j)
    rw [mul_assoc (p e i * p e j), mul_assoc (p e i * p e j), ← mul_sub, abs_mul,
      abs_of_nonneg hn]
    refine (mul_le_mul_of_nonneg_left (scalar_diff _ _ _) hn).trans_eq ?_
    ring
  simp only [slope, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h e i j))).trans_eq ?_
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, action, bend]
  ring

theorem action_subset (hp : ∀ e i, 0 ≤ p e i) (A : E → Finset V) (θ : Angles b V)
    (hs : G ⊆ D) : action A G p θ ≤ action A D p θ :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hs fun e _ _ =>
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hp e i) (hp e j)) (sq_nonneg _)) (by norm_num)

theorem Split.slope_change (t : Split L z y r h) (ht : triples A) (hl : LinearTriples A)
    (hp : ∀ e i, 0 ≤ p e i) (hs : ∀ e, ∑ i, p e i = 1) (u : Domain b V M) (D : Finset E) :
    |slope A D p (angles (u + z)) (angles y) - slope A D p (angles u) (angles y)| ≤
      (action A D p (angles (u + z)) + action A D p (angles u)) / 64 +
        64 * (768 * (L.card * (r : ℝ) ^ 2)) := by
  rw [t.slope_restrict u]
  apply (slope_diff hp _ _ _ _ _).trans
  refine add_le_add (div_le_div_of_nonneg_right (add_le_add
    (action_subset hp _ _ inter_subset_left) (action_subset hp _ _ inter_subset_left))
    (by norm_num)) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (bend_touch ht hl t.off hp hs inter_subset_right).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.right (Nat.cast_nonneg _)) (by norm_num))

end ProperPlex.Fourier.Sparse

end
