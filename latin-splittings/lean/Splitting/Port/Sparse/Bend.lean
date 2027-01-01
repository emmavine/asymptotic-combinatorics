module

/- Adapted from ProperPlex/Sparse/Bend.lean of the library ProperPlex. -/

public import Splitting.Port.Sparse.Incidence

/-! # Bounding increments on cells incident with the heavy letters -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier.Sparse

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w M : ℕ} [NeZero M] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V M}

/-- Sum of squares over the free coordinates at one letter. -/
def siteSq (θ : Angles b V) (v : V) : ℝ := ∑ i, θ i v ^ 2

theorem siteSq_nonneg (θ : Angles b V) (v : V) : 0 ≤ siteSq θ v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem siteSq_angles (y : Domain b V M) : ∑ v, siteSq (angles y) v = distSq (angles y) := by
  simp only [siteSq, distSq, angles_dist, sq_abs]
  rw [sum_comm]

theorem cell_sq (ht : triples A) (θ : Angles b V) (e : E) (i : Fin m) :
    cell A θ e i ^ 2 ≤ 3 * ∑ v ∈ A e, siteSq θ v := by
  have he := sum_sq_bound (A e) (extend θ i)
  rw [ht, Nat.cast_ofNat] at he
  refine he.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (by norm_num))
  by_cases hi : i = b
  · subst i
    simpa using siteSq_nonneg θ v
  · rw [extend_ne θ hi]
    exact single_le_sum (f := fun a => θ a v ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (⟨i, hi⟩ : Free b))

theorem increment_sq (ht : triples A) (θ : Angles b V) (e : E) (i j : Fin m) :
    increment A θ e i j ^ 2 ≤ 768 * ∑ v ∈ A e, siteSq θ v := by
  rw [increment_eq, mul_pow]
  have hpi : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
  refine (mul_le_mul_of_nonneg_right hpi (sq_nonneg _)).trans ?_
  linarith only [cell_sq ht θ e i, cell_sq ht θ e j, sq_nonneg (cell A θ e i + cell A θ e j)]

theorem touch_squares (hl : LinearTriples A) (hy : ∀ i v, v ∈ L → angles y i v = 0) :
    (∑ e ∈ touching A L, ∑ v ∈ A e, siteSq (angles y) v) ≤ L.card * distSq (angles y) := by
  rw [swap_incidence A _ (fun _ v => siteSq (angles y) v), ← siteSq_angles, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sum_const, nsmul_eq_mul]
  by_cases hv : v ∈ L
  · simp [siteSq, fun i => hy i v hv]
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast touch_degree hl L hv) (siteSq_nonneg _ _)

theorem bend_touch (ht : triples A) (hl : LinearTriples A) (hy : ∀ i v, v ∈ L → angles y i v = 0)
    (hp : ∀ e i, 0 ≤ p e i) (hs : ∀ e, ∑ i, p e i = 1) (hd : D ⊆ touching A L) :
    bend A D p (angles y) ≤ 768 * (L.card * distSq (angles y)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (touch_squares hl hy) (by norm_num))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hd fun e _ _ =>
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => siteSq_nonneg _ _))
  refine sum_le_sum fun e _ => ?_
  exact (pairAvg_mono (hp e) (g := fun _ _ => 768 * ∑ v ∈ A e, siteSq (angles y) v)
    (increment_sq ht (angles y) e)).trans_eq (pairAvg_const (hs e) _)

end ProperPlex.Fourier.Sparse

end
