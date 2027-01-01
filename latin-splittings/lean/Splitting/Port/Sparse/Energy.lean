module

/- Adapted from ProperPlex/Sparse/Energy.lean of the library ProperPlex. -/

public import Splitting.Port.Sparse.Incidence

/-! # Energy carried by the isolated letters of a small support -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier.Sparse

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w M : ℕ} [NeZero M] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V M}

theorem energy_support (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hx : X.card ≤ r ^ 24) (hl : 24 * L.card ≤ n)
    {f : V → ℝ} (hf : ∀ v ∉ L, f v = 0) :
    (n : ℝ) / 4 * (∑ v, turnDist (f v) ^ 2) ≤ restrictedEnergy A (active A X) f := by
  have he : (∑ v, turnDist (f v) ^ 2) = ∑ v ∈ L, turnDist (f v) ^ 2 :=
    (sum_subset (subset_univ L) fun v _ hv => by simp [hf v hv]).symm
  rw [he, mul_sum]
  calc
    _ ≤ ∑ v ∈ L, ∑ e ∈ isolated A X L v, turnDist (cellSum A f e) ^ 2 := by
      refine sum_le_sum fun v _ => ?_
      calc
        _ ≤ (isolated A X L v).card * turnDist (f v) ^ 2 :=
          mul_le_mul_of_nonneg_right (isolated_many hs hg hx hl v) (sq_nonneg _)
        _ = _ := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun e he => ?_
          obtain ⟨hv, _, hu⟩ := mem_isolated.mp he
          rw [cellSum, sum_eq_single_of_mem v hv (fun u he hne => hf u (hu u he hne))]
    _ ≤ _ := by
      rw [← sum_biUnion (isolated_disjoint A X L)]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro e he
      obtain ⟨v, _, h⟩ := mem_biUnion.mp he
      exact (mem_isolated.mp h).2.1

theorem action_support (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hx : X.card ≤ r ^ 24) (hl : 24 * L.card ≤ n)
    (ha : 0 < α) (hp : Law A n r ρ α k b (active A X) G p)
    {θ : Angles b V} (hθ : ∀ i v, v ∉ L → θ i v = 0) :
    α ^ 2 * ((n : ℝ) / 4 * distSq θ) ≤ action A (active A X) p θ := by
  apply le_trans _ (action_bounds ha hp θ).1
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [distSq, mul_sum]
  exact sum_le_sum fun i _ => energy_support hs hg hx hl (hθ i)

theorem d_sub_sq (A : E → Finset V) (x y : Domain b V M) (e : E) (i j : Fin m) :
    d A (angles (x - y)) e i j ^ 2 ≤
      2 * (d A (angles x) e i j ^ 2 + d A (angles y) e i j ^ 2) := by
  have he := ((angles_sub x y).cell A e i).sub ((angles_sub x y).cell A e j)
  rw [cell_sub, cell_sub, sub_sub_sub_comm] at he
  rw [← sq_abs, d_abs, he.turnDist_eq, ← sq_abs (d A (angles x) e i j),
    ← sq_abs (d A (angles y) e i j), d_abs, d_abs,
    mul_pow (2 * Real.pi), mul_pow (2 * Real.pi), mul_pow (2 * Real.pi)]
  refine (mul_le_mul_of_nonneg_left (turnDist_sub_sq_le _ _) (sq_nonneg _)).trans_eq ?_
  ring

theorem action_sub (hp : ∀ e i, 0 ≤ p e i) (A : E → Finset V) (D : Finset E)
    (x y : Domain b V M) :
    action A D p (angles (x - y)) ≤ 2 * (action A D p (angles x) + action A D p (angles y)) := by
  have he : (∑ e ∈ D, ∑ i, ∑ j, p e i * p e j * d A (angles (x - y)) e i j ^ 2) ≤
      ∑ e ∈ D, ∑ i, ∑ j, p e i * p e j * (2 * (d A (angles x) e i j ^ 2 +
        d A (angles y) e i j ^ 2)) :=
    sum_le_sum fun e _ => sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (d_sub_sq A x y e i j) (mul_nonneg (hp e i) (hp e j))
  simp only [← mul_assoc, mul_right_comm _ (2 : ℝ), mul_add, sum_add_distrib, ← sum_mul] at he
  unfold action
  linarith only [he]

end ProperPlex.Fourier.Sparse

end
