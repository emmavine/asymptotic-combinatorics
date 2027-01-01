module

/- Adapted from ProperPlex/Sparse/Split.lean of the library ProperPlex. -/

public import Splitting.Port.CellBounds.Main

/-! # Splitting a grid point by letters -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier.Sparse

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w M : ℕ} [NeZero M] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V M}

/-- The first grid point is supported on L. The second vanishes on L. -/
structure Split (L : Finset V) (z y : Domain b V M) (r : ℕ) (h : ℝ) : Prop where
  support : ∀ i v, v ∉ L → z (i, v) = 0
  off : ∀ i v, v ∈ L → angles y i v = 0
  heavy : ∀ v ∈ L, ∃ i, h < |angles z i v|
  light : ∀ i v, |angles y i v| ≤ h
  left : distSq (angles z) ≤ (r : ℝ) ^ 2
  right : distSq (angles y) ≤ (r : ℝ) ^ 2

theorem Split.vanish (t : Split L z y r h) (i : Free b) (v : V) (hv : v ∉ L) :
    angles z i v = 0 := by rw [angles_apply, t.support i v hv, coord_zero]

theorem exists_split (hC : C ≤ r) (hx : distSq (angles x) ≤ C * r) (h : ℝ) (hh : 0 ≤ h) :
    ∃ (L : Finset V) (z y : Domain b V M), x = z + y ∧ Split L z y r h := by
  classical
  let L := univ.filter fun v => ∃ i, h < |angles x i v|
  let z : Domain b V M := fun a => if a.2 ∈ L then x a else 0
  let y : Domain b V M := fun a => if a.2 ∈ L then 0 else x a
  have hb : distSq (angles x) ≤ (r : ℝ) ^ 2 :=
    hx.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
  have hz (i : Free b) (v : V) : angles z i v = if v ∈ L then angles x i v else 0 := by
    by_cases hv : v ∈ L <;> simp [angles_apply, z, hv]
  have hy (i : Free b) (v : V) : angles y i v = if v ∈ L then 0 else angles x i v := by
    by_cases hv : v ∈ L <;> simp [angles_apply, y, hv]
  refine ⟨L, z, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext a
    by_cases ha : a.2 ∈ L <;> simp [z, y, ha]
  · intro i v hv
    simp [z, hv]
  · intro i v hv
    rw [hy, if_pos hv]
  · intro v hv
    obtain ⟨i, hi⟩ := (mem_filter.mp hv).2
    exact ⟨i, by rwa [hz, if_pos hv]⟩
  · intro i v
    rw [hy]
    split
    · simpa using hh
    · exact le_of_not_gt fun hg => by exact ‹v ∉ L› (mem_filter.mpr ⟨mem_univ _, i, hg⟩)
  · refine le_trans ?_ hb
    refine sum_le_sum fun i _ => sum_le_sum fun v _ => ?_
    rw [hz]
    split <;> simp [sq_nonneg]
  · refine le_trans ?_ hb
    refine sum_le_sum fun i _ => sum_le_sum fun v _ => ?_
    rw [hy]
    split <;> simp [sq_nonneg]

theorem Split.cost (t : Split L z y r h) (hs : Scale n r) (hh : width n r / 4 ≤ h) :
    (L.card : ℝ) * (r : ℝ) ^ 4 / 16 ≤ n * distSq (angles z) := by
  have hg := growth_of_scale hs
  have he : (L.card : ℝ) * (width n r / 4) ^ 2 ≤ distSq (angles z) := by
    rw [distSq, sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := L) fun v =>
      sum_nonneg fun _ _ => sq_nonneg _)
    refine sum_le_sum fun v hv => ?_
    obtain ⟨i, hi⟩ := t.heavy v hv
    refine le_trans ?_ (single_le_sum (f := fun a => turnDist (angles z a v) ^ 2)
      (fun a _ => sq_nonneg _) (mem_univ i))
    rw [angles_dist]
    exact pow_le_pow_left₀ (div_nonneg hg.width_pos.le (by norm_num)) (hh.trans hi.le) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n))
  rw [div_pow, hg.width_sq]
  have hn := hg.n_pos
  exact le_of_eq (by field_simp; ring)

theorem Split.few (t : Split L z y r h) (hs : Scale n r) (hh : width n r / 4 ≤ h) :
    24 * L.card ≤ n := by
  have he := (t.cost hs hh).trans (mul_le_mul_of_nonneg_left t.left (Nat.cast_nonneg n))
  have hr := (growth_of_scale hs).large
  have hr' : 384 ≤ (r : ℝ) ^ 2 := by nlinarith
  have hn : 24 * (L.card : ℝ) ≤ n := by
    apply le_of_mul_le_mul_right _ (pow_pos (growth_of_scale hs).r_pos 2)
    linarith only [he, mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ (L.card : ℝ) * (r : ℝ) ^ 2)]
  exact_mod_cast hn

end ProperPlex.Fourier.Sparse

end
