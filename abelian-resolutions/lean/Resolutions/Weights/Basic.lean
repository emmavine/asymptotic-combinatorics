module

public import Resolutions.Steps

/-!
# The zero-sum system seen from a point, and an approximate right inverse of the incidence matrix
-/

@[expose] public section

namespace Resolutions.Wts

open Finset
open scoped Classical

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {K : ℕ} {V : Finset W} {E : Finset (Finset W)} {U : ι → Finset W}

/-- The number of blocks through a point is at most the number of classes. -/
theorem deg_le (S : Setting K V E U) {v : W} (hv : v ∈ V) : deg E v ≤ Fintype.card ι := by
  have := S.gaps.name v hv; omega

theorem card_sub_deg (S : Setting K V E U) {v : W} (hv : v ∈ V) : Fintype.card ι ≤ deg E v + K := by
  have h := S.gaps.name v hv
  have := S.gaps.name_le v hv
  omega

theorem card_ge (S : Setting K V E U) {v : W} (hv : v ∈ V) : Fintype.card W ≤ 2 * Fintype.card ι + K := by
  have := S.sys.degree v hv
  have := deg_le S hv
  omega

/-- The other points of the blocks through `v`. -/
def adj (E : Finset (Finset W)) (v : W) : Finset W := (E.filter fun t => v ∈ t).biUnion fun t => t.erase v

/-- Two blocks with two common points are equal. -/
theorem block_eq (S : Setting K V E U) {t t' : Finset W} (ht : t ∈ E) (ht' : t' ∈ E) {v w : W} (ne : v ≠ w)
    (hv : v ∈ t) (hw : w ∈ t) (hv' : v ∈ t') (hw' : w ∈ t') : t = t' := by
  have third : ∀ s ∈ E, v ∈ s → w ∈ s → s = insert v (insert w {-(v + w)}) := by
    intro s hs a b
    obtain ⟨-, c, z⟩ := S.sys.triple s hs
    have wv : w ∈ s.erase v := mem_erase.2 ⟨ne.symm, b⟩
    have one : ((s.erase v).erase w).card = 1 := by
      rw [card_erase_of_mem wv, card_erase_of_mem a, c]
    obtain ⟨u, hu⟩ := card_eq_one.1 one
    have e : s = insert v (insert w {u}) := by
      rw [← hu, insert_erase wv, insert_erase a]
    have um : u ∈ (s.erase v).erase w := hu ▸ mem_singleton_self u
    obtain ⟨uw, um'⟩ := mem_erase.1 um
    have uv := (mem_erase.1 um').1
    have sum : v + (w + u) = 0 := by
      have h := z
      rw [e, sum_insert (by simp [ne, Ne.symm uv]), sum_insert (by simp [Ne.symm uw]), sum_singleton] at h
      exact h
    have : u = -(v + w) := eq_neg_of_add_eq_zero_right (by rw [add_assoc]; exact sum)
    rw [e, this]
  rw [third t ht hv hw, third t' ht' hv' hw']

theorem sum_adj (S : Setting K V E U) (v : W) (z : W → ℝ) :
    ∑ t ∈ E.filter (fun t => v ∈ t), ∑ w ∈ t, z w = (deg E v : ℝ) * z v + ∑ w ∈ adj E v, z w := by
  have d : (E.filter fun t => v ∈ t : Set (Finset W)).PairwiseDisjoint fun t => t.erase v := by
    intro t ht t' ht' ne
    refine disjoint_left.2 fun w hw hw' => ne ?_
    obtain ⟨t1, v1⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨t2, v2⟩ := mem_filter.1 (mem_coe.1 ht')
    obtain ⟨wv, wt⟩ := mem_erase.1 hw
    exact block_eq S t1 t2 wv.symm v1 wt v2 (mem_erase.1 hw').2
  unfold adj
  rw [sum_biUnion d]
  have : ∀ t ∈ E.filter (fun t => v ∈ t), ∑ w ∈ t, z w = z v + ∑ w ∈ t.erase v, z w := fun t ht =>
    (add_sum_erase t z (mem_filter.1 ht).2).symm
  rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul]
  rfl

theorem adj_sub (S : Setting K V E U) (v : W) : adj E v ⊆ V.erase v := by
  intro w hw
  obtain ⟨t, ht, h⟩ := mem_biUnion.1 hw
  obtain ⟨wv, wt⟩ := mem_erase.1 h
  exact mem_erase.2 ⟨wv, (S.sys.triple t (mem_filter.1 ht).1).1 wt⟩

theorem card_adj (S : Setting K V E U) (v : W) : (adj E v).card = 2 * deg E v := by
  have h := sum_adj S v (fun _ => 1)
  have c : ∀ t ∈ E.filter (fun t => v ∈ t), ∑ _w ∈ t, (1 : ℝ) = 3 := by
    intro t ht
    rw [sum_const, (S.sys.triple t (mem_filter.1 ht).1).2.1]; simp
  rw [sum_congr rfl c, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h
  have h' : ((adj E v).card : ℝ) = 2 * (deg E v : ℝ) := by
    have e : ((E.filter fun t => v ∈ t).card : ℝ) = (deg E v : ℝ) := rfl
    rw [e] at h; linarith
  exact_mod_cast h'

/-- The points of `V` which are not together with `v` in a block are few. -/
theorem card_non (S : Setting K V E U) {v : W} (hv : v ∈ V) : (V.erase v \ adj E v).card ≤ K := by
  rw [card_sdiff_of_subset (adj_sub S v), card_adj S, card_erase_of_mem hv]
  have := S.sys.degree v hv
  have := card_le_univ V
  omega

/-! ## The approximate inverse -/

/-- `z = (y - (∑ y) / (D - 1 + |V|)) / (D - 1)`. -/
noncomputable def zz (V : Finset W) (D : ℝ) (y : W → ℝ) (v : W) : ℝ :=
  (y v - (∑ w ∈ V, y w) / (D - 1 + V.card)) / (D - 1)

theorem zz_le {D B : ℝ} (hD : 1 < D) {y : W → ℝ} (h : ∀ v ∈ V, |y v| ≤ B) {v : W} (hv : v ∈ V) :
    |zz V D y v| ≤ 2 * B / (D - 1) := by
  have d0 : 0 < D - 1 := by linarith
  have B0 : 0 ≤ B := (abs_nonneg _).trans (h v hv)
  have N0 : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have den : 0 < D - 1 + V.card := by linarith
  have s : |(∑ w ∈ V, y w) / (D - 1 + V.card)| ≤ B := by
    rw [abs_div, abs_of_pos den, div_le_iff₀ den]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) B0
  unfold zz
  rw [abs_div, abs_of_pos d0]
  refine div_le_div_of_nonneg_right ?_ d0.le
  exact (abs_sub _ _).trans (by linarith [h v hv])

/-- The image of the approximate inverse is close to `y`. -/
theorem inverse_err (S : Setting K V E U) {D B : ℝ} (hD : D = Fintype.card ι) (D1 : 1 < D) {y : W → ℝ}
    (h : ∀ v ∈ V, |y v| ≤ B) {v : W} (hv : v ∈ V) :
    |∑ t ∈ E.filter (fun t => v ∈ t), ∑ w ∈ t, zz V D y w - y v| ≤ 2 * K * (2 * B / (D - 1)) := by
  have d0 : 0 < D - 1 := by linarith
  have N0 : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have den : D - 1 + (V.card : ℝ) ≠ 0 := by linarith
  set z := zz V D y with hz
  have zs : ∑ w ∈ V, z w = (∑ w ∈ V, y w) / (D - 1 + V.card) := by
    simp only [hz, zz]
    rw [← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have := d0.ne'
    field_simp
    ring
  have main : (D - 1) * z v + ∑ w ∈ V, z w = y v := by
    have e : (D - 1) * z v = y v - (∑ w ∈ V, y w) / (D - 1 + V.card) := by
      simp only [hz, zz]
      have := d0.ne'
      field_simp
    rw [e, zs]; ring
  have split : ∑ w ∈ adj E v, z w = ∑ w ∈ V, z w - z v - ∑ w ∈ V.erase v \ adj E v, z w := by
    rw [sum_sdiff_eq_sub (adj_sub S v), sum_erase_eq_sub hv]; ring
  have err : ∑ t ∈ E.filter (fun t => v ∈ t), ∑ w ∈ t, z w - y v =
      -((D - deg E v) * z v + ∑ w ∈ V.erase v \ adj E v, z w) := by
    rw [sum_adj S, split, ← main]; ring
  have zb : ∀ w ∈ V, |z w| ≤ 2 * B / (D - 1) := fun w hw => zz_le D1 h hw
  have Z0 : 0 ≤ 2 * B / (D - 1) := (abs_nonneg _).trans (zb v hv)
  have a : |(D - deg E v) * z v| ≤ K * (2 * B / (D - 1)) := by
    have c1 : (deg E v : ℝ) ≤ D := by rw [hD]; exact_mod_cast deg_le S hv
    have c2 : D ≤ (deg E v : ℝ) + K := by rw [hD]; exact_mod_cast card_sub_deg S hv
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ D - deg E v)]
    exact mul_le_mul (by linarith) (zb v hv) (abs_nonneg _) (Nat.cast_nonneg _)
  have b : |∑ w ∈ V.erase v \ adj E v, z w| ≤ K * (2 * B / (D - 1)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w hw =>
      zb w (mem_of_mem_erase (mem_sdiff.1 hw).1)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_non S hv) Z0
  rw [err, abs_neg]
  exact (abs_add_le _ _).trans (by linarith)

end Resolutions.Wts
