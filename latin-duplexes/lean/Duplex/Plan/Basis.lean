module

public import Mathlib

@[expose] public section

/-!
# Bases of greatest determinant

In the unit ball of a norm `N` on `ℝ ^ d`, take `d` vectors of greatest absolute determinant.
Every vector `x` then has coordinates of absolute value at most `N x`.
For a space of functions of dimension at most two, this covers all directions by at most four segments of norm between `r` and `2 r`.
-/

namespace Duplex.Plan
open Finset Module

noncomputable section

/-- A continuous positive homogeneous function on `ℝ ^ d` is bounded below by a multiple of the norm. -/
theorem exists_lower {d : ℕ} {N : (Fin d → ℝ) → ℝ} (hc : Continuous N) (hh : ∀ (t : ℝ) x, N (t • x) = |t| * N x)
    (hp : ∀ x, x ≠ 0 → 0 < N x) : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ N x := by
  have h0 : N 0 = 0 := by simpa using hh 0 0
  have hunit (x : Fin d → ℝ) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  rcases (Metric.sphere (0 : Fin d → ℝ) 1).eq_empty_or_nonempty with he | he
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      simpa [he] using hunit x hx
    simp [hx, h0]
  · obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn he hc.continuousOn
    refine ⟨N y, hp y fun h => ?_, fun x => ?_⟩
    · rw [h] at hy
      simp at hy
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h0]
    have h1 := isMinOn_iff.mp hm _ (hunit x hx)
    have h2 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [hh, abs_of_pos (inv_pos.mpr h2), inv_mul_eq_div, le_div_iff₀ h2] at h1
    exact h1

/-- **Basis of greatest determinant** in the unit ball of a norm. The rows of `M` are the vectors. -/
theorem exists_basis {d : ℕ} {N : (Fin d → ℝ) → ℝ} (hc : Continuous N) (hh : ∀ (t : ℝ) x, N (t • x) = |t| * N x)
    {c : ℝ} (hc0 : 0 < c) (hl : ∀ x, c * ‖x‖ ≤ N x) :
    ∃ M : Matrix (Fin d) (Fin d) ℝ, (∀ i, N (M i) ≤ 1) ∧ M.det ≠ 0 ∧
      (∀ M' : Matrix (Fin d) (Fin d) ℝ, (∀ i, N (M' i) ≤ 1) → |M'.det| ≤ |M.det|) ∧
      ∀ x, ∃ a : Fin d → ℝ, x = ∑ i, a i • M i ∧ ∀ i, |a i| ≤ N x := by
  have hN (x) : 0 ≤ N x := (mul_nonneg hc0.le (norm_nonneg x)).trans (hl x)
  let B : Set (Fin d → ℝ) := {x | N x ≤ 1}
  have hB : IsCompact B := by
    refine (isCompact_closedBall (0 : Fin d → ℝ) (1 / c)).of_isClosed_subset (isClosed_le hc continuous_const)
      fun x hx => ?_
    rw [mem_closedBall_zero_iff, le_div_iff₀' hc0]
    exact (hl x).trans hx
  let K : Set (Matrix (Fin d) (Fin d) ℝ) := Set.univ.pi fun _ => B
  have hK : IsCompact K := isCompact_univ_pi fun _ => hB
  have memK (M : Matrix (Fin d) (Fin d) ℝ) : M ∈ K ↔ ∀ i, N (M i) ≤ 1 :=
    ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩
  let ε : ℝ := 1 / (1 + ∑ i, N (Pi.single i 1))
  have hs : 0 ≤ ∑ i, N (Pi.single i 1 : Fin d → ℝ) := sum_nonneg fun i _ => hN _
  have hε : 0 < ε := by positivity
  have hI : ε • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ K := by
    rw [memK]
    intro i
    have h1 : (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) i = ε • (Pi.single i 1 : Fin d → ℝ) := by
      ext j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h1, hh, abs_of_pos hε, one_div_mul_eq_div, div_le_one (by positivity)]
    have := single_le_sum (f := fun i => N (Pi.single i 1 : Fin d → ℝ)) (fun i _ => hN _) (mem_univ i)
    linarith
  obtain ⟨M, hM, hmax⟩ := hK.exists_isMaxOn ⟨_, hI⟩
    (continuous_abs.comp (Continuous.matrix_det continuous_id)).continuousOn
  have hmax' : ∀ M' ∈ K, |M'.det| ≤ |M.det| := fun M' h => isMaxOn_iff.mp hmax M' h
  have hdet : M.det ≠ 0 := by
    have := hmax' _ hI
    rw [Matrix.det_smul, Matrix.det_one, mul_one, abs_of_pos (by positivity)] at this
    exact abs_pos.mp (lt_of_lt_of_le (by positivity) this)
  refine ⟨M, (memK M).mp hM, hdet, fun M' h => hmax' M' ((memK M').mpr h), fun x => ?_⟩
  let a : Fin d → ℝ := Matrix.vecMul x M⁻¹
  have hx : x = ∑ i, a i • M i := by
    have h1 : Matrix.vecMul a M = x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.vecMul_one]
    rw [← h1]
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  refine ⟨a, hx, fun i => ?_⟩
  have h1 : (M.updateRow i x).det = a i * M.det := by
    conv_lhs => rw [hx]
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  rcases eq_or_ne (N x) 0 with h0 | h0
  · have hx0 : x = 0 := by
      have := hl x
      rw [h0] at this
      have h2 : ‖x‖ ≤ 0 := by
        by_contra! h
        nlinarith [mul_pos hc0 h]
      exact norm_le_zero_iff.mp h2
    have : a i = 0 := by
      have : a = 0 := by simp [a, hx0]
      rw [this]; rfl
    rw [this, h0, abs_zero]
  have hpos : 0 < N x := lt_of_le_of_ne (hN x) (Ne.symm h0)
  have h2 : M.updateRow i ((N x)⁻¹ • x) ∈ K := by
    rw [memK]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Matrix.updateRow_self, hh, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ h0]
    · rw [Matrix.updateRow_ne hj]
      exact (memK M).mp hM j
  have h3 := hmax' _ h2
  rw [Matrix.det_updateRow_smul, h1, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at h3
  have h4 : 0 < |M.det| := abs_pos.mpr hdet
  rw [← mul_assoc] at h3
  have h5 := le_of_mul_le_mul_right (h3.trans_eq (one_mul _).symm) h4
  rwa [inv_mul_le_iff₀ hpos, mul_one] at h5

/-! ## Segments covering the directions -/

variable {E : Type}

/-- The sum of the absolute values on `C`. -/
def size (C : Finset E) (z : E → ℝ) : ℝ := ∑ e ∈ C, |z e|

theorem size_nonneg (C : Finset E) (z : E → ℝ) : 0 ≤ size C z := sum_nonneg fun _ _ => abs_nonneg _

theorem size_smul (C : Finset E) (t : ℝ) (z : E → ℝ) : size C (t • z) = |t| * size C z := by
  simp only [size, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]

theorem size_add (C : Finset E) (y z : E → ℝ) : size C (y + z) ≤ size C y + size C z := by
  rw [size, size, size, ← sum_add_distrib]
  exact sum_le_sum fun e _ => abs_add_le _ _

/-- The segments, from vectors whose coordinates are controlled by the size. -/
theorem segments_aux (V : Submodule ℝ (E → ℝ)) {C : Finset E} {r : ℝ} {d : ℕ} (hd : d ≤ 2) (u : Fin d → E → ℝ)
    (huV : ∀ i, u i ∈ V) (hu : ∀ i, size C (u i) ≤ r)
    (hlow : ∀ (b : Fin d → ℝ) (i), |b i| = 1 → r ≤ size C (∑ j, b j • u j))
    (hcoord : ∀ z ∈ V, z ≠ 0 → ∃ b : Fin d → ℝ, ∃ i, ∃ t : ℝ, 0 < t ∧ |b i| = 1 ∧ (∀ j, |b j| ≤ 1) ∧
      t • z = ∑ j, b j • u j) :
    ∃ T : Finset ((E → ℝ) × (E → ℝ)), #T ≤ 4 ∧
      (∀ p ∈ T, p.1 ∈ V ∧ p.2 ∈ V ∧ size C p.1 ≤ r ∧ size C p.2 ≤ r ∧ ∀ s : ℝ, r ≤ size C (p.1 + s • p.2)) ∧
      ∀ z ∈ V, z ≠ 0 → ∃ p ∈ T, ∃ s ∈ Set.Icc (-1 : ℝ) 1, ∃ t : ℝ, 0 < t ∧ t • z = p.1 + s • p.2 := by
  classical
  have hneg (i) : size C (-u i) ≤ r := by
    have := size_smul C (-1) (u i)
    rw [neg_one_smul, abs_neg, abs_one, one_mul] at this
    exact this.trans_le (hu i)
  have hr0 (i : Fin d) : 0 ≤ r := (size_nonneg _ _).trans (hu i)
  have sg {x : ℝ} (h : |x| = 1) : x = 1 ∨ x = -1 := (abs_eq zero_le_one).mp h
  interval_cases d
  · exact ⟨∅, by simp, by simp, fun z hz h0 => (hcoord z hz h0).elim fun _ h => h.elim fun i _ => i.elim0⟩
  · refine ⟨{(u 0, 0), (-u 0, 0)}, card_le_two.trans (by norm_num), ?_, fun z hz h0 => ?_⟩
    · have hz0 : size C (0 : E → ℝ) ≤ r := by simpa [size] using hr0 0
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, smul_zero, add_zero]
      refine ⟨⟨huV 0, V.zero_mem, hu 0, hz0, fun _ => ?_⟩, V.neg_mem (huV 0), V.zero_mem, hneg 0, hz0, fun _ => ?_⟩
      · simpa using hlow (fun _ => 1) 0 (by simp)
      · simpa using hlow (fun _ => -1) 0 (by simp)
    · obtain ⟨b, i, t, ht, hb, -, he⟩ := hcoord z hz h0
      rw [Subsingleton.elim i 0] at hb
      rw [Fin.sum_univ_one] at he
      rcases sg hb with h | h
      · exact ⟨(u 0, 0), by simp, 0, by simp, t, ht, by simp [he, h]⟩
      · exact ⟨(-u 0, 0), by simp, 0, by simp, t, ht, by simp [he, h]⟩
  · refine ⟨{(u 0, u 1), (-u 0, u 1), (u 1, u 0), (-u 1, u 0)}, card_le_four, ?_, fun z hz h0 => ?_⟩
    · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      refine ⟨⟨huV 0, huV 1, hu 0, hu 1, fun s => ?_⟩, ⟨V.neg_mem (huV 0), huV 1, hneg 0, hu 1, fun s => ?_⟩,
        ⟨huV 1, huV 0, hu 1, hu 0, fun s => ?_⟩, V.neg_mem (huV 1), huV 0, hneg 1, hu 0, fun s => ?_⟩
      · simpa [Fin.sum_univ_two] using hlow ![1, s] 0 (by simp)
      · simpa [Fin.sum_univ_two] using hlow ![-1, s] 0 (by simp)
      · simpa [Fin.sum_univ_two, add_comm] using hlow ![s, 1] 1 (by simp)
      · simpa [Fin.sum_univ_two, add_comm] using hlow ![s, -1] 1 (by simp)
    · obtain ⟨b, i, t, ht, hb, hb', he⟩ := hcoord z hz h0
      rw [Fin.sum_univ_two] at he
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> rcases sg hb with h | h
      · exact ⟨(u 0, u 1), by simp, b 1, abs_le.mp (hb' 1), t, ht, by simp [he, h]⟩
      · exact ⟨(-u 0, u 1), by simp, b 1, abs_le.mp (hb' 1), t, ht, by simp [he, h]⟩
      · exact ⟨(u 1, u 0), by simp, b 0, abs_le.mp (hb' 0), t, ht, by simp [he, h, add_comm]⟩
      · exact ⟨(-u 1, u 0), by simp, b 0, abs_le.mp (hb' 0), t, ht, by simp [he, h, add_comm]⟩

/-- At most four segments cover the directions of a space of dimension at most two. -/
theorem exists_segments [Fintype E] (V : Submodule ℝ (E → ℝ)) (hd : finrank ℝ V ≤ 2) (C : Finset E)
    (hC : ∀ z ∈ V, (∀ e ∈ C, z e = 0) → z = 0) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset ((E → ℝ) × (E → ℝ)), #T ≤ 4 ∧
      (∀ p ∈ T, p.1 ∈ V ∧ p.2 ∈ V ∧ size C p.1 ≤ r ∧ size C p.2 ≤ r ∧ ∀ s : ℝ, r ≤ size C (p.1 + s • p.2)) ∧
      ∀ z ∈ V, z ≠ 0 → ∃ p ∈ T, ∃ s ∈ Set.Icc (-1 : ℝ) 1, ∃ t : ℝ, 0 < t ∧ t • z = p.1 + s • p.2 := by
  classical
  let φ : (Fin (finrank ℝ V) → ℝ) ≃ₗ[ℝ] V := (finBasis ℝ V).equivFun.symm
  let ψ : (Fin (finrank ℝ V) → ℝ) →ₗ[ℝ] (E → ℝ) := V.subtype ∘ₗ φ.toLinearMap
  have hψ (x) : ψ x ∈ V := (φ x).2
  have hsurj (z) (hz : z ∈ V) : ∃ x, ψ x = z := ⟨φ.symm ⟨z, hz⟩, by simp [ψ]⟩
  have hinj (x) (h : ψ x = 0) : x = 0 := by
    have : φ x = 0 := Subtype.ext h
    simpa using this
  have hh (t : ℝ) (x) : size C (ψ (t • x)) = |t| * size C (ψ x) := by rw [map_smul, size_smul]
  have hcont : Continuous fun x => size C (ψ x) := by
    have := ψ.continuous_of_finiteDimensional
    unfold size
    fun_prop
  have hpos (x) (hx : x ≠ 0) : 0 < size C (ψ x) := by
    refine lt_of_le_of_ne (size_nonneg _ _) fun h => hx (hinj x (hC _ (hψ x) fun e he => ?_))
    exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp h.symm e he)
  obtain ⟨c, hc0, hc⟩ := exists_lower hcont hh hpos
  obtain ⟨M, h1, hdet, -, h2⟩ := exists_basis hcont hh hc0 hc
  let u (i) : E → ℝ := r • ψ (M i)
  have huV (i) : u i ∈ V := V.smul_mem _ (hψ _)
  have hu (i) : size C (u i) ≤ r := by
    rw [size_smul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (h1 i)
  -- coordinates with respect to `u`
  have hlow (b : Fin (finrank ℝ V) → ℝ) (i) (hb : |b i| = 1) : r ≤ size C (∑ j, b j • u j) := by
    have he : ∑ j, b j • u j = ψ (∑ j, (r * b j) • M j) := by
      simp only [map_sum, map_smul, u, smul_smul, mul_comm]
    obtain ⟨a, ha, ha'⟩ := h2 (∑ j, (r * b j) • M j)
    have hab : a i = r * b i := by
      have h3 := congrArg (fun x => (M.updateRow i x).det) ha
      simp only [Matrix.det_updateRow_sum, smul_eq_mul] at h3
      exact (mul_right_cancel₀ hdet h3).symm
    rw [he]
    refine le_trans ?_ (ha' i)
    rw [hab, abs_mul, hb, abs_of_pos hr, mul_one]
  have hcoord (z) (hz : z ∈ V) (hz0 : z ≠ 0) : ∃ b : Fin (finrank ℝ V) → ℝ, ∃ i, ∃ t : ℝ, 0 < t ∧
      |b i| = 1 ∧ (∀ j, |b j| ≤ 1) ∧ t • z = ∑ j, b j • u j := by
    obtain ⟨x, rfl⟩ := hsurj z hz
    obtain ⟨a, ha, -⟩ := h2 x
    have hne : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact hz0 (by rw [ha]; simp [h])
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => |a i|) ⟨i₀, mem_univ _⟩
    have hai : 0 < |a i| := lt_of_lt_of_le (abs_pos.mpr hi₀) (hi i₀ (mem_univ _))
    refine ⟨fun j => a j / |a i|, i, r / |a i|, by positivity, ?_, fun j => ?_, ?_⟩
    · rw [abs_div, abs_abs, div_self hai.ne']
    · rw [abs_div, abs_abs, div_le_one hai]
      exact hi j (mem_univ _)
    · conv_lhs => rw [ha]
      simp only [map_sum, map_smul, smul_sum, u, smul_smul]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  exact segments_aux V hd u huV hu hlow hcoord

end

end Duplex.Plan
