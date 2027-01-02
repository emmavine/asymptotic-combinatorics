module

public import Duplex.Dense.Exact

@[expose] public section

/-!
# The distance to the additive functions

For a function `z` on the cells and a domain `C`, `qnorm L C z` is the least value of `∑ e ∈ C, |z e - b(e)|` over all functions `b`
of the letters, where `b(e)` is the sum of `b` over the cell `e`. It is a seminorm on the functions of all cells, the same space
for all domains, and it decreases with the domain.
-/

namespace Duplex.Lattice
open Finset ProperPlex Duplex.Dense

noncomputable section

variable {n : ℕ} {L : Square n} {C C' : Finset (Cell n)}

/-- The norm one on a domain. -/
def norm₁ (C : Finset (Cell n)) (z : Cell n → ℝ) : ℝ := ∑ e ∈ C, |z e|

theorem norm₁_nonneg (C : Finset (Cell n)) (z : Cell n → ℝ) : 0 ≤ norm₁ C z := sum_nonneg fun _ _ => abs_nonneg _

theorem norm₁_congr {z w : Cell n → ℝ} (h : ∀ e ∈ C, z e = w e) : norm₁ C z = norm₁ C w :=
  sum_congr rfl fun e he => by rw [h e he]

theorem norm₁_mono (h : C' ⊆ C) (z : Cell n → ℝ) : norm₁ C' z ≤ norm₁ C z :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg _

theorem norm₁_add (C : Finset (Cell n)) (z w : Cell n → ℝ) : norm₁ C (z + w) ≤ norm₁ C z + norm₁ C w := by
  rw [norm₁, norm₁, norm₁, ← sum_add_distrib]
  exact sum_le_sum fun e _ => abs_add_le _ _

theorem norm₁_smul (C : Finset (Cell n)) (c : ℝ) (z : Cell n → ℝ) : norm₁ C (c • z) = |c| * norm₁ C z := by
  simp only [norm₁, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]

theorem norm₁_le_card {z : Cell n → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ e ∈ C, |z e| ≤ M) : norm₁ C z ≤ n ^ 2 * M := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hM
  have h1 := card_le_univ C
  rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h1
  exact_mod_cast h1

theorem abs_le_norm₁ {z : Cell n → ℝ} {e : Cell n} (he : e ∈ C) : |z e| ≤ norm₁ C z :=
  single_le_sum (f := fun e => |z e|) (fun _ _ => abs_nonneg _) he

/-- The additive functions, as a linear map. -/
def add (L : Square n) : (Letter n → ℝ) →ₗ[ℝ] (Cell n → ℝ) where
  toFun b := cellSum (latin L) b
  map_add' a b := by ext e; exact cell_add a b e
  map_smul' c b := by ext e; simp [cellSum, mul_sum]

@[simp] theorem add_apply (b : Letter n → ℝ) (e : Cell n) : add L b e = cellSum (latin L) b e := rfl

/-- **The least value is attained.** -/
theorem exists_opt (L : Square n) (C : Finset (Cell n)) (z : Cell n → ℝ) :
    ∃ b, ∀ b', norm₁ C (z - add L b) ≤ norm₁ C (z - add L b') := by
  let cut (w : Cell n → ℝ) : PiLp 1 fun _ : Cell n => ℝ := WithLp.toLp 1 fun e => if e ∈ C then w e else 0
  let f : (Letter n → ℝ) →ₗ[ℝ] PiLp 1 fun _ : Cell n => ℝ :=
    { toFun := fun b => cut (add L b)
      map_add' := fun a b => by
        simp only [cut, ← WithLp.toLp_add, map_add]
        congr 1; ext e; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c b => by
        simp only [cut, RingHom.id_apply, ← WithLp.toLp_smul, map_smul]
        congr 1; ext e; simp only [Pi.smul_apply]; split_ifs <;> simp }
  have h0 (b : Letter n → ℝ) (e : Cell n) : (cut z - f b) e = if e ∈ C then (z - add L b) e else 0 := by
    change (if e ∈ C then z e else 0) - (if e ∈ C then add L b e else 0) = _
    split_ifs <;> simp
  have h1 : IsClosed (LinearMap.range f : Set (PiLp 1 fun _ : Cell n => ℝ)) := Submodule.closed_of_finiteDimensional _
  obtain ⟨y, ⟨b, rfl⟩, h2⟩ := h1.exists_infDist_eq_dist ⟨_, zero_mem _⟩ (cut z)
  have h3 (b : Letter n → ℝ) : dist (cut z) (f b) = norm₁ C (z - add L b) := by
    rw [dist_eq_norm, PiLp.norm_eq_of_L1, norm₁, ← sum_filter_add_sum_filter_not univ (· ∈ C)]
    rw [sum_eq_zero (s := {e | ¬ e ∈ C}) fun e he => by rw [h0, if_neg (mem_filter.mp he).2, norm_zero], add_zero,
      filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun e he => by rw [h0, if_pos he, Real.norm_eq_abs]
  refine ⟨b, fun b' => ?_⟩
  rw [← h3, ← h3, ← h2]
  exact Metric.infDist_le_dist_of_mem ⟨b', rfl⟩

/-- The potentials of a best representative. -/
def opt (L : Square n) (C : Finset (Cell n)) (z : Cell n → ℝ) : Letter n → ℝ := (exists_opt L C z).choose

theorem opt_le (z : Cell n → ℝ) (b : Letter n → ℝ) : norm₁ C (z - add L (opt L C z)) ≤ norm₁ C (z - add L b) :=
  (exists_opt L C z).choose_spec b

/-- The distance to the additive functions, in norm one on the domain. -/
def qnorm (L : Square n) (C : Finset (Cell n)) : Seminorm ℝ (Cell n → ℝ) :=
  Seminorm.ofSMulLE (fun z => norm₁ C (z - add L (opt L C z)))
    (le_antisymm ((opt_le 0 0).trans_eq (by simp [norm₁])) (norm₁_nonneg _ _))
    (fun z w => (opt_le (z + w) (opt L C z + opt L C w)).trans (by
      rw [map_add, add_sub_add_comm]
      exact norm₁_add _ _ _))
    (fun c z => (opt_le (c • z) (c • opt L C z)).trans_eq (by rw [map_smul, ← smul_sub, norm₁_smul, Real.norm_eq_abs]))

theorem qnorm_eq (z : Cell n → ℝ) : qnorm L C z = norm₁ C (z - add L (opt L C z)) := rfl

theorem qnorm_le (z : Cell n → ℝ) (b : Letter n → ℝ) : qnorm L C z ≤ norm₁ C (z - add L b) := opt_le z b

theorem qnorm_le_norm₁ (z : Cell n → ℝ) : qnorm L C z ≤ norm₁ C z := by simpa using qnorm_le (L := L) (C := C) z 0

/-- Two functions which differ by an additive function on the domain have the same norm. -/
theorem qnorm_congr {z w : Cell n → ℝ} {b : Letter n → ℝ} (h : ∀ e ∈ C, z e = w e + add L b e) : qnorm L C z = qnorm L C w := by
  refine le_antisymm ((qnorm_le z (opt L C w + b)).trans_eq ?_) ((qnorm_le w (opt L C z - b)).trans_eq ?_)
  · exact norm₁_congr fun e he => by rw [map_add, Pi.sub_apply, Pi.sub_apply, Pi.add_apply, h e he]; ring
  · exact norm₁_congr fun e he => by rw [map_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h e he]; ring

theorem qnorm_mono (h : C' ⊆ C) (z : Cell n → ℝ) : qnorm L C' z ≤ qnorm L C z :=
  (qnorm_le z _).trans (norm₁_mono h _)

/-- The norm is zero exactly for the functions which are additive on the domain. -/
theorem qnorm_eq_zero {z : Cell n → ℝ} : qnorm L C z = 0 ↔ ∃ b, ∀ e ∈ C, z e = add L b e := by
  refine ⟨fun h => ⟨opt L C z, fun e he => ?_⟩, fun ⟨b, hb⟩ => le_antisymm ?_ (apply_nonneg _ _)⟩
  · have h1 := abs_le_norm₁ (z := z - add L (opt L C z)) he
    rw [← qnorm_eq, h] at h1
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
  · refine (qnorm_le z b).trans_eq (sum_eq_zero fun e he => ?_)
    rw [Pi.sub_apply, hb e he, sub_self, abs_zero]

/-- A norm is at most the number of cells times the maximum. -/
theorem qnorm_le_sup {z : Cell n → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ e ∈ C, |z e| ≤ M) : qnorm L C z ≤ n ^ 2 * M :=
  (qnorm_le_norm₁ z).trans (norm₁_le_card hM h)

end

end Duplex.Lattice
