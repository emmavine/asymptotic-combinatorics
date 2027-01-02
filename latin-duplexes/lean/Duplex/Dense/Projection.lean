module

public import Duplex.Dense.Inverse

@[expose] public section

/-!
# The projection on the functions with zero sums at the letters

For a function `z` on the domain, `pot L act D z` is the balanced additive function with the same degrees, and
`proj L act D z` is the difference, extended by zero off the domain. Both are linear, both depend only on the values of `z`
on the domain, and their definitions contain neither the density nor the gap.
-/

namespace Duplex.Dense
open Finset ProperPlex

noncomputable section

variable {n : ℕ} {L : Square n} {act act' : Finset (Letter n)} {D D' : Finset (Cell n)} {ρ : Cell n → ℝ} {g : ℝ}

/-! ## Degrees, masks, and the density one -/

/-- The degree of an active letter in the domain. -/
theorem degree_ge (h : Dense L act D ρ g) {v : Letter n} (hv : v ∈ act) : (n : ℝ) / 8 ≤ #{e ∈ D | v ∈ latin L e} := by
  have hn := h.npos
  have h1 := h.degree v hv
  have h2 := h.loss v hv
  rw [← sum_filter_add_sum_filter_not _ (· ∈ D), filter_filter, filter_filter] at h1
  have h3 : ∑ e with v ∈ latin L e ∧ e ∈ D, ρ e ≤ 7 * #{e ∈ D | v ∈ latin L e} := by
    rw [show ({e | v ∈ latin L e ∧ e ∈ D} : Finset (Cell n)) = {e ∈ D | v ∈ latin L e} by ext; simp [and_comm]]
    exact (sum_le_sum fun e _ => h.le e).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
  nlinarith [mul_le_mul_of_nonneg_right h.gap_le hn.le]

/-- Smaller active sets and domains: only the three conditions on sizes have to be checked again. -/
theorem mask (h : Dense L act D ρ g) (ha : act' ⊆ act) (inside : ∀ e ∈ D', latin L e ⊆ act')
    (many : ∀ i, (n : ℝ) / 2 ≤ #{v ∈ act' | v.1 = i})
    (loss : ∀ v ∈ act', ∑ e with v ∈ latin L e ∧ e ∉ D', ρ e ≤ g * n / 10) : Dense L act' D' ρ g :=
  { h with
    inside := inside
    many := many
    degree := fun v hv => h.degree v (ha hv)
    loss := loss
    gap := fun X hX => h.gap X fun v hv => hX v fun hm => hv (ha hm) }

/-- The loss of a mask which removes the cells `R` and the stars of the letters `A`. -/
theorem loss_mask (hL : Duplex.IsLatin L) (h0 : ∀ e, 0 ≤ ρ e) (h7 : ∀ e, ρ e ≤ 7) (R : Finset (Cell n))
    (A : Finset (Letter n)) {v : Letter n} (hv : v ∉ A) :
    ∑ e with v ∈ latin L e ∧ e ∉ {e ∈ D | e ∉ R ∧ Disjoint (latin L e) A}, ρ e ≤
      ∑ e with v ∈ latin L e ∧ e ∉ D, ρ e + 7 * (#{e ∈ R | v ∈ latin L e} + #A) := by
  let s₁ : Finset (Cell n) := {e | v ∈ latin L e ∧ e ∉ D}
  let s₂ : Finset (Cell n) := {e ∈ R | v ∈ latin L e}
  let s₃ : Finset (Cell n) := {e | v ∈ latin L e ∧ ¬ Disjoint (latin L e) A}
  have h1 : #s₃ ≤ #A := by
    by_contra! hc
    obtain ⟨e, he, h2⟩ := exists_clean hL v (s := s₃) (fun e he => (mem_filter.mp he).2.1) A hc
    obtain ⟨w, h3, h4⟩ := not_disjoint_iff.mp (mem_filter.mp he).2.2
    exact h2 w h3 (fun hw => hv (hw ▸ h4)) h4
  have hc (s : Finset (Cell n)) : ∑ e ∈ s, ρ e ≤ 7 * #s :=
    (sum_le_sum fun e _ => h7 e).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
  have hu (s t : Finset (Cell n)) : ∑ e ∈ s ∪ t, ρ e ≤ ∑ e ∈ s, ρ e + ∑ e ∈ t, ρ e := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun e _ => h0 e)
  have h2 : ({e | v ∈ latin L e ∧ e ∉ {e ∈ D | e ∉ R ∧ Disjoint (latin L e) A}} : Finset (Cell n)) ⊆ (s₁ ∪ s₂) ∪ s₃ := by
    intro e he
    simp only [s₁, s₂, s₃, mem_union, mem_filter, mem_univ, true_and] at he ⊢
    tauto
  have h3 : ((#s₃ : ℕ) : ℝ) ≤ #A := Nat.cast_le.mpr h1
  calc _ ≤ _ := sum_le_sum_of_subset_of_nonneg h2 fun e _ _ => h0 e
    _ ≤ ∑ e ∈ s₁, ρ e + ∑ e ∈ s₂, ρ e + ∑ e ∈ s₃, ρ e := (hu _ _).trans (add_le_add_left (hu _ _) _)
    _ ≤ ∑ e ∈ s₁, ρ e + 7 * (#s₂ + #A) := by linarith [hc s₂, hc s₃]

/-! ## Uniqueness -/

theorem low_one (h : Dense L act D ρ g) : ∀ e ∈ D, ρ e / 7 ≤ (1 : ℝ) := fun e _ => by linarith [h.le e]

/-- An additive function which vanishes on the domain is a real gauge. -/
theorem kernel (h : Dense L act D ρ g) {b : Letter n → ℝ} (hb : ∀ e ∈ D, cellSum (latin L) b e = 0) :
    ∃ γ : Fin 3 → ℝ, ∑ i, γ i = 0 ∧ ∀ v ∈ act, b v = γ v.1 := by
  obtain ⟨γ, h1, h2, -⟩ := h.exists_balance b
  refine ⟨γ, h1, fun v hv => ?_⟩
  have h3 := h.eq_zero h.low_one h2 (by
    ext v
    refine sum_eq_zero fun e he => ?_
    have he' := (mem_filter.mp he).1
    have h4 : cellSum (latin L) (fun v => if v ∈ act then b v - γ v.1 else 0) e =
        cellSum (latin L) (fun v => b v - γ v.1) e :=
      sum_congr rfl fun v hv => if_pos (h.inside e he' hv)
    rw [h4, cell_sub_gauge h1, hb e he', mul_zero])
  have h5 := congrFun h3 v
  simp only [hv, if_true, Pi.zero_apply] at h5
  linarith

/-! ## Definitions -/

/-- `f z` is balanced and has the degrees of `z`. -/
def IsPot (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) (f : (Cell n → ℝ) →ₗ[ℝ] (Letter n → ℝ)) : Prop :=
  ∀ z, f z ∈ balanced act ∧ sums L D (cellSum (latin L) (f z)) = sums L D z

open scoped Classical in
/-- The balanced potentials with the degrees of `z`. -/
def pot (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) : (Cell n → ℝ) →ₗ[ℝ] (Letter n → ℝ) :=
  if h : ∃ f, IsPot L act D f then h.choose else 0

/-- The projection on the functions with zero sums. -/
def proj (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) : (Cell n → ℝ) →ₗ[ℝ] (Cell n → ℝ) where
  toFun z e := if e ∈ D then z e - cellSum (latin L) (pot L act D z) e else 0
  map_add' z w := by
    ext e
    simp only [map_add, cell_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c z := by
    ext e
    simp only [map_smul, cellSum, Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
    split_ifs <;> ring

theorem proj_of_mem {e : Cell n} (he : e ∈ D) (z : Cell n → ℝ) :
    proj L act D z e = z e - cellSum (latin L) (pot L act D z) e := if_pos he

theorem proj_of_notMem {e : Cell n} (he : e ∉ D) (z : Cell n → ℝ) : proj L act D z e = 0 := if_neg he

theorem isPot (h : Dense L act D ρ g) : IsPot L act D (pot L act D) := by
  have hex : ∃ f, IsPot L act D f := by
    obtain ⟨J, hJ⟩ := h.exists_inverse (w := fun _ => 1) h.low_one fun _ _ => by norm_num
    refine ⟨J ∘ₗ sums L D, fun z => ?_⟩
    obtain ⟨h1, h2, -⟩ := hJ _ (h.sums_balanced z)
    exact ⟨h1, funext fun v => by rw [← h2 v]; simp [sums_apply]⟩
  rw [pot, dif_pos hex]
  exact hex.choose_spec

theorem pot_balanced (h : Dense L act D ρ g) (z : Cell n → ℝ) : pot L act D z ∈ balanced act := (h.isPot z).1

theorem pot_off (h : Dense L act D ρ g) (z : Cell n → ℝ) {v : Letter n} (hv : v ∉ act) : pot L act D z v = 0 :=
  (h.pot_balanced z).1 v hv

theorem act_one (D : Finset (Cell n)) (b : Letter n → ℝ) : act_map L D (fun _ => 1) b = sums L D (cellSum (latin L) b) := by
  rw [act_map_apply]
  simp

/-- The potentials are the only balanced function with the right degrees. -/
theorem pot_unique (h : Dense L act D ρ g) {z : Cell n → ℝ} {b : Letter n → ℝ} (hb : b ∈ balanced act)
    (hs : sums L D (cellSum (latin L) b) = sums L D z) : pot L act D z = b := by
  obtain ⟨h1, h2⟩ := h.isPot z
  have h3 := h.eq_zero h.low_one (sub_mem h1 hb) (by rw [map_sub, act_one, act_one, h2, hs, sub_self])
  exact sub_eq_zero.mp h3

theorem sums_congr {z w : Cell n → ℝ} (hz : ∀ e ∈ D, z e = w e) : sums L D z = sums L D w :=
  funext fun _ => sum_congr rfl fun e he => hz e (mem_filter.mp he).1

theorem pot_congr (h : Dense L act D ρ g) {z w : Cell n → ℝ} (hz : ∀ e ∈ D, z e = w e) : pot L act D z = pot L act D w :=
  h.pot_unique (h.pot_balanced w) ((h.isPot w).2.trans (sums_congr hz).symm)

theorem proj_congr (h : Dense L act D ρ g) {z w : Cell n → ℝ} (hz : ∀ e ∈ D, z e = w e) :
    proj L act D z = proj L act D w := by
  ext e
  by_cases he : e ∈ D
  · rw [proj_of_mem he, proj_of_mem he, h.pot_congr hz, hz e he]
  · rw [proj_of_notMem he, proj_of_notMem he]

/-! ## Sums, additive functions -/

/-- The projection has zero sums at all letters. -/
theorem proj_sum (h : Dense L act D ρ g) (z : Cell n → ℝ) (v : Letter n) :
    ∑ e ∈ D with v ∈ latin L e, proj L act D z e = 0 := by
  have h1 := congrFun (h.isPot z).2 v
  rw [sums_apply, sums_apply] at h1
  rw [sum_congr rfl fun e he => proj_of_mem (mem_filter.mp he).1 z, sum_sub_distrib, h1, sub_self]

/-- Additive functions have projection zero. -/
theorem proj_cell (h : Dense L act D ρ g) (b : Letter n → ℝ) : proj L act D (cellSum (latin L) b) = 0 := by
  obtain ⟨γ, h1, h2, -⟩ := h.exists_balance b
  have h3 : ∀ e ∈ D, cellSum (latin L) (fun v => if v ∈ act then b v - γ v.1 else 0) e = cellSum (latin L) b e :=
    fun e he => by
      rw [← cell_sub_gauge h1 b]
      exact sum_congr rfl fun v hv => if_pos (h.inside e he hv)
  have h4 := h.pot_unique h2 (sums_congr h3)
  ext e
  by_cases he : e ∈ D
  · rw [proj_of_mem he, h4, h3 e he, sub_self, Pi.zero_apply]
  · rw [proj_of_notMem he, Pi.zero_apply]

theorem proj_add_cell (h : Dense L act D ρ g) (z : Cell n → ℝ) (b : Letter n → ℝ) :
    proj L act D (fun e => z e + cellSum (latin L) b e) = proj L act D z := by
  have := map_add (proj L act D) z (cellSum (latin L) b)
  rw [h.proj_cell, add_zero] at this
  exact this

/-- A function with zero sums is its own projection. -/
theorem proj_self (h : Dense L act D ρ g) {z : Cell n → ℝ} (hz : ∀ v, ∑ e ∈ D with v ∈ latin L e, z e = 0) {e : Cell n}
    (he : e ∈ D) : proj L act D z e = z e := by
  have h1 : pot L act D z = 0 := h.pot_unique (zero_mem _) (by
    ext v
    rw [sums_apply, sums_apply, hz]
    exact sum_eq_zero fun e _ => by simp [cellSum])
  rw [proj_of_mem he, h1]
  simp [cellSum]

/-! ## Bounds -/

theorem sum_cell_le (hL : Duplex.IsLatin L) (D : Finset (Cell n)) (b : Letter n → ℝ) :
    ∑ e ∈ D, |cellSum (latin L) b e| ≤ n * ∑ v, |b v| := by
  calc _ ≤ ∑ e, ∑ v ∈ latin L e, |b v| := (sum_le_sum fun e _ => abs_sum_le_sum_abs _ _).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ D) fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by
      rw [swap univ fun _ v => |b v|, mul_sum]
      exact sum_congr rfl fun v _ => by rw [sum_const, card_star hL, nsmul_eq_mul]

theorem abs_cell_le {b : Letter n → ℝ} {M : ℝ} (hb : ∀ v, |b v| ≤ M) (e : Cell n) : |cellSum (latin L) b e| ≤ 3 * M := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => hb v).trans_eq ?_)
  rw [sum_const, three, nsmul_eq_mul]
  norm_num

theorem pot_inverse (h : Dense L act D ρ g) (z : Cell n → ℝ) :
    (∀ M, (∀ v, |sums L D z v| ≤ M) → ∀ v, |pot L act D z v| ≤ bound g / n * M) ∧
      ∑ v, |pot L act D z v| ≤ bound g / n * ∑ v, |sums L D z v| := by
  obtain ⟨J, hJ⟩ := h.exists_inverse (w := fun _ => 1) h.low_one fun _ _ => by norm_num
  obtain ⟨h1, h2, h3, h4⟩ := hJ _ (h.sums_balanced z)
  have h5 : pot L act D z = J (sums L D z) := h.pot_unique h1 (funext fun v => by rw [← h2 v]; simp [sums_apply])
  rw [h5]
  exact ⟨h3, h4⟩

theorem pot_sup (h : Dense L act D ρ g) {z : Cell n → ℝ} {M : ℝ} (hM : 0 ≤ M) (hz : ∀ e ∈ D, |z e| ≤ M) (v : Letter n) :
    |pot L act D z v| ≤ bound g * M := by
  have hn := h.npos
  refine ((h.pot_inverse z).1 (n * M) (fun v => ?_) v).trans_eq (by field_simp)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e he => hz e (mem_filter.mp he).1).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hM
  exact (card_le_card (filter_subset_filter _ (subset_univ D))).trans_eq (card_star h.square v)

theorem pot_one (h : Dense L act D ρ g) (z : Cell n → ℝ) :
    ∑ v, |pot L act D z v| ≤ 3 * bound g / n * ∑ e ∈ D, |z e| := by
  refine (h.pot_inverse z).2.trans ?_
  have h1 : ∑ v, |sums L D z v| ≤ 3 * ∑ e ∈ D, |z e| := by
    calc _ ≤ ∑ v, ∑ e ∈ D with v ∈ latin L e, |z e| := sum_le_sum fun v _ => abs_sum_le_sum_abs _ _
      _ = _ := by
        rw [← swap D fun e _ => |z e|, mul_sum]
        exact sum_congr rfl fun e _ => by rw [sum_const, three, nsmul_eq_mul]; norm_num
  have := h.bound_pos
  calc _ ≤ bound g / n * (3 * ∑ e ∈ D, |z e|) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- Constant of the bounds of the projection. -/
def boundP (g : ℝ) : ℝ := 1 + 3 * bound g

theorem boundP_pos (h : Dense L act D ρ g) : 0 < boundP g := by
  have := h.bound_pos
  rw [boundP]
  positivity

theorem proj_sup (h : Dense L act D ρ g) {z : Cell n → ℝ} {M : ℝ} (hM : 0 ≤ M) (hz : ∀ e ∈ D, |z e| ≤ M) (e : Cell n) :
    |proj L act D z e| ≤ boundP g * M := by
  by_cases he : e ∈ D
  · rw [proj_of_mem he, boundP]
    linarith [abs_sub (z e) (cellSum (latin L) (pot L act D z) e), hz e he, abs_cell_le (L := L) (h.pot_sup hM hz) e]
  · rw [proj_of_notMem he, abs_zero]
    exact mul_nonneg h.boundP_pos.le hM

theorem proj_one (h : Dense L act D ρ g) (z : Cell n → ℝ) :
    ∑ e, |proj L act D z e| ≤ boundP g * ∑ e ∈ D, |z e| := by
  have hn := h.npos
  have h1 : ∑ e, |proj L act D z e| = ∑ e ∈ D, |proj L act D z e| :=
    (sum_subset (subset_univ D) fun e _ he => by rw [proj_of_notMem he, abs_zero]).symm
  have h2 : ∑ e ∈ D, |cellSum (latin L) (pot L act D z) e| ≤ 3 * bound g * ∑ e ∈ D, |z e| :=
    (sum_cell_le h.square D _).trans ((mul_le_mul_of_nonneg_left (h.pot_one z) hn.le).trans_eq (by field_simp))
  rw [h1, boundP, add_mul, one_mul]
  refine le_trans ?_ (add_le_add_right h2 _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun e he => by rw [proj_of_mem he]; exact abs_sub _ _

end

end Duplex.Dense
