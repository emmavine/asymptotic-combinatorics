module

public import Duplex.Plan.Setup

@[expose] public section

/-!
# Gains and losses at the letters of a centre

For a function `z` on the cells, `lowest v z` is the least mean of `z` on the cells of `v` at density at most `R`.
At a letter `x`, the free cells contribute `z e` and each `v ∈ Z` of another type contributes `hit v x z - lowest v z`,
where `hit v x z` is the value of `z` at the cell of `v` which contains `x`, or zero.
`gain` and `loss` are the sums of the positive and negative parts of these numbers.
-/

namespace Duplex.Plan
open Finset ProperPlex ProperPlex.LatinParity Duplex.Dense

noncomputable section

variable {n : ℕ} (L : Square n) (F S : Finset (Cell n)) (Z : Finset (Letter n)) (R : ℝ)

/-- The least mean on the cells of `v`. -/
def lowest (v : Letter n) (z : Cell n → ℝ) : ℝ := low (single L S Z v) (fun e => prob L F e / mass L F S Z v) R z

/-- The value at the cell of `v` and `x`. -/
def hit (v x : Letter n) (z : Cell n → ℝ) : ℝ := ∑ e ∈ single L S Z v with x ∈ latin L e, z e

/-- The positive parts at a letter. -/
def gain (x : Letter n) (z : Cell n → ℝ) : ℝ :=
  ∑ e ∈ free L S Z with x ∈ latin L e, max (z e) 0 +
    ∑ v ∈ Z with v.1 ≠ x.1, max (hit L S Z v x z - lowest L F S Z R v z) 0

/-- The negative parts at a letter. -/
def loss (x : Letter n) (z : Cell n → ℝ) : ℝ :=
  ∑ e ∈ free L S Z with x ∈ latin L e, max (-z e) 0 +
    ∑ v ∈ Z with v.1 ≠ x.1, max (lowest L F S Z R v z - hit L S Z v x z) 0

/-- The cost of the negative values on the free cells. -/
def debt (z : Cell n → ℝ) : ℝ := R * ∑ e ∈ free L S Z, prob L F e * max (-z e) 0

/-- The total load. -/
def load (z : Cell n → ℝ) : ℝ := debt L F S Z R z - 2 * ∑ v ∈ Z, lowest L F S Z R v z

/-- The excess of the least means over a chord. -/
def excess (a b : ℝ) (y z : Cell n → ℝ) : ℝ :=
  ∑ v ∈ Z, (lowest L F S Z R v (a • y + b • z) - (a * lowest L F S Z R v y + b * lowest L F S Z R v z))

variable {L F S Z R}

theorem gain_nonneg (x : Letter n) (z : Cell n → ℝ) : 0 ≤ gain L F S Z R x z :=
  add_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (sum_nonneg fun _ _ => le_max_right _ _)

theorem loss_nonneg (x : Letter n) (z : Cell n → ℝ) : 0 ≤ loss L F S Z R x z :=
  add_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (sum_nonneg fun _ _ => le_max_right _ _)

theorem debt_nonneg (hR : 0 ≤ R) (z : Cell n → ℝ) : 0 ≤ debt L F S Z R z :=
  mul_nonneg hR (sum_nonneg fun _ _ => mul_nonneg (prob_nonneg _) (le_max_right _ _))

theorem max_sub_max (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring

/-- The difference is linear up to the least means. -/
theorem gain_sub_loss (x : Letter n) (z : Cell n → ℝ) : gain L F S Z R x z - loss L F S Z R x z =
    ∑ e ∈ free L S Z with x ∈ latin L e, z e +
      ∑ v ∈ Z with v.1 ≠ x.1, (hit L S Z v x z - lowest L F S Z R v z) := by
  rw [gain, loss, add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun e _ => max_sub_max _
  · refine sum_congr rfl fun v _ => ?_
    rw [← neg_sub (hit L S Z v x z), max_sub_max]

/-! ## Sums over the letters of a centre -/

theorem swap_types (f : Cell n) (c : Letter n → Letter n → ℝ) :
    ∑ x ∈ latin L f, ∑ v ∈ Z with v.1 ≠ x.1, c v x = ∑ v ∈ Z, ∑ x ∈ latin L f with v.1 ≠ x.1, c v x := by
  simp only [sum_filter]
  exact sum_comm

/-- The balance of a centre. -/
theorem balance {f : Cell n} (hf : ∀ x ∈ latin L f, x ∉ Z) (z : Cell n → ℝ) :
    ∑ x ∈ latin L f, (gain L F S Z R x z - loss L F S Z R x z) =
      ∑ e ∈ S, common L f e * z e - 2 * ∑ v ∈ Z, lowest L F S Z R v z := by
  simp only [gain_sub_loss]
  rw [sum_add_distrib, swap_types, split_sum (L := L) (Z := Z), common_sum, add_sub_assoc, mul_sum, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun v hv => ?_
  rw [sum_sub_distrib, single_sum hf hv]
  congr 1
  rw [← two_types (L := L) f v, sum_mul]
  exact sum_congr rfl fun _ _ => (one_mul _).symm

/-- The cost of a centre, as in the conclusion. -/
def toll (L : Square n) (F S : Finset (Cell n)) (Z : Finset (Letter n)) (R : ℝ) (f : Cell n) (z : Cell n → ℝ) : ℝ :=
  ∑ e ∈ free L S Z, common L f e * |z e| +
    ∑ v ∈ Z, ∑ e ∈ single L S Z v, common L f e * |z e - lowest L F S Z R v z|

theorem max_add_max (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
    ring

/-- A sum over at most one cell. -/
theorem sum_le_apply {T : Finset (Cell n)} (h : #T ≤ 1) {ψ : ℝ → ℝ} (h0 : 0 ≤ ψ 0) (z : Cell n → ℝ) :
    ∑ e ∈ T, ψ (z e) ≤ ψ (∑ e ∈ T, z e) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
  · rw [card_eq_zero.mp h]
    simpa using h0
  · obtain ⟨e, he⟩ := card_eq_one.mp h
    simp [he]

theorem toll_le (hL : IsLatin L) {f : Cell n} (hf : ∀ x ∈ latin L f, x ∉ Z) (z : Cell n → ℝ) :
    toll L F S Z R f z ≤ ∑ x ∈ latin L f, (gain L F S Z R x z + loss L F S Z R x z) := by
  have h1 (x : Letter n) : gain L F S Z R x z + loss L F S Z R x z =
      ∑ e ∈ free L S Z with x ∈ latin L e, |z e| +
        ∑ v ∈ Z with v.1 ≠ x.1, |hit L S Z v x z - lowest L F S Z R v z| := by
    rw [gain, loss, add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun e _ => max_add_max _
    · refine sum_congr rfl fun v _ => ?_
      rw [← neg_sub (hit L S Z v x z), max_add_max]
  simp only [h1]
  rw [sum_add_distrib, swap_types, toll, common_sum]
  refine add_le_add le_rfl (sum_le_sum fun v hv => ?_)
  rw [single_sum hf hv]
  refine sum_le_sum fun x hx => ?_
  exact sum_le_apply (single_card hL fun h => hf x (mem_filter.mp hx).1 (by rw [show x = v from h]; exact hv))
    (ψ := fun t => |t - lowest L F S Z R v z|) (abs_nonneg _) z

/-! ## Least means of the extra letters -/

section Mean
variable {v : Letter n} (hv : 0 < mass L F S Z v) (hR : 1 < R)
include hv

theorem share_nonneg : ∀ e ∈ single L S Z v, 0 ≤ prob L F e / mass L F S Z v := fun _ _ => div_nonneg (prob_nonneg _) hv.le

theorem share_sum : ∑ e ∈ single L S Z v, prob L F e / mass L F S Z v = 1 := by
  rw [← sum_div]
  exact div_self hv.ne'

theorem share_mean {z : Cell n → ℝ} (hz : ∑ e ∈ single L S Z v, prob L F e * z e = 0) :
    ∑ e ∈ single L S Z v, prob L F e / mass L F S Z v * z e = 0 := by
  simp only [div_mul_eq_mul_div]
  rw [← sum_div, hz, zero_div]

include hR

theorem lowest_concave : ConcaveOn ℝ Set.univ (lowest L F S Z R v) := low_concave (share_nonneg hv) (share_sum hv) hR.le

theorem lowest_nonpos {z : Cell n → ℝ} (hz : ∑ e ∈ single L S Z v, prob L F e * z e = 0) : lowest L F S Z R v z ≤ 0 :=
  low_nonpos (share_nonneg hv) (share_sum hv) hR.le (share_mean hv hz)

theorem lowest_excess (h2 : mass L F S Z v ≤ 2) {z : Cell n → ℝ} (hz : ∑ e ∈ single L S Z v, prob L F e * z e = 0) :
    ∑ e ∈ single L S Z v, prob L F e * max (lowest L F S Z R v z - z e) 0 ≤ -2 * lowest L F S Z R v z / (R - 1) := by
  have h := excess_le (share_nonneg hv) (share_sum hv) hR (share_mean hv hz)
  have h3 := lowest_nonpos hv hR hz
  have h4 : ∑ e ∈ single L S Z v, prob L F e * max (lowest L F S Z R v z - z e) 0 =
      mass L F S Z v * ∑ e ∈ single L S Z v, prob L F e / mass L F S Z v * max (lowest L F S Z R v z - z e) 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    field_simp
  have h5 : 0 ≤ -lowest L F S Z R v z / (R - 1) := div_nonneg (by linarith) (by linarith)
  rw [h4]
  refine (mul_le_mul_of_nonneg_left h hv.le).trans ((mul_le_mul_of_nonneg_right h2 h5).trans_eq ?_)
  ring

end Mean

/-- The mean loss of the centres is a small part of the load. -/
theorem loss_mean (hL : IsLatin L) (hF : ∀ f ∈ F, ∀ x ∈ latin L f, x ∉ Z) (hv : ∀ v ∈ Z, 0 < mass L F S Z v) (hR : 1 < R)
    {z : Cell n → ℝ} (hz : ∀ v ∈ Z, ∑ e ∈ single L S Z v, prob L F e * z e = 0) :
    ∑ f ∈ F, ∑ x ∈ latin L f, loss L F S Z R x z ≤ #F * (load L F S Z R z / (R - 1)) := by
  have hR1 : 0 < R - 1 := by linarith
  have h1 (f) (hf : f ∈ F) : ∑ x ∈ latin L f, loss L F S Z R x z ≤
      ∑ e ∈ free L S Z, common L f e * max (-z e) 0 +
        ∑ v ∈ Z, ∑ e ∈ single L S Z v, common L f e * max (lowest L F S Z R v z - z e) 0 := by
    simp only [loss]
    rw [sum_add_distrib, swap_types, common_sum]
    refine add_le_add le_rfl (sum_le_sum fun v hv' => ?_)
    rw [single_sum (hF f hf) hv']
    refine sum_le_sum fun x hx => ?_
    have h2 := single_card (S := S) (Z := Z) hL (x := x) (v := v) fun h => hF f hf x (mem_filter.mp hx).1 (by rw [show x = v from h]; exact hv')
    have h3 := lowest_nonpos (hv v hv') hR (hz v hv')
    unfold hit
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h | h
    · rw [card_eq_zero.mp h]
      simpa using h3
    · obtain ⟨e, he⟩ := card_eq_one.mp h
      simp [he]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, prob_sum, sum_comm]
  simp only [prob_sum]
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h4 : ∑ v ∈ Z, ∑ e ∈ single L S Z v, prob L F e * max (lowest L F S Z R v z - z e) 0 ≤
      ∑ v ∈ Z, -2 * lowest L F S Z R v z / (R - 1) :=
    sum_le_sum fun v hv' => lowest_excess (hv v hv') hR (mass_le hL hF hv') (hz v hv')
  have h5 : 0 ≤ ∑ e ∈ free L S Z, prob L F e * max (-z e) 0 :=
    sum_nonneg fun _ _ => mul_nonneg (prob_nonneg _) (le_max_right _ _)
  have h6 : ∑ e ∈ free L S Z, prob L F e * max (-z e) 0 ≤ debt L F S Z R z / (R - 1) := by
    rw [debt, le_div_iff₀ hR1]
    nlinarith
  refine (add_le_add h6 h4).trans_eq ?_
  rw [load, sub_div, ← sum_div, ← mul_sum]
  ring

end

end Duplex.Plan
