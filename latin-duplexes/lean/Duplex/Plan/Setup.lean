module

public import Duplex.Dense.Basic
public import Duplex.Plan.Trim

@[expose] public section

/-!
# Centres, extra cells and extra letters

`F` is a set of centres, `S` a set of cells and `Z` a set of letters which no centre contains.
`single L S Z v` are the cells of `S` whose only letter in `Z` is `v`, and `free L S Z` the other cells of `S`.
`prob L F e` is the mean number of letters of `e` in a uniform centre.
-/

namespace Duplex.Plan
open Finset ProperPlex ProperPlex.LatinParity Duplex.Dense

noncomputable section

variable {n : ℕ} {L : Square n} {F S : Finset (Cell n)} {Z : Finset (Letter n)}

/-- The number of common letters. -/
def common (L : Square n) (f e : Cell n) : ℝ := #(latin L f ∩ latin L e)

/-- The mean number of letters of `e` in a centre. -/
def prob (L : Square n) (F : Finset (Cell n)) (e : Cell n) : ℝ := (∑ f ∈ F, common L f e) / #F

/-- The cells of `S` whose only letter in `Z` is `v`. -/
def single (L : Square n) (S : Finset (Cell n)) (Z : Finset (Letter n)) (v : Letter n) : Finset (Cell n) :=
  {e ∈ S | latin L e ∩ Z = {v}}

/-- The other cells of `S`. -/
def free (L : Square n) (S : Finset (Cell n)) (Z : Finset (Letter n)) : Finset (Cell n) := {e ∈ S | #(latin L e ∩ Z) ≠ 1}

/-- The weight of the cells of `v`. -/
def mass (L : Square n) (F S : Finset (Cell n)) (Z : Finset (Letter n)) (v : Letter n) : ℝ := ∑ e ∈ single L S Z v, prob L F e

theorem common_nonneg (f e : Cell n) : 0 ≤ common L f e := Nat.cast_nonneg _

theorem common_eq (f e : Cell n) : common L f e = ∑ x ∈ latin L f, if x ∈ latin L e then (1 : ℝ) else 0 := by
  rw [common, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]

/-- A weighted sum, letter by letter of the centre. -/
theorem common_sum (T : Finset (Cell n)) (f : Cell n) (y : Cell n → ℝ) :
    ∑ e ∈ T, common L f e * y e = ∑ x ∈ latin L f, ∑ e ∈ T with x ∈ latin L e, y e := by
  simp only [common_eq, sum_mul, ite_mul, one_mul, zero_mul, sum_filter]
  exact sum_comm

theorem prob_nonneg (e : Cell n) : 0 ≤ prob L F e := div_nonneg (sum_nonneg fun _ _ => common_nonneg _ _) (Nat.cast_nonneg _)

/-- The mean over the centres. -/
theorem prob_sum (T : Finset (Cell n)) (y : Cell n → ℝ) :
    ∑ f ∈ F, ∑ e ∈ T, common L f e * y e = #F * ∑ e ∈ T, prob L F e * y e := by
  rcases F.eq_empty_or_nonempty with rfl | h
  · simp
  have h0 : (#F : ℝ) ≠ 0 := by exact_mod_cast h.card_ne_zero
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [prob, ← sum_mul]
  field_simp

theorem mem_single {v : Letter n} {e : Cell n} : e ∈ single L S Z v ↔ e ∈ S ∧ latin L e ∩ Z = {v} := mem_filter

theorem single_letter {v : Letter n} {e : Cell n} (h : e ∈ single L S Z v) : v ∈ latin L e :=
  (mem_inter.mp ((mem_single.mp h).2 ▸ mem_singleton_self v)).1

/-- The cells of `S`, sorted. -/
theorem split_sum (y : Cell n → ℝ) :
    ∑ e ∈ S, y e = ∑ e ∈ free L S Z, y e + ∑ v ∈ Z, ∑ e ∈ single L S Z v, y e := by
  have h1 : ∑ v ∈ Z, ∑ e ∈ single L S Z v, y e = ∑ e ∈ S with #(latin L e ∩ Z) = 1, y e := by
    simp only [single, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    split_ifs with h
    · obtain ⟨v, hv⟩ := card_eq_one.mp h
      have hvZ : v ∈ Z := (mem_inter.mp (hv ▸ mem_singleton_self v)).2
      rw [sum_eq_single_of_mem v hvZ fun u _ hu => if_neg fun h' => hu ?_, if_pos hv]
      exact (singleton_injective (hv.symm.trans h')).symm
    · refine sum_eq_zero fun v _ => if_neg fun h' => h ?_
      rw [h', card_singleton]
  rw [h1, add_comm]
  exact (sum_filter_add_sum_filter_not S (fun e => #(latin L e ∩ Z) = 1) y).symm

theorem single_subset (v : Letter n) : single L S Z v ⊆ S := filter_subset _ _

theorem free_subset : free L S Z ⊆ S := filter_subset _ _

theorem not_free {v : Letter n} {e : Cell n} (h : e ∈ single L S Z v) : e ∉ free L S Z := fun h' =>
  (mem_filter.mp h').2 (by rw [(mem_single.mp h).2, card_singleton])

theorem single_unique {v u : Letter n} {e : Cell n} (h : e ∈ single L S Z v) (h' : e ∈ single L S Z u) : v = u :=
  singleton_injective ((mem_single.mp h).2.symm.trans (mem_single.mp h').2)

/-- Another letter lies in at most one cell of `v`. -/
theorem single_card (hL : IsLatin L) {v x : Letter n} (h : x ≠ v) : #{e ∈ single L S Z v | x ∈ latin L e} ≤ 1 :=
  card_le_one.mpr fun a ha b hb => by
    rw [mem_filter] at ha hb
    exact linear hL h ha.2 (single_letter ha.1) hb.2 (single_letter hb.1)

/-- Another letter of the same type lies in no cell of `v`. -/
theorem single_empty {v x : Letter n} (h : x ≠ v) (h1 : v.1 = x.1) : {e ∈ single L S Z v | x ∈ latin L e} = ∅ :=
  filter_eq_empty_iff.mpr fun e he hx => h (by
    have h2 := mem_label.mp (single_letter he)
    have h3 := mem_label.mp hx
    exact Prod.ext h1.symm (by rw [← h2, ← h3, h1]))

/-- Two letters of a centre have a type other than the type of `v`. -/
theorem two_types (f : Cell n) (v : Letter n) : ∑ x ∈ latin L f with v.1 ≠ x.1, (1 : ℝ) = 2 := by
  rw [sum_filter, ← cellSum, cell_total]
  obtain ⟨k, y⟩ := v
  rw [Fin.sum_univ_three]
  fin_cases k <;> norm_num

/-- The cells of `v`, letter by letter of a centre. -/
theorem single_sum {f : Cell n} (hf : ∀ x ∈ latin L f, x ∉ Z) {v : Letter n} (hv : v ∈ Z) (y : Cell n → ℝ) :
    ∑ e ∈ single L S Z v, common L f e * y e =
      ∑ x ∈ latin L f with v.1 ≠ x.1, ∑ e ∈ single L S Z v with x ∈ latin L e, y e := by
  rw [common_sum, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  split_ifs with h
  · rfl
  · rw [single_empty (fun h' : x = v => hf x hx (by rw [h']; exact hv)) (not_ne_iff.mp h), sum_empty]

theorem mass_le (hL : IsLatin L) (hF : ∀ f ∈ F, ∀ x ∈ latin L f, x ∉ Z) {v : Letter n} (hv : v ∈ Z) : mass L F S Z v ≤ 2 := by
  rcases F.eq_empty_or_nonempty with rfl | h
  · simp [mass, prob]
  have h0 : (0 : ℝ) < #F := by exact_mod_cast h.card_pos
  have h1 : (#F : ℝ) * mass L F S Z v ≤ #F * 2 := by
    have := prob_sum (L := L) (F := F) (single L S Z v) fun _ => 1
    simp only [mul_one] at this
    rw [mass, ← this, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun f hf => ?_
    have h2 := single_sum (S := S) (hF f hf) hv fun _ => 1
    simp only [mul_one] at h2
    rw [h2, ← two_types (L := L) f v]
    refine sum_le_sum fun x hx => ?_
    have h3 := single_card (S := S) (Z := Z) hL (x := x) (v := v) fun h' => hF f hf x (mem_filter.mp hx).1 (by rw [show x = v from h']; exact hv)
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast h3
  exact le_of_mul_le_mul_left h1 h0

end

end Duplex.Plan
