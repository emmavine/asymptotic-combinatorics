module

public import Duplex.Plan.Loads

@[expose] public section

/-!
# Comparison with chords

The least means are concave. On a segment, the sum `excess` of their defects controls the losses at every letter,
and it is controlled by the defect of the load, or by the balances at two letters of different types.
-/

namespace Duplex.Plan
open Finset ProperPlex ProperPlex.LatinParity Duplex.Dense

noncomputable section

variable {n : ℕ} {L : Square n} {F S : Finset (Cell n)} {Z : Finset (Letter n)} {R : ℝ}

/-- The excess of one least mean. -/
def defect (L : Square n) (F S : Finset (Cell n)) (Z : Finset (Letter n)) (R a b : ℝ) (y z : Cell n → ℝ) (v : Letter n) : ℝ :=
  lowest L F S Z R v (a • y + b • z) - (a * lowest L F S Z R v y + b * lowest L F S Z R v z)

theorem excess_eq (a b : ℝ) (y z : Cell n → ℝ) : excess L F S Z R a b y z = ∑ v ∈ Z, defect L F S Z R a b y z v := rfl

theorem defect_nonneg (hv : ∀ v ∈ Z, 0 < mass L F S Z v) (hR : 1 < R) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (y z : Cell n → ℝ) {v : Letter n} (h : v ∈ Z) : 0 ≤ defect L F S Z R a b y z v :=
  sub_nonneg.mpr ((lowest_concave (hv v h) hR).2 (Set.mem_univ y) (Set.mem_univ z) ha hb hab)

theorem hit_chord (v x : Letter n) (a b : ℝ) (y z : Cell n → ℝ) :
    hit L S Z v x (a • y + b • z) = a * hit L S Z v x y + b * hit L S Z v x z := by
  simp only [hit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]

/-- The positive part of a sum. -/
theorem max_chord {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p q e r : ℝ} (he : 0 ≤ e) (hr : r ≤ a * p + b * q + e) :
    max r 0 ≤ a * max p 0 + b * max q 0 + e := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_left p 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left q 0) hb
  have h3 := mul_nonneg ha (le_max_right p 0)
  have h4 := mul_nonneg hb (le_max_right q 0)
  exact max_le (by linarith) (by linarith)

section Segment
variable (hv : ∀ v ∈ Z, 0 < mass L F S Z v) (hR : 1 < R) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (y z : Cell n → ℝ)

/-- The balance at a letter falls below its chord by the excesses of the other types. -/
theorem balance_chord (a b : ℝ) (y z : Cell n → ℝ) (x : Letter n) :
    gain L F S Z R x (a • y + b • z) - loss L F S Z R x (a • y + b • z) +
      ∑ v ∈ Z with v.1 ≠ x.1, defect L F S Z R a b y z v =
    a * (gain L F S Z R x y - loss L F S Z R x y) + b * (gain L F S Z R x z - loss L F S Z R x z) := by
  simp only [gain_sub_loss, hit_chord, defect, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum]
  ring

include hv hR ha hb hab

theorem excess_nonneg : 0 ≤ excess L F S Z R a b y z := sum_nonneg fun _ h => defect_nonneg hv hR ha hb hab y z h

theorem excess_part (x : Letter n) : ∑ v ∈ Z with v.1 ≠ x.1, defect L F S Z R a b y z v ≤ excess L F S Z R a b y z :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ h _ => defect_nonneg hv hR ha hb hab y z h

/-- Two letters of different types see all excesses. -/
theorem excess_two {x x' : Letter n} (h : x.1 ≠ x'.1) : excess L F S Z R a b y z ≤
    ∑ v ∈ Z with v.1 ≠ x.1, defect L F S Z R a b y z v + ∑ v ∈ Z with v.1 ≠ x'.1, defect L F S Z R a b y z v := by
  rw [excess_eq, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun v hv' => ?_
  have h0 := defect_nonneg hv hR ha hb hab y z hv'
  by_cases h1 : v.1 = x.1
  · rw [if_neg (not_not.mpr h1), if_pos (fun h2 => h (h1.symm.trans h2)), zero_add]
  · rw [if_pos h1]
    split_ifs <;> linarith

theorem loss_chord (x : Letter n) : loss L F S Z R x (a • y + b • z) ≤
    a * loss L F S Z R x y + b * loss L F S Z R x z + excess L F S Z R a b y z := by
  have h1 : ∑ e ∈ free L S Z with x ∈ latin L e, max (-(a • y + b • z) e) 0 ≤
      a * ∑ e ∈ free L S Z with x ∈ latin L e, max (-y e) 0 + b * ∑ e ∈ free L S Z with x ∈ latin L e, max (-z e) 0 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e _ => (max_chord ha hb le_rfl ?_).trans_eq (add_zero _)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have h2 : ∑ v ∈ Z with v.1 ≠ x.1, max (lowest L F S Z R v (a • y + b • z) - hit L S Z v x (a • y + b • z)) 0 ≤
      a * ∑ v ∈ Z with v.1 ≠ x.1, max (lowest L F S Z R v y - hit L S Z v x y) 0 +
      b * ∑ v ∈ Z with v.1 ≠ x.1, max (lowest L F S Z R v z - hit L S Z v x z) 0 +
        ∑ v ∈ Z with v.1 ≠ x.1, defect L F S Z R a b y z v := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v h => max_chord ha hb (defect_nonneg hv hR ha hb hab y z (mem_filter.mp h).1) ?_
    rw [hit_chord, defect]
    linarith
  have h3 := excess_part hv hR ha hb hab y z x
  simp only [loss]
  linarith

theorem gain_chord (x : Letter n) : gain L F S Z R x (a • y + b • z) ≤ a * gain L F S Z R x y + b * gain L F S Z R x z := by
  have h1 : ∑ e ∈ free L S Z with x ∈ latin L e, max ((a • y + b • z) e) 0 ≤
      a * ∑ e ∈ free L S Z with x ∈ latin L e, max (y e) 0 + b * ∑ e ∈ free L S Z with x ∈ latin L e, max (z e) 0 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e _ => (max_chord ha hb le_rfl ?_).trans_eq (add_zero _)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have h2 : ∑ v ∈ Z with v.1 ≠ x.1, max (hit L S Z v x (a • y + b • z) - lowest L F S Z R v (a • y + b • z)) 0 ≤
      a * ∑ v ∈ Z with v.1 ≠ x.1, max (hit L S Z v x y - lowest L F S Z R v y) 0 +
      b * ∑ v ∈ Z with v.1 ≠ x.1, max (hit L S Z v x z - lowest L F S Z R v z) 0 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v h => (max_chord ha hb le_rfl ?_).trans_eq (add_zero _)
    have := defect_nonneg hv hR ha hb hab y z (mem_filter.mp h).1
    rw [defect] at this
    rw [hit_chord]
    linarith
  simp only [gain]
  linarith

omit hv hab in
theorem debt_chord : debt L F S Z R (a • y + b • z) ≤ a * debt L F S Z R y + b * debt L F S Z R z := by
  have h1 : ∑ e ∈ free L S Z, prob L F e * max (-(a • y + b • z) e) 0 ≤
      a * ∑ e ∈ free L S Z, prob L F e * max (-y e) 0 + b * ∑ e ∈ free L S Z, prob L F e * max (-z e) 0 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    have h2 : max (-(a • y + b • z) e) 0 ≤ a * max (-y e) 0 + b * max (-z e) 0 + 0 := by
      refine max_chord ha hb le_rfl ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    refine (mul_le_mul_of_nonneg_left h2 (prob_nonneg e)).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq ?_
  simp only [debt]
  ring

/-- The load falls below its chord by at least twice the excess. -/
theorem load_chord : load L F S Z R (a • y + b • z) + 2 * excess L F S Z R a b y z ≤
    a * load L F S Z R y + b * load L F S Z R z := by
  have h1 := debt_chord (L := L) (F := F) (S := S) (Z := Z) hR ha hb y z
  simp only [load, excess, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith

end Segment

/-! ## Convexity -/

section Convex
variable (hv : ∀ v ∈ Z, 0 < mass L F S Z v) (hR : 1 < R)
include hv hR

theorem gain_convex (x : Letter n) : ConvexOn ℝ Set.univ (gain L F S Z R x) :=
  ⟨convex_univ, fun y _ z _ _ _ ha hb hab => gain_chord hv hR ha hb hab y z x⟩

theorem load_convex : ConvexOn ℝ Set.univ (load L F S Z R) :=
  ⟨convex_univ, fun y _ z _ _ _ ha hb hab => by
    have h1 := load_chord hv hR ha hb hab y z
    have h2 := excess_nonneg hv hR ha hb hab y z
    simp only [smul_eq_mul]
    linarith⟩

omit hv in
theorem debt_convex : ConvexOn ℝ Set.univ (debt L F S Z R) :=
  ⟨convex_univ, fun y _ z _ _ _ ha hb _ => debt_chord hR ha hb y z⟩

theorem load_nonneg {z : Cell n → ℝ} (hz : ∀ v ∈ Z, ∑ e ∈ single L S Z v, prob L F e * z e = 0) : 0 ≤ load L F S Z R z := by
  have h1 := debt_nonneg (L := L) (F := F) (S := S) (Z := Z) (by linarith : (0 : ℝ) ≤ R) z
  have h2 : ∑ v ∈ Z, lowest L F S Z R v z ≤ 0 := sum_nonpos fun v h => lowest_nonpos (hv v h) hR (hz v h)
  rw [load]
  linarith

end Convex

end

end Duplex.Plan
