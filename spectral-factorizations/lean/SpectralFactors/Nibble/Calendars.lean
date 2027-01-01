module

public import SpectralFactors.Nibble.Round

@[expose] public section

/-! Eliminating the multiplicity of schedules by the binomial identity. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

/-- Marginal weight of a block still to be assigned. -/
def price (D : ℕ) (z : ℝ) : ℝ := (D * z ^ 2)⁻¹

lemma price_nn (D : ℕ) (z : ℝ) : 0 ≤ price D z := by unfold price; positivity

lemma calendar_step {d D : ℕ} {a z : ℝ} (q : Scale d D a) (hz : a ≤ z) :
    Frame.branch D a z + price D (shrink a z) ≤ exp (3 * step a) * price D z := by
  have hh := q.step_pos
  have hi : price D (shrink a z) = exp (2 * step a) * price D z := by
    unfold price shrink
    rw [mul_pow, exp_neg, show exp (2 * step a) = exp (step a) ^ 2 by
      rw [two_mul,exp_add,sq]]
    have := q.Dpos
    have := q.pos.trans_le hz
    field_simp
  have hb : Frame.branch D a z = (step a * exp (rate D a z)) * price D z := by
    unfold Frame.branch
    rw [show rate D a z = step a * price D z by unfold rate price; rw [div_eq_mul_inv]]
    ring
  rw [hi, hb, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (price_nn _ _)
  calc
    _ ≤ step a * exp (2 * step a) + exp (2 * step a) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith [q.rate_step hz])) hh.le) _
    _ = (step a + 1) * exp (2 * step a) := by ring
    _ ≤ exp (step a) * exp (2 * step a) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

variable {C B L : Type} [Fintype C] [Fintype B] [Fintype L] {d D : ℕ} {a z : ℝ}

namespace Frame

variable (A : Frame C B L d D)

/-- Terminal matchings. -/
def finalSet (a : ℝ) : Finset (Finset B) := univ.filter fun Q =>
  A.Matching Q ∧ A.U Q ≤ 3 * a * A.m ∧
  ∀ l, (((A.vacant Q) ∩ A.line l).card : ℝ) ≤ 3 * a * d

def pool (a : ℝ) (P : Finset B) := (A.finalSet a).filter (P ⊆ ·)

def mass (a z : ℝ) (P : Finset B) : ℝ :=
  ∑ Q ∈ A.pool a P, price D z ^ (Q \ P).card

lemma pool_union (a : ℝ) (P S : Finset B) :
    A.pool a (P ∪ S) = (A.pool a P).filter (S ⊆ ·) := by
  ext Q
  simp [pool,union_subset_iff,and_assoc]

lemma pool_size {a : ℝ} {P Q : Finset B} (h : Q ∈ A.pool a P) :
    ((Q \ P).card : ℝ) ≤ A.U P := by
  obtain ⟨hq,hp⟩ := mem_filter.mp h
  have hQ := A.U_nonneg (mem_filter.mp hq).2.1
  rw [card_sdiff_of_subset hp, Nat.cast_sub (card_le_card hp)]
  unfold U at *
  linarith

lemma calendar_fixed (q : Scale d D a) (hz : a ≤ z)
    {P Q : Finset B} (h : Q ∈ A.pool a P) :
    (∑ S ∈ (A.choices a z P).filter (· ⊆ Q),
      branch D a z ^ S.card * price D (shrink a z) ^ (Q \ (P ∪ S)).card) ≤
      exp (3 * step a * A.U P) * price D z ^ (Q \ P).card := by
  let T := Q \ P
  let x := branch D a z
  let y := price D (shrink a z)
  have hn : 0 ≤ x := mul_nonneg (q.rate_pos hz).le (exp_pos _).le
  have hm : 0 ≤ y := price_nn _ _
  have hs : (A.choices a z P).filter (· ⊆ Q) ⊆ T.powerset := by
    intro S hS
    obtain ⟨hc,hQ⟩ := mem_filter.mp hS
    have hd := (mem_filter.mp hc).2.1
    exact mem_powerset.mpr (fun b hb => mem_sdiff.mpr ⟨hQ hb, disjoint_right.mp hd hb⟩)
  have he (S : Finset B) : Q \ (P ∪ S) = T \ S := by
    ext x
    simp [T,not_or,and_assoc]
  simp_rw [he]
  calc
    _ ≤ ∑ S ∈ T.powerset, x ^ S.card * y ^ (T \ S).card :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = (x + y) ^ T.card := by
      simpa only [prod_const] using (Finset.prod_add (fun _ => x) (fun _ => y) T).symm
    _ ≤ (exp (3 * step a) * price D z) ^ T.card :=
      pow_le_pow_left₀ (add_nonneg hn hm) (calendar_step q hz) _
    _ ≤ _ := by
      rw [mul_pow, ← exp_nat_mul]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (pow_nonneg (price_nn _ _) _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (A.pool_size h) (by have := q.step_pos; positivity)

theorem calendar (q : Scale d D a) (hz : a ≤ z) (P : Finset B) :
    (∑ S ∈ A.choices a z P, branch D a z ^ S.card * A.mass a (shrink a z) (P ∪ S)) ≤
      exp (3 * step a * A.U P) * A.mass a z P := by
  unfold mass
  simp_rw [A.pool_union, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun Q hQ => ?_
  simpa only [sum_filter] using A.calendar_fixed q hz hQ

end Frame

end

end SpectralFactors.Nibble
