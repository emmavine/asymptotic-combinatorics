module

public import PerfectCovers.Full.Evaluation

@[expose] public section

/-! The second multiplicity restores the conjugate letter and the square of its phase. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words NearTransversals.Moments

namespace Full

variable {X : Type*} [Fintype X] [DecidableEq X] {a : X → ℂ} {d : X → ℕ}

/-- The factor on the right may have a zero coordinate. -/
theorem double_error {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖value z 2 - (conj z * value 1 2 * z^2)‖ ≤ 4 * defect z := by
  have he : value z 2 - (conj z * value 1 2 * z^2) =
      2 * z * (((‖z‖^2-1:ℝ):ℂ)) := by
    rw [constant_two,value,Words.slope]
    push_cast
    rw [← Complex.mul_conj']
    norm_num
    ring
  rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (abs_nonneg _)

theorem double_left {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖value z 2‖ ≤ 16 := by
  have hh : ‖Words.slope z 2‖ ≤ 4 := by
    simp only [Words.slope,show 2-1=1 by decide,pow_one,norm_mul,norm_neg,Complex.norm_natCast]
    push_cast
    linarith
  rw [value]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_conj]
  have hb : ‖z‖^2 * ‖z‖ ≤ 2^2 * (2:ℝ) := by gcongr
  linarith

theorem double_right {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖conj z * value 1 2 * z^2‖ ≤ 16 := by
  rw [constant_two,norm_mul,norm_mul,norm_neg,norm_one,norm_pow,Complex.norm_conj,mul_one]
  exact (mul_le_mul hz (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem prod_difference {s : Finset X} {f g : X → ℂ} {M : ℝ} (hm : 1 ≤ M)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ M^s.card * ∑ i ∈ s, ‖f i - g i‖ := by
  have hm' := zero_le_one.trans hm
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hu : ‖∏ j ∈ t, g j‖ ≤ M^t.card := by
      rw [norm_prod,← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j hj => hg j (mem_insert_of_mem hj))
    have hv := ih (fun j hj => hf j (mem_insert_of_mem hj)) (fun j hj => hg j (mem_insert_of_mem hj))
    rw [prod_insert hi,prod_insert hi,sum_insert hi,card_insert_of_notMem hi,
      show f i * (∏ j ∈ t, f j) - g i * (∏ j ∈ t, g j) =
        f i * ((∏ j ∈ t, f j) - ∏ j ∈ t, g j) + (f i - g i) * (∏ j ∈ t, g j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have hw : ‖∏ j ∈ t, g j‖ ≤ M^(t.card+1) := hu.trans (pow_le_pow_right₀ hm (Nat.le_succ t.card : t.card ≤ t.card+1))
    exact (add_le_add (mul_le_mul (hf i (mem_insert_self _ _)) hv (norm_nonneg _) hm')
      (mul_le_mul_of_nonneg_left hw (norm_nonneg _))).trans_eq (by ring)

def target (a : X → ℂ) (d : X → ℕ) : ℂ :=
  (∏ x, conj (a x)) * mainTerm d * ∏ x, (a x)^(d x)

theorem target_present (a : X → ℂ) (d : X → ℕ) :
    target a d = absentProd a d * ∏ x ∈ present d, (conj (a x) * value 1 (d x) * a x^(d x)) := by
  have he : ∏ x, a x ^ d x = ∏ x ∈ present d, a x ^ d x := by
    symm
    apply prod_subset (subset_univ _)
    intro x _ hx
    simp [Nat.eq_zero_of_not_pos (mt mem_present.mpr hx)]
  rw [target,he,← prod_sdiff (subset_univ (present d)) (f := fun x => conj (a x)),
    absentProd,mainTerm,prod_mul_distrib,prod_mul_distrib]
  ring

theorem target_difference (ha : Amplitude a) (hd : ∀ i ∈ present d, d i = 2) :
    ‖evaluate a d - target a d‖ ≤ 32^Words.length d * (4 * ∑ x ∈ present d, defect (a x)) := by
  rw [evaluate_present,target_present,← mul_sub,norm_mul,show (32:ℝ)=2*16 by norm_num,
    mul_pow,mul_assoc]
  refine mul_le_mul (ha.absent d) ?_ (norm_nonneg _) (by positivity)
  refine (prod_difference (by norm_num : (1:ℝ) ≤ 16) ?_ ?_).trans ?_
  · intro i hi
    rw [hd i hi]
    exact double_left (ha.bounded i)
  · intro i hi
    rw [hd i hi]
    exact double_right (ha.bounded i)
  · refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (present_le _)) ?_
      (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [hd i hi]
    exact double_error (ha.bounded i)

end Full

end

end PerfectCovers
