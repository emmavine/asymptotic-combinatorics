module

public import NearTransversals.ParityBlocks
public import NearTransversals.SurplusMean

@[expose] public section

/-! Replacing the product of projected words by the principal value. -/

namespace NearTransversals.Reveal

open Finset Words Moments
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

def principalValue (A : I → Finset L) : ℂ := if PureRows A then mainTerm (counts A) else 0

theorem PureRows.no_singles {A : I → Finset L} (hp : PureRows A) :
    (singles (counts A)).card = 0 := by
  rw [counts,single_card]
  refine sum_eq_zero fun i _ => ?_
  rcases hp i with ht | h
  · simp [isolated,repeated_three,ht.1,ht.2.1]
  · simp [isolated,repeated_three,h.1]

variable {B X : Type*} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    {n : ℕ} {β : ℝ} {A : I → Finset (B × X)}

theorem principal_error (h : SmallScale n (Fintype.card I) β)
    (hb : Fintype.card B ≤ 3) (ha : ThreeRows A) :
    ‖blockWord n (fun _ => 1) (counts A) - principalValue A‖ ≤
      (2^32:ℝ)^Fintype.card I * (β^2)^rounded A := by
  rw [principalValue,rounded]
  by_cases hp : PureRows A
  · rw [if_pos hp,if_pos hp,hp.no_singles,show upHalf 0 = 0 by decide,zero_add,pow_one]
    refine (block_error h ha.length.le).trans ?_
    have hb' : (Fintype.card B:ℝ) * 24 ≤ 72 := by
      linarith [show (Fintype.card B:ℝ) ≤ 3 by exact_mod_cast hb]
    have hu := hb'.trans (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 72) h.size.ne')
    rw [ha.length,pow_mul,← mul_assoc,mul_right_comm _ (β^2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  rw [if_neg hp,if_neg hp,add_zero,sub_zero]
  refine (block_parity h ha.length.le).trans ?_
  have he : upHalf (singles (counts A)).card ≤ 3*Fintype.card I := by
    have := (singles_le _).trans ha.length.le
    unfold upHalf
    omega
  rw [ha.length,mul_pow,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 24) he)
    (by positivity)).trans ?_
  rw [← mul_pow,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

variable {s : Savings} {μ : I → Finset (B × X) → ℝ} {D : B × X → ℝ}

theorem principal_mean_error (hb : Fintype.card B ≤ 3)
    (hl : ∀ i, Law n (s.rate (Fintype.card I)) 3 (μ i))
    (b : Budget n (Fintype.card I) β (s.rate (Fintype.card I)) D) :
    ∑ A, mass μ A * ‖blockWord n (fun _ => 1) (counts A) - principalValue A‖ ≤
      (2^32:ℝ)^Fintype.card I *
      (totalCost s β (Fintype.card I) * 65536^Fintype.card I / s.B^Fintype.card I) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rounded_estimate hl b) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun A _ => ?_
  rw [mul_left_comm _ (mass μ A)]
  by_cases hm : mass μ A = 0
  · simp [hm]
  exact mul_le_mul_of_nonneg_left
    (principal_error b.scale hb (ordinary_of_mass (k := fun _ => 3) hl hm))
    (mass_pos (k := fun _ => 3) hl _)

end

end NearTransversals.Reveal
