module

public import BlockLaws.Model.Scale
public import BlockLaws.Exposure.Average
public import Mathlib.Algebra.BigOperators.Field
public import BlockLaws.Model.Move

@[expose] public section

namespace BlockLaws.Model

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {s v : Sizes i} {a b : Colour i}

theorem profile_nonneg {p : Colour i → ℝ} (hp : IsLaw p) :
    0 ≤ Profile n p v :=
  sum_nonneg fun X _ => hp.samples.1 X

theorem advance (hs : Valid n s) (hn : 0 < n) (ha : s a < v a) (hb : v b < s b) :
    Profile n (prob n s) v ≤ Profile n (prob n s) (move v a b) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hab : a ≠ b := by rintro rfl; omega
  have he := balance (n := n) (prob n s) (Nat.zero_lt_of_lt ha) hab
  have h1 : (v b : ℝ) + 1 ≤ s b := by exact_mod_cast hb
  have h2 : (s a : ℝ) ≤ v a := by exact_mod_cast ha.le
  have hd : ((v b : ℝ) + 1) * prob n s a ≤ v a * prob n s b := by
    unfold prob
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm ((v b : ℝ)+1)]
    exact div_le_div_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) hn'.le
  have hp := hs.positive hn b
  have hq : 0 < (v a : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ha
  apply le_of_mul_le_mul_right _ (mul_pos hq hp)
  rw [← mul_assoc, he, mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (profile_nonneg (hs.law hn))

def excess (v s : Sizes i) : ℕ := ∑ a, (v a - s a)

theorem sum_move (ha : 0 < v a) : ∑ c, move v a b c = ∑ c, v c := by
  have he (c : Colour i) : move v a b c + (if a = c then 1 else 0) =
      v c + if b = c then 1 else 0 := by
    unfold move
    by_cases h : a = c
    · subst c
      simp only [if_true]
      omega
    · simp [h]
  simpa [sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun c _ => he c)

theorem lower_excess (ha : s a < v a) (hb : v b < s b) :
    excess (move v a b) s < excess v s := by
  have hab : a ≠ b := by rintro rfl; omega
  apply sum_lt_sum
  · intro c _
    by_cases hc : a = c
    · subst c
      simp [move, hab.symm]
      omega
    by_cases h : b = c
    · subst c
      rw [count_b hab]
      omega
    simp [move,hc,h]
  · refine ⟨a,mem_univ _,?_⟩
    simp [move,hab.symm]
    omega

theorem improves (hs : Valid n s) (hv : (∑ a, v a) = n) (hne : v ≠ s) :
    (∃ a, s a < v a) ∧ (∃ b, v b < s b) := by
  have hu : ∃ c, v c ≠ s c := Function.ne_iff.mp hne
  obtain ⟨c,hc⟩ := hu
  constructor
  · by_contra! h
    have hh := sum_lt_sum (s := univ) (fun d _ => h d)
      ⟨c,mem_univ _, lt_of_le_of_ne (h c) hc⟩
    rw [hv,hs.2.1] at hh
    exact (lt_irrefl _ hh)
  · by_contra! h
    have hh := sum_lt_sum (s := univ) (fun d _ => h d)
      ⟨c,mem_univ _, lt_of_le_of_ne (h c) hc.symm⟩
    rw [hv,hs.2.1] at hh
    exact (lt_irrefl _ hh)

/-- Among all profiles of the multinomial law, the prescribed counts attain the maximum. -/
theorem modal (hs : Valid n s) (hn : 0 < n) (v : Sizes i) (hv : (∑ a, v a) = n) :
    Profile n (prob n s) v ≤ Profile n (prob n s) s := by
  by_cases he : v = s
  · exact le_of_eq (congrArg _ he)
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := improves hs hv he
  exact (advance hs hn ha hb).trans
    (modal hs hn (move v a b) ((sum_move (Nat.zero_lt_of_lt ha)).trans hv))
termination_by excess v s
decreasing_by exact lower_excess ha hb


end
end BlockLaws.Model
