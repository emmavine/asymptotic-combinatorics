module

public import ProperPlex.Choice.Expansion

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

variable {H : Type} [AddCommGroup H] [Fintype H] (R : Balls H) (C : Characters H)

namespace Characters

theorem kernel_re (A : Finset H) (l : ℕ) (u : H) :
    (C.kernel A l u).re = ∑ a, ‖C.coeff A a‖ ^ (2*l) * (C.phase a u).re := by
  rw [kernel, Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [Complex.mul_conj', ← pow_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem kernel_ne {l i : ℕ} (u : H) (hsize : Fintype.card H < 2 ^ l)
    (hi : 4 * (R.level (i+1)).card ≤ 5 * (R.level i).card)
    (hsep : ∀ a, C.phase a u ≠ 1 → ∃ t, R.mem 1 t ∧ (C.phase a t).re ≤ 0) :
    C.kernel (R.level i) l u ≠ 0 := by
  classical
  let A := R.level i
  let N := (A.card : ℝ)
  let err := (N/2)^(2*l)
  have hn : 0 < N := by dsimp [N,A]; exact_mod_cast R.card_pos i
  have he : 0 ≤ err := by unfold err; positivity
  have hl : (Fintype.card H : ℝ) < 2 ^ (2*l) := by
    exact_mod_cast hsize.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : l ≤ 2*l))
  have hs : (Fintype.card H : ℝ)*err < N^(2*l) := by
    dsimp [err]
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm _ ((2 : ℝ) ^ _)]
    exact mul_lt_mul_of_pos_right hl (by positivity)
  have hb (a : H) : (if a = 0 then N^(2*l) else (0 : ℝ)) - err ≤
      ‖C.coeff A a‖ ^ (2*l) * (C.phase a u).re := by
    by_cases hz : a = 0
    · subst a
      rw [if_pos rfl,C.coeff_zero,C.trivial,Complex.one_re,mul_one,Complex.norm_natCast]
      exact sub_le_self _ he
    rw [if_neg hz, zero_sub]
    by_cases hp : C.phase a u = 1
    · rw [hp,Complex.one_re,mul_one]
      exact (neg_nonpos.mpr he).trans (by positivity)
    obtain ⟨t,ht,ht'⟩ := hsep a hp
    have hu : ‖C.coeff A a‖ ^ (2*l) ≤ err :=
      pow_le_pow_left₀ (norm_nonneg _) (C.peak_bound R hi ht ht') _
    have hr : -1 ≤ (C.phase a u).re := by
      have hh := Complex.abs_re_le_norm (C.phase a u)
      rw [C.norm] at hh
      exact (abs_le.mp hh).1
    have hw := mul_le_mul_of_nonneg_left hr (pow_nonneg (norm_nonneg (C.coeff A a)) (2*l))
    linarith
  have hv : 0 < (C.kernel A l u).re := by
    rw [C.kernel_re]
    refine lt_of_lt_of_le ?_ (sum_le_sum (s := univ) (fun a _ => hb a))
    rw [sum_sub_distrib]
    simpa [sub_pos] using sub_pos.mpr hs
  intro hz
  change C.kernel A l u = 0 at hz
  rw [hz, Complex.zero_re] at hv
  exact lt_irrefl _ hv

end Characters

/-- A nontrivial target is reached by adding a bounded number of small shifts
if each character detecting that target sees a large angle on some shift. -/
theorem finite_transfer {l : ℕ} (u : H) (hsize : Fintype.card H < 2 ^ l)
    (hsep : ∀ a, C.phase a u ≠ 1 → ∃ t, R.mem 1 t ∧ (C.phase a t).re ≤ 0) :
    R.mem (8 * l * l) u := by
  obtain ⟨i,hi,hg⟩ := R.slow_growth hsize
  have hv := C.kernel_ne R u hsize hg hsep
  have hb : R.mem (l * (i+i)) u := by
    by_contra hn
    exact hv (C.vanishing R i l u hn)
  apply R.mono _ hb
  rw [Nat.mul_comm l]
  exact Nat.mul_le_mul_right l (by omega)

end ProperPlex.Transfer
