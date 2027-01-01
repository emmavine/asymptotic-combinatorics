module

/- The first two proofs are adapted from ProperPlex/Choice/Transfer.lean. -/

public import ProperPlex.Choice.Correction

@[expose] public section

/-! # Simultaneous correction towards a real target

The target need not lie on the grid. Integral pairings with the target become pairings close
to an integer after rounding, and a nonnegative real part is all the kernel needs. -/

noncomputable section

namespace Splitting
open Finset ProperPlex ProperPlex.Transfer

section Kernel
variable {H : Type} [AddCommGroup H] [Fintype H] (R : Balls H) (C : Characters H)

theorem kernel_ne_real {l i : ℕ} (u : H) (hsize : Fintype.card H < 2 ^ l)
    (hi : 4 * (R.level (i+1)).card ≤ 5 * (R.level i).card)
    (hsep : ∀ a, 0 ≤ (C.phase a u).re ∨ ∃ t, R.mem 1 t ∧ (C.phase a t).re ≤ 0) :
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
    rcases hsep a with hp | ⟨t,ht,ht'⟩
    · exact (neg_nonpos.mpr he).trans (by positivity)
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

theorem finite_transfer_real {l : ℕ} (u : H) (hsize : Fintype.card H < 2 ^ l)
    (hsep : ∀ a, 0 ≤ (C.phase a u).re ∨ ∃ t, R.mem 1 t ∧ (C.phase a t).re ≤ 0) :
    R.mem (8 * l * l) u := by
  obtain ⟨i,hi,hg⟩ := R.slow_growth hsize
  have hv := kernel_ne_real R C u hsize hg hsep
  have hb : R.mem (l * (i+i)) u := by
    by_contra hn
    exact hv (C.vanishing R i l u hn)
  apply R.mono _ hb
  rw [Nat.mul_comm l]
  exact Nat.mul_le_mul_right l (by omega)

end Kernel

theorem wave_near {t : ℝ} {j : ℤ} (h : |t - j| ≤ 1 / 4) : 0 ≤ (wave t).re := by
  have he : (wave t).re = Real.cos (2 * Real.pi * (t - j)) := by
    rw [wave, Complex.exp_ofReal_mul_I_re,
      show 2 * Real.pi * t = 2 * Real.pi * (t - j) + j * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  rw [he]
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have hp := Real.pi_pos
  exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩

variable {ι E V : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [DecidableEq V]
  {M l : ℕ} [NeZero M] {A : E → Finset V} {D : Finset E} {δ : ι → E → ℝ}
  {K U : ℝ} {u : ι → ℝ}

/-- Simultaneous correction. The real target u satisfies the short integer tests. -/
theorem real_correction (hK : 0 < K) (hU : 0 < U)
    (huM : U ≤ (M : ℝ)) (hM : 2 * Fintype.card ι * U ≤ (M : ℝ))
    (hsize : M ^ Fintype.card ι < 2 ^ l) (h : Compatible A D δ K U u) :
    ∃ w : E → ℝ, (∀ e ∉ D, w e = 0) ∧ (∀ v, starSum A w v = 0) ∧
      (∀ e, |w e| ≤ 4 * (l : ℝ)^2 / K) ∧
      ∀ i, ∃ z : ℤ, |(∑ e, w e * δ i e) - u i - z| ≤ (8 * (l : ℝ)^2 + 1) / U := by
  have hm : 0 < (M : ℝ) := hU.trans_le huM
  have he : 1 / (2 * M : ℝ) ≤ 1 / U := by
    gcongr
    linarith
  have hM' : (Fintype.card ι : ℝ) * U * (1/(2*M : ℝ)) ≤ 1/4 := by
    field_simp
    linarith
  have hd : 0 ≤ 1 / (2 * K) := by positivity
  have hε : 0 ≤ 1 / U := by positivity
  obtain ⟨v, hv⟩ := approx_point M u
  have hdet := detects A D δ hK h
  have hreach : (shifts M (variations A D) (directions δ) (1 / (2 * K)) (1 / U) hd hε).mem
      (8*l*l) (gridPoint M v) := by
    apply finite_transfer_real _ (gridChars ι M)
    · simpa [Grid, Fintype.card_fun, ZMod.card] using hsize
    intro a
    by_cases hh : ∃ i, U ≤ |(lift a i : ℝ)|
    · obtain ⟨i,hi⟩ := hh
      exact Or.inr (high_step hd hε hU le_rfl a i hi)
    have hn : ∀ i, |(lift a i : ℝ)| ≤ U :=
      fun i => le_of_not_ge (fun h => hh ⟨i,h⟩)
    by_cases hj : ∃ j : ℤ, dot (lift a) u = j
    · left
      obtain ⟨j, hj⟩ := hj
      rw [grid_phase]
      apply wave_near (j := j)
      rw [← hj]
      exact (point_dot_bound hn hU.le hv).trans hM'
    · exact Or.inr (low_step hd hε hU he hM' a hn (hdet _ hn hj))
  obtain ⟨w, hw, hw', b, hb, he'⟩ := hreach
  refine ⟨w, hw.1, hw.2, fun e => ?_, fun i => ?_⟩
  · refine (hw' e).trans_eq ?_
    push_cast
    ring
  · obtain ⟨z,hz⟩ := point_difference hb i
    refine ⟨z, ?_⟩
    have h₁ := he' i
    have h₂ := hv i
    have h₃ : (∑ e, w e * δ i e) - u i - z =
        -(point M b i - directions δ w i) + (point M v i - u i) := by
      rw [← hz]
      change _ = -(point M b i - ∑ e, w e * δ i e) + _
      ring
    rw [h₃]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    calc
      _ ≤ ((8*l*l : ℕ) : ℝ) * (1 / U) + 1 / U := add_le_add h₁ (h₂.trans he)
      _ = _ := by push_cast; ring

end Splitting

end
