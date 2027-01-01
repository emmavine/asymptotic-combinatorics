module

public import PerfectCovers.Full.Comparison
public import PerfectCovers.Full.Expansion

@[expose] public section

/-! Uniform exponential control of both the number of active rows and the total defect. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Reveal NearTransversals.Words Real Filter

namespace Full

variable {n j k : ℕ} {u a : Point n} {lam β R : ℝ} {w : Array3 n}
    {p : Parameters} {s : Savings}

def inflation (n : ℕ) (lam : ℝ) : ℝ := exp ((n:ℝ)*(1-lam)/8)

theorem inflation_ge {lam : ℝ} (hl : lam ≤ 1) (n : ℕ) : 1 ≤ inflation n lam :=
  one_le_exp_iff.mpr (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hl)) (by norm_num))

theorem inflate_decay (b : Reserve n j β R (1-lam)) (hl : 0 ≤ lam)
    (hj : n ≤ 4*(n-j)) :
    inflation n lam * lam^(n-j) * exp (3*R*β*n*(1-lam)) ≤ 1 := by
  have he : lam ≤ exp (-(1-lam)) := by linarith [add_one_le_exp (-(1-lam))]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl he _) (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_one_iff]
  have hc : (n:ℝ) ≤ 4*((n-j:ℕ):ℝ) := by exact_mod_cast hj
  have hh : 3*R*β*n + n/8 ≤ ((n-j:ℕ):ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right b.small (Nat.cast_nonneg (α := ℝ) n),
      hc,Nat.cast_nonneg (α := ℝ) n]
  linarith only [mul_le_mul_of_nonneg_right hh b.pos]

theorem inflate_mult (hn : 0 < n) (hu : UnitBlocks u) (hl : 0 ≤ lam) (he : lam ≤ 1) :
    inflation n lam * ‖multiplier u lam‖ ≤ 1 := by
  rw [multiplier,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,← mul_assoc]
  have hm : lam ≤ exp (-(1-lam)) := by linarith [add_one_le_exp (-(1-lam))]
  refine mul_le_one₀ ?_ (norm_nonneg _) (Z_le hu)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hm _) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_one_iff]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr he)]

theorem inflated_term (hr : Reserve n j β (s.rate j) (1-lam)) (hl : 0 ≤ lam)
    (hj : j ≤ n) :
    inflation n lam * ((n.choose j:ℝ) * lam^(n-j) * ((2^35:ℝ)^j *
      exp (3*s.rate j*β*n*(1-lam)) * β^(2*j) /
      exp (log (s.rate j)/6)^j)) ≤ s.cost * (1/8)^j := by
  have hp := hr.scale.pos
  have hn := hr.scale.order
  have hc : n ≤ 4*(n-j) := by have := hr.scale.cube; omega
  have hb := hr.scale.choose hj le_rfl
  have hf := inflate_decay hr hl hc
  have h1 := mul_nonneg (mul_nonneg (show 0 ≤ inflation n lam from (exp_pos _).le)
    (pow_nonneg hl (n-j))) (exp_pos (3*s.rate j*β*n*(1-lam))).le
  rw [← div_one s.cost]
  refine s.combine (j := j) (h := 0) h1 zero_le_one
    (by norm_num : (0:ℝ) < 1) (by positivity) hb hf ?_ (s.rate_save (le_refl j)) ?_
  · simp only [one_mul,pow_zero,add_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ s.one)
  · rw [pow_mul β]
    simp only [add_zero,pow_zero]
    exact le_of_eq (by ring)

theorem inflated_item (hf : Frame w a lam) (hw : Polystochastic w)
    (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam) (hj : j ≤ n) (hj' : 0 < j) (r : Fin j → Choice3) :
    inflation n lam * ‖mixedItem w a lam n ⌊p.α*n⌋₊ j r‖ ≤ s.cost * (1/8)^j := by
  have hc := s.cost_pos
  rw [mixedItem, Nat.sub_self]
  split
  · rename_i hpass
    have hu := hpass.length
    rw [mixedIndex_card,mul_zero,add_zero] at hu
    have hb := cutoff_bound p hu
    have hr := hs.reserve hf.size hj' hb (sub_nonneg.mpr hf.le) (show 1-lam ≤ p.ε by linarith)
    have ht : 3/4 ≤ lam := by linarith [p.epsilon_small,p.alpha_small]
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hf.pos.le]
    have he := hf.profile_bound (h := 0) hw ht hr r
    simp only [mul_zero,add_zero] at he
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hf.pos.le _))) (zero_le_one.trans (inflation_ge hf.le n))).trans (inflated_term hr hf.pos.le hj)
  · rw [norm_zero,mul_zero]; positivity

theorem neutral_item (hw : Polystochastic w) (hn : 0 < n) (hs : s.Fits p.α p.ε)
    (hj : j ≤ n) (hj' : 0 < j) (r : Fin j → Choice3) :
    ‖mixedItem w (fun _ => 1) 1 n ⌊p.α*n⌋₊ j r‖ ≤ s.cost * (1/8)^j := by
  have hh := inflated_item (central_frame hw hn) hw hs (by linarith [p.epsilon_pos]) hj hj' r
  simpa [inflation] using hh

theorem inflated_difference (hf : Frame w (scaled u) lam) (hw : Polystochastic w)
    (hu : UnitBlocks u) (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam)
    (hj : j ≤ n) (r : Fin j → Choice3) :
    inflation n lam * ‖itemDiff w u lam ⌊p.α*n⌋₊ j r‖ ≤ 2*s.cost * (1/8)^j := by
  have hc := s.cost_pos
  by_cases hj' : j = 0
  · subst j
    rw [itemDiff_zero,norm_zero,mul_zero]
    positivity
  have hj0 := Nat.pos_of_ne_zero hj'
  have he := mul_le_mul (inflate_mult hf.size hu hf.pos.le hf.le)
    (neutral_item hw hf.size hs hj hj0 r) (norm_nonneg _) zero_le_one
  rw [itemDiff]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (zero_le_one.trans (inflation_ge hf.le n))).trans ?_
  rw [norm_mul,mul_add,← mul_assoc (inflation n lam) ‖multiplier u lam‖]
  refine (add_le_add (inflated_item hf hw hs hl hj hj0 r) he).trans_eq ?_
  ring

end Full

end

end PerfectCovers
