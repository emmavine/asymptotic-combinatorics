module

public import OneFactorizations.Entropy.Counting
public import OneFactorizations.Entropy.Asymptotics

@[expose] public section

/-!
# The evaluation of the product `P_d`
-/

namespace OneFactorizations.Entropy

open Finset Filter OneFactorizations
open scoped Classical Topology Nat

noncomputable section

/-- `a_j = d/j - 1`. -/
def aj (n j : ℕ) : ℝ := (2 * (n : ℝ) - 1) / j - 1

/-- The model for `log z_j` in the dense half. -/
def tj (n j : ℕ) : ℝ :=
  Real.log (matchings (2 * n)).card + n * (Real.log j - Real.log (2 * n - 1)) + aj n j / 4 +
    (5 * aj n j + aj n j ^ 2) / (24 * n)

/-- The error of the model. -/
def ej (n j : ℕ) : ℝ := Real.log (zbar (2 * n) j) - tj n j

def Eterm (n : ℕ) : ℝ := 2 * ∑ j ∈ Icc n (2 * n - 1), ej n j - ej n n

theorem tendsto_Eterm (hD : DenseExpansion) : Tendsto Eterm atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hD (ε / 4) (by positivity), eventually_ge_atTop 1] with n h hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : ∀ j ∈ Icc n (2 * n - 1), |ej n j| ≤ ε / 4 / (2 * n) := by
    intro j hj
    rw [mem_Icc] at hj
    have h1 := h j hj.1 hj.2
    have hcast : ((dg n : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      unfold dg; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hN : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hd0 : (0 : ℝ) < 2 * n - 1 := by linarith
    have hA : (0 : ℝ) < (matchings (2 * n)).card := by exact_mod_cast card_matchings_pos hn
    have hp : pdens n j = j / (2 * n - 1) := by unfold pdens; rw [hcast]
    have hp0 : (0 : ℝ) < pdens n j := by rw [hp]; positivity
    have ha : (1 - pdens n j) / pdens n j = aj n j := by
      rw [hp]; unfold aj
      have := hj0.ne'
      have := hd0.ne'
      field_simp
    dsimp only at h1
    rw [ha, hN, Real.log_mul hA.ne' (pow_ne_zero _ hp0.ne'), Real.log_pow, hp,
      Real.log_div hj0.ne' hd0.ne'] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold ej tj
    congr 2
    ring
  have hsum : |∑ j ∈ Icc n (2 * n - 1), ej n j| ≤ ε / 8 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans (le_of_eq ?_))
    rw [sum_const, card_Icc_half hn, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hone : |ej n n| ≤ ε / 8 := by
    refine (hb n (mem_Icc.2 ⟨le_rfl, by omega⟩)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq, sub_zero]
  unfold Eterm
  have := abs_sub (2 * ∑ j ∈ Icc n (2 * n - 1), ej n j) (ej n n)
  rw [abs_mul, abs_two] at this
  linarith

/-! ## Enumeration of the middle degree -/

def xn (n : ℕ) : ℝ := n / (2 * n - 1)

/-- The logarithmic error of the enumeration formula at degree `n` on `2n` vertices. -/
def dlt (n : ℕ) : ℝ :=
  Real.log ((regs (2 * n) n).card /
    (Real.sqrt 2 * (xn n ^ xn n * (1 - xn n) ^ (1 - xn n)) ^ ((2 * n).choose 2) *
      ((2 * n - 1).choose n : ℝ) ^ (2 * n))) - 1 / 4

/-! ## The main terms -/

def Bterm (n : ℕ) : ℝ :=
  -((n : ℝ) ^ 2 - n) * Real.log (1 - 1 / n)
    + (2 * (n : ℝ) ^ 2 - n) * Real.log (1 - 1 / (2 * n)) + 1 / 4

def C1term (n : ℕ) : ℝ :=
  (2 * ((2 * (n : ℝ) - 1) * Hs n - n) - aj n n) / 4 - ((n : ℝ) - 1 / 2) * Real.log 2 + n / 2

def C2term (n : ℕ) : ℝ :=
  (2 * ((2 * (n : ℝ) - 1) ^ 2 * Qs n + 3 * (2 * n - 1) * Hs n - 4 * n)
      - (5 * aj n n + aj n n ^ 2)) / (24 * n) - (Real.log 2 / 2 - 1 / 6)

theorem tendsto_ratio : Tendsto (fun n : ℕ => (2 * (n : ℝ) - 1) / n) atTop (𝓝 2) := by
  have h := (tendsto_nat_div_two 1).const_sub 2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_hdiff : Tendsto (fun n : ℕ => Hs n - Real.log 2) atTop (𝓝 0) := by
  have h := tendsto_Hs.mul (tendsto_nat_div_two 1)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_C1term : Tendsto C1term atTop (𝓝 0) := by
  have h := ((tendsto_Hs.sub (tendsto_hdiff.div_const 2)).sub_const (1 / 4)).add
    (tendsto_nat_div_two (1 / 4))
  rw [show (1 / 4 : ℝ) - 0 / 2 - 1 / 4 + 0 = 0 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  unfold C1term aj
  field_simp
  ring

theorem tendsto_C2term : Tendsto C2term atTop (𝓝 0) := by
  have hH : Tendsto Hs atTop (𝓝 (Real.log 2)) := by
    have h := tendsto_hdiff.add_const (Real.log 2)
    simpa using h
  have ha : Tendsto (fun n : ℕ => aj n n) atTop (𝓝 1) := by
    have h := tendsto_ratio.sub_const 1
    rwa [show (2 : ℝ) - 1 = 1 by norm_num] at h
  have hs : Tendsto (fun n : ℕ => (5 * aj n n + aj n n ^ 2) * ((1 / 24) / (n : ℝ)))
      atTop (𝓝 0) := by
    have h := ((ha.const_mul 5).add (ha.pow 2)).mul (tendsto_nat_div_two (1 / 24))
    rwa [mul_zero] at h
  have h := (((((tendsto_ratio.pow 2).mul tendsto_Qs).div_const 12).add
    ((tendsto_ratio.mul hH).div_const 4)).sub_const (1 / 3)).sub hs
  have h' := h.sub_const (Real.log 2 / 2 - 1 / 6)
  rw [show (2 : ℝ) ^ 2 * (1 / 2) / 12 + 2 * Real.log 2 / 4 - 1 / 3 - 0 - (Real.log 2 / 2 - 1 / 6)
    = 0 by ring] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  unfold C2term
  field_simp
  ring

/-! ## Exact identities -/

theorem log_factorial_eq_sum (m : ℕ) :
    Real.log m.factorial = ∑ j ∈ Ico 1 (m + 1), Real.log j := by
  rw [← Finset.prod_Ico_id_eq_factorial, Nat.cast_prod, Real.log_prod]
  intro x hx
  rw [mem_Ico] at hx
  exact_mod_cast (show x ≠ 0 by omega)

theorem sum_log_Icc {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Icc n (2 * n - 1), Real.log j =
      Real.log (2 * n - 1).factorial - Real.log (n - 1).factorial := by
  have h : Icc n (2 * n - 1) = Ico n (2 * n - 1 + 1) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [log_factorial_eq_sum, log_factorial_eq_sum, h, show n - 1 + 1 = n by omega,
    ← sum_Ico_consecutive (fun j : ℕ => Real.log j) hn (show n ≤ 2 * n - 1 + 1 by omega)]
  ring

theorem sum_tj {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Icc n (2 * n - 1), tj n j =
      n * Real.log (matchings (2 * n)).card
      + n * (Real.log (2 * n - 1).factorial - Real.log (n - 1).factorial
          - n * Real.log (2 * n - 1))
      + ((2 * (n : ℝ) - 1) * Hs n - n) / 4
      + ((2 * (n : ℝ) - 1) ^ 2 * Qs n + 3 * (2 * n - 1) * Hs n - 4 * n) / (24 * n) := by
  have hc := card_Icc_half hn
  have ha : ∑ j ∈ Icc n (2 * n - 1), aj n j = (2 * (n : ℝ) - 1) * Hs n - n := by
    unfold aj Hs
    rw [sum_sub_distrib, sum_const, hc, mul_sum]
    simp only [mul_one_div, nsmul_eq_mul, mul_one]
  have hq : ∑ j ∈ Icc n (2 * n - 1), (5 * aj n j + aj n j ^ 2) =
      (2 * (n : ℝ) - 1) ^ 2 * Qs n + 3 * (2 * n - 1) * Hs n - 4 * n := by
    have e : ∀ j ∈ Icc n (2 * n - 1), 5 * aj n j + aj n j ^ 2 =
        (2 * (n : ℝ) - 1) ^ 2 * (1 / (j : ℝ) ^ 2) + 3 * (2 * n - 1) * (1 / (j : ℝ)) - 4 := by
      intro j hj
      have : (j : ℝ) ≠ 0 := by
        have := (mem_Icc.1 hj).1
        exact_mod_cast (show j ≠ 0 by omega)
      unfold aj
      field_simp
      ring
    rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, hc,
      nsmul_eq_mul]
    unfold Qs Hs
    ring
  have hl : ∑ j ∈ Icc n (2 * n - 1), (n : ℝ) * (Real.log j - Real.log (2 * n - 1)) =
      n * (Real.log (2 * n - 1).factorial - Real.log (n - 1).factorial
          - n * Real.log (2 * n - 1)) := by
    rw [← mul_sum, sum_sub_distrib, sum_log_Icc hn, sum_const, hc, nsmul_eq_mul]
  unfold tj
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, hc, nsmul_eq_mul, hl,
    ← sum_div, ← sum_div, ha, hq]

theorem log_ratio {n : ℕ} (hn : 4 ≤ n) :
    Real.log (Pz (2 * n) (dg n) / mainTerm n) =
      (stirR n - stirR (2 * n)) + Bterm n + C1term n + C2term n - dlt n + Eterm n := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < 2 * n - 1 := by linarith
  have hd1 : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hN : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  have hfac : ∀ m : ℕ, (0 : ℝ) < m.factorial := fun m => by exact_mod_cast Nat.factorial_pos m
  have l2 : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n :=
    Real.log_mul two_ne_zero (by positivity)
  have ld : Real.log (2 * (n : ℝ) - 1) = Real.log 2 + Real.log n + Real.log (1 - 1 / (2 * n)) := by
    have h1 : (0 : ℝ) < 1 - 1 / (2 * n) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    rw [← l2, ← Real.log_mul (by positivity) h1.ne']
    congr 1
    field_simp
  have lm : Real.log ((n : ℝ) - 1) = Real.log n + Real.log (1 - 1 / n) := by
    have h1 : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    rw [← Real.log_mul (by positivity) h1.ne']
    congr 1
    field_simp
  -- factorials
  have f2 : Real.log (2 * n).factorial =
      stirR (2 * n) + (2 * n * Real.log (2 * n) - 2 * n
        + Real.log (2 * Real.pi * (2 * n)) / 2) := by
    unfold stirR; rw [hN]; ring
  have f1 : Real.log n.factorial =
      stirR n + (n * Real.log n - n + Real.log (2 * Real.pi * n) / 2) := by
    unfold stirR; ring
  have fd : Real.log (2 * n - 1).factorial = Real.log (2 * n).factorial - Real.log (2 * n) := by
    have e : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    rw [e, Nat.cast_mul, hN, Real.log_mul (by positivity) (hfac _).ne']
    ring
  have fm : Real.log (n - 1).factorial = Real.log n.factorial - Real.log n := by
    have e : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    rw [e, Nat.cast_mul, Real.log_mul (by positivity) (hfac _).ne']
    ring
  have fA : Real.log (matchings (2 * n)).card =
      Real.log (2 * n).factorial - n * Real.log 2 - Real.log n.factorial := by
    have hA : (0 : ℝ) < (matchings (2 * n)).card := by exact_mod_cast card_matchings_pos hn0
    rw [← card_matchings_mul hn0]
    push_cast
    rw [Real.log_mul hA.ne' (mul_ne_zero (pow_ne_zero _ two_ne_zero) (hfac _).ne'),
      Real.log_mul (pow_ne_zero _ two_ne_zero) (hfac _).ne', Real.log_pow]
    ring
  have l2pi : Real.log (2 * Real.pi * (2 * n)) =
      Real.log (2 * Real.pi) + Real.log 2 + Real.log n := by
    rw [Real.log_mul (by positivity) (by positivity), l2]; ring
  have l1pi : Real.log (2 * Real.pi * n) = Real.log (2 * Real.pi) + Real.log n :=
    Real.log_mul (by positivity) (by positivity)
  -- the main term
  have hmain : Real.log (mainTerm n) =
      (n - 1) * Real.log 2 + (n / 2 - 2 / 3)
      + n * (2 * Real.log (2 * n - 1).factorial - (2 * n - 1) * Real.log (2 * n - 1)) := by
    unfold mainTerm
    have h1 : (((2 * n - 1).factorial : ℝ) ^ 2 / ((2 * n - 1 : ℕ) : ℝ) ^ (2 * n - 1)) ≠ 0 := by
      rw [hd1]
      exact div_ne_zero (pow_ne_zero _ (hfac _).ne') (pow_ne_zero _ hd.ne')
    rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ two_ne_zero) (Real.exp_ne_zero _))
      (pow_ne_zero _ h1), Real.log_mul (pow_ne_zero _ two_ne_zero) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_pow, Real.log_pow, Real.log_div, Real.log_pow, Real.log_pow,
      hd1, Nat.cast_sub hn1]
    · push_cast; ring
    · exact pow_ne_zero _ (hfac _).ne'
    · rw [hd1]; exact pow_ne_zero _ hd.ne'
  -- the enumeration
  have hx0 : 0 < xn n := div_pos (by positivity) hd
  have hx1 : 1 - xn n = (n - 1) / (2 * n - 1) := by
    unfold xn
    rw [one_sub_div hd.ne']
    congr 1
    ring
  have hx2 : 0 < 1 - xn n := by rw [hx1]; exact div_pos (by linarith) hd
  have lx : Real.log (xn n) = Real.log n - Real.log (2 * n - 1) :=
    Real.log_div (by positivity) hd.ne'
  have lx' : Real.log (1 - xn n) = Real.log (n - 1) - Real.log (2 * n - 1) := by
    rw [hx1]; exact Real.log_div (by intro h; linarith) hd.ne'
  have hM : (regs (2 * n) (n - 1)).card = (regs (2 * n) n).card := by
    rw [card_regs_compl (by omega : n - 1 ≤ 2 * n - 1)]
    congr 2
    omega
  have hMpos : (0 : ℝ) < (regs (2 * n) n).card := by
    exact_mod_cast card_regs_pos hn0 (by omega : n ≤ 2 * n - 1)
  have hch : (0 : ℝ) < ((2 * n - 1).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n - 1)
  have lch : Real.log ((2 * n - 1).choose n : ℝ) =
      Real.log (2 * n - 1).factorial - Real.log n.factorial - Real.log (n - 1).factorial := by
    rw [Nat.cast_choose ℝ (by omega : n ≤ 2 * n - 1),
      show 2 * n - 1 - n = n - 1 by omega,
      Real.log_div (hfac _).ne' (mul_ne_zero (hfac _).ne' (hfac _).ne'),
      Real.log_mul (hfac _).ne' (hfac _).ne']
    ring
  have hch2 : (((2 * n).choose 2 : ℕ) : ℝ) = n * (2 * n - 1) := by
    rw [Nat.cast_choose_two, hN]; ring
  have hM' : Real.log (regs (2 * n) (n - 1)).card =
      dlt n + 1 / 4 + Real.log 2 / 2
      + n * (2 * n - 1) * (xn n * Real.log (xn n) + (1 - xn n) * Real.log (1 - xn n))
      + 2 * n * Real.log ((2 * n - 1).choose n : ℝ) := by
    have hp1 : 0 < xn n ^ xn n := Real.rpow_pos_of_pos hx0 _
    have hp2 : 0 < (1 - xn n) ^ (1 - xn n) := Real.rpow_pos_of_pos hx2 _
    have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hP := pow_pos (mul_pos hp1 hp2) ((2 * n).choose 2)
    have hC := pow_pos hch (2 * n)
    rw [hM]
    unfold dlt
    rw [Real.log_div hMpos.ne' (mul_pos (mul_pos hs hP) hC).ne',
      Real.log_mul (mul_pos hs hP).ne' hC.ne', Real.log_mul hs.ne' hP.ne',
      Real.log_pow, Real.log_pow, Real.log_mul hp1.ne' hp2.ne', Real.log_rpow hx0,
      Real.log_rpow hx2, Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2), hch2, hN]
    ring
  -- assembly
  have hsum : ∑ j ∈ Icc n (2 * n - 1), Real.log (zbar (2 * n) j) =
      (∑ j ∈ Icc n (2 * n - 1), tj n j) + ∑ j ∈ Icc n (2 * n - 1), ej n j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold ej; ring
  have hzn : Real.log (zbar (2 * n) n) = tj n n + ej n n := by unfold ej; ring
  have hP : Real.log (Pz (2 * n) (dg n) / mainTerm n) =
      Real.log (Pz (2 * n) (dg n)) - Real.log (mainTerm n) :=
    Real.log_div (Pz_pos hn0 le_rfl).ne' (mainTerm_pos hn0).ne'
  rw [hP, show dg n = 2 * n - 1 from rfl, log_Pz hn0, hsum, hzn, sum_tj hn1, hmain, hM']
  have hxn : xn n * (2 * n - 1) = n := div_mul_cancel₀ _ hd.ne'
  have hent : n * (2 * n - 1) * (xn n * Real.log (xn n) + (1 - xn n) * Real.log (1 - xn n))
      = (n : ℝ) ^ 2 * Real.log (xn n) + n * (n - 1) * Real.log (1 - xn n) := by
    linear_combination (n : ℝ) * (Real.log (xn n) - Real.log (1 - xn n)) * hxn
  rw [hent, lx, lx', lch]
  unfold tj Eterm Bterm C1term C2term
  rw [fA, fd, fm, f2, f1, l2pi, l1pi, l2, ld, lm]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end

end OneFactorizations.Entropy
