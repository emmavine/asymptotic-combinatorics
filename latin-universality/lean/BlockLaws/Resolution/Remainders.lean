module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.Dimension

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

namespace Large

variable (h : Large D n L K C T a)
include h

theorem power14 : 0 ≤ scale n ^ 14 := pow_nonneg (scale_pos h.widths.hn).le _

theorem shrink {d : ℝ} (hd : d ≤ Real.exp (-(a * scale n ^ 14))) : d ≤ unitErr n := by
  apply hd.trans
  rw [Real.exp_neg,unitErr,one_div]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (pow_pos (scale_pos h.widths.hn) _) (h.power (by decide))

theorem low_bad : bad n ≤ unitErr n := by
  apply h.shrink
  unfold bad
  rw [square_cut, Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith [h.mild]) h.power14)

theorem discard {d : ℕ} (hd : (d:ℝ) ≤ limit D n) :
    (2:ℝ)^d * Real.exp (-(cut n^2) / 4) ≤ unitErr n := by
  apply h.shrink
  apply le_trans (mul_le_mul_of_nonneg_right (h.power_two hd) (Real.exp_pos _).le)
  rw [square_cut,room,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h.mild h.power14,h.power14]

theorem outside {ι : Type} [Fintype ι] (hc : 4 * a ≤ c)
    (hd : (Fintype.card ι:ℝ) ≤ limit D n) :
    outer n c * cost ι (entry n K) ≤ unitErr n := by
  apply h.shrink
  have he := h.cube_cost hd
  refine le_trans (mul_le_mul_of_nonneg_left he (outer_nonneg n c)) ?_
  unfold outer
  have hf := h.integer (by norm_num) h.four
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le) (room_pos n a).le)
  rw [room,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc h.power14,mul_nonneg h.pos.le h.power14]

theorem lost_small {ι : Type} [Fintype ι] (hd : (Fintype.card ι:ℝ) ≤ limit D n) :
    bad n * (Real.exp (cut n ^ 2 / 2) * cost ι (entry n K)) ≤ unitErr n := by
  apply h.shrink
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.cube_cost hd)
    (Real.exp_pos _).le) (bad_nonneg n))
  rw [bad,room,square_cut,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h.mild h.power14,h.power14]

theorem finish {ι : Type} [Fintype ι] (hc : 4 * a ≤ c)
    (hd : (Fintype.card ι:ℝ) ≤ limit D n) :
    debit ι n K C T c + unitErr n ≤ allowance n K C T := by
  unfold debit
  apply le_trans (add_le_add_left (add_le_add
    (add_le_add (add_le_add le_rfl h.low_bad) (h.discard hd)) (h.outside hc hd)) _)
  rw [formula_small h.widths.hn]
  unfold unitErr allowance factor
  exact le_of_eq (by ring)

end Large

end
end BlockLaws.Resolution
