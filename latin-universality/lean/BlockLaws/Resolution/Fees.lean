module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.Dimension
public import BlockLaws.Resolution.Remainders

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

theorem late {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1) :
    tailTerm n ρ ≤ 3 * Real.exp (-(ρ ^ 2 / 2 * scale n ^ 14)) := by
  have ha : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hr
  have hi : bad n ≤ Real.exp (-(ρ ^ 2 / 2 * scale n ^ 14)) := by
    rw [bad, square_cut,Real.exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) h.power14)
  unfold tailTerm
  rw [mul_pow,square_cut,
    show -(ρ^2 * scale n ^ 14) / 2 = -(ρ^2 / 2 * scale n ^ 14) by ring]
  linarith

theorem fees (hL : 1 ≤ L) (hc : 4 * a ≤ c) (hρ : 0 < ρ) (hr : ρ ≤ 1) (ha : 16 * a ≤ ρ ^ 2)
    (hs : Valid n s) (ht : Valid n t) (hu : Valid n u) :
    Fees D i j k n L K C T c ρ := by
  have hn := h.widths.hn
  have hd := sizes_bound (D:=D) hn hs ht hu
  have hk : (Fintype.card (Fin k):ℝ) ≤ limit D n := by
    rw [Fintype.card_fin]
    exact (hu.dim hn).trans ((power_le hn (show 4 ≤ 12 by decide)).trans (limit_ge hn D))
  refine ⟨h.finish hc hd, (le_add_of_nonneg_right (unitErr_pos hn).le).trans (h.finish hc hk),
    h.lost_small hd,?_⟩
  have hp := price_pos n k
  have ht' : 0 ≤ tailTerm n ρ := add_nonneg (by positivity) (bad_nonneg n)
  have he := mul_le_mul (h.sizes_price hu) (h.late hρ hr) ht' (room_pos n a).le
  apply le_trans (mul_le_mul (h.support_cost hL hs ht hu) he
    (mul_nonneg hp.le ht') (room_pos n a).le)
  rw [← mul_assoc, mul_left_comm _ (3:ℝ),room,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ha h.power14,mul_nonneg h.pos.le h.power14]

end Large

end
end BlockLaws.Resolution
