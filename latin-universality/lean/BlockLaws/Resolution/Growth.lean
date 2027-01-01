module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.Widths
public import BlockLaws.Resolution.Terminal

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

def room (n : ℕ) (a : ℝ) := Real.exp (a * scale n ^ 14)

/-- One extra power of the scale covers all logarithms of polynomial bases. -/
structure Large (D n : ℕ) (L K C T a : ℝ) : Prop where
  widths : Widths n K C T
  pos : 0 < a
  mild : a ≤ 1 / 16
  grow : 500 * ((D:ℝ) + 1) ≤ a * scale n
  pi : 2 * Real.pi ≤ scale n
  dim : (D : ℝ) + 2 ≤ scale n
  lim : 2 * L + 1 ≤ scale n
  K_le : K ≤ scale n
  C_le : C ≤ scale n
  four : 4 ≤ scale n

theorem room_pos (n : ℕ) (a : ℝ) : 0 < room n a := Real.exp_pos _

namespace Large

variable (h : Large D n L K C T a)
include h

theorem bound {x : ℝ} {d : ℕ}
    (hx : 0 ≤ x) (hb : x ≤ scale n ^ 500)
    (hd : (d:ℝ) ≤ ((D:ℝ) + 1) * scale n ^ 12) : x ^ d ≤ room n a := by
  have hp := scale_pos h.widths.hn
  have hs : scale n ≤ Real.exp (scale n) := by linarith [Real.add_one_le_exp (scale n)]
  calc
    _ ≤ (Real.exp (scale n) ^ 500) ^ d :=
      pow_le_pow_left₀ hx (hb.trans (pow_le_pow_left₀ hp.le hs _)) _
    _ = Real.exp ((d:ℝ) * (500 * scale n)) := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; norm_num
    _ ≤ room n a := by
      unfold room
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ((D:ℝ)+1) * scale n ^ 12 * (500 * scale n) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
        _ = 500 * ((D:ℝ)+1) * scale n ^ 13 := by ring
        _ ≤ a * scale n * scale n ^ 13 := mul_le_mul_of_nonneg_right h.grow (by positivity)
        _ = _ := by ring

theorem once {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ scale n ^ 500) : x ≤ room n a := by
  simpa only [pow_one] using h.bound (d:=1) hx hb
    (by push_cast; exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (scale_ge h.widths.hn)))

theorem power {m : ℕ} (hm : m ≤ 500) : scale n ^ m ≤ room n a :=
  h.once (pow_nonneg (scale_pos h.widths.hn).le _) (power_le h.widths.hn hm)

theorem integer {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ scale n) : x ≤ room n a :=
  h.once hx (hb.trans (power_lower h.widths.hn (by decide)))

theorem basic (m : ℕ) (hm : m ≤ 2) :
    (m:ℝ) ≤ ((D:ℝ)+1) * scale n ^ 12 := by
  have ha := h.four
  have he := power_lower h.widths.hn (show 1 ≤ 12 by decide)
  have he' : (m:ℝ) ≤ 2 := by exact_mod_cast hm
  exact le_trans (by linarith : (m:ℝ) ≤ scale n ^ 12)
    (le_mul_of_one_le_left (by linarith) (by simp))

end Large

end
end BlockLaws.Resolution
