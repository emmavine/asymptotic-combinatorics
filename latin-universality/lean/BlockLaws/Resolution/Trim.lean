module

public import BlockLaws.Model.Scale
public import BlockLaws.Resolution.Setting
public import BlockLaws.Resolution.Dimension
public import BlockLaws.Exposure.Conclusion

@[expose] public section

namespace BlockLaws.Resolution

open Finset

variable {n D i j k : ℕ}

noncomputable section


open Gaussian Model Transform

variable {s : Sizes i} {t : Sizes j} {u : Sizes k} {A : Array3 n D} {l : Mark D}
variable {L δ ρ C K T c a : ℝ}

/-- The good slices are estimated before conditioning. -/
def Concentrated (L C : ℝ) : Prop :=
  ∀ {n D i j : ℕ} (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ) (H : ℝ),
    0 < n → IsLaw p → IsLaw q → Bounded A L → 1 ≤ H →
      avg (iid p) (fun X => mass (iid q) (fun Y => ¬ Good A p q H C X Y)) ≤
      C * ((n:ℝ)+1)^2 * 2^(D*i*j) * ((D:ℝ)*i*j+1)^2 * Real.exp (-(12*H^2))

theorem uniform_concentration (hL : 1 ≤ L) : ∃ C : ℝ, 1 ≤ C ∧ Concentrated L C :=
  Exposure.concentration L hL

namespace Large

variable (h : Large D n L K C T a)
include h

theorem poly_square {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ scale n ^ 500) :
    x ^ 2 ≤ room n a := h.bound hx hb (h.basic 2 le_rfl)

theorem trimmed (hC : Concentrated L C) (hs : Valid n s) (ht : Valid n t)
    (hb : Bounded A L) : lost A s t (cut n) C ≤ bad n := by
  have hn := h.widths.hn
  have hp := scale_pos hn
  have hc := h.widths.hc
  have he := hC A (prob n s) (prob n t) (cut n) hn (hs.law hn) (ht.law hn) hb h.widths.hH
  have h₁ := h.sizes_price hs
  have h₂ := h.sizes_price ht
  have h₃ := h.integer (zero_le_one.trans hc) h.C_le
  have h₄ : ((n:ℝ)+1)^2 ≤ room n a := by
    refine h.poly_square (by positivity) ?_
    rw [← scale_full n]
    calc
      _ ≤ 2 * scale n ^ 160 := by linarith [one_le_pow₀ (n:=160) (scale_ge hn)]
      _ ≤ scale n * scale n ^ 160 := by gcongr; linarith [h.four]
      _ = scale n ^ 161 := by ring
      _ ≤ _ := power_le hn (by decide)
  have h₅ : (2:ℝ)^(D*i*j) ≤ room n a :=
    h.power_two (by push_cast; exact pair_bound hn hs ht)
  have h₆ : ((D:ℝ)*i*j+1)^2 ≤ room n a :=
    h.poly_square (by positivity) (((add_le_add_left (pair_bound hn hs ht (D:=D)) 1).trans
      h.limit_le).trans (power_le hn (by decide)))
  have ht₁ := price_pos n i
  have ht₂ := price_pos n j
  have ha := room_pos n a
  refine (lost_le hn hs ht A (cut n) C).trans
    ((mul_le_mul_of_nonneg_left he (mul_nonneg ht₁.le ht₂.le)).trans ?_)
  calc
    _ ≤ room n a * room n a * (room n a * room n a * room n a * room n a *
        Real.exp (-(12 * cut n ^ 2))) := by gcongr
    _ ≤ bad n := by
      unfold bad room
      simp only [square_cut,← Real.exp_add,Real.exp_le_exp]
      have h14 := pow_nonneg hp.le 14
      linarith only [mul_le_mul_of_nonneg_right h.mild h14,h14]

end Large

end
end BlockLaws.Resolution
