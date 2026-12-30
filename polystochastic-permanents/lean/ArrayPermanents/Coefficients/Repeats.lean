module

public import ArrayPermanents.Coefficients.CentralWords

@[expose] public section

/-! The parity gain converts singleton letters into a price for repeated letters. -/

namespace ArrayPermanents.Coefficients

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Multi
open NearTransversals (letter axial reading read_retained unordered unordered_card ordering_sum)

variable {d n j k l : ℕ} {w : Weights d n}

open NearTransversals (SmallScale)
open NearTransversals.Moments (upHalf)
open NearTransversals.Words (hist hist_length hist_present singles mem_singles
  present mem_present sum_present parity_bound)

variable {β : ℝ} {M : ℕ}

def repeats (f : Fin j → Fin n) : ℕ := j - (univ.image f).card

theorem repetitions (f : Fin j → Fin n) :
    upHalf j ≤ upHalf (singles (hist univ f)).card + repeats f := by
  let h := hist univ f
  have he : ∑ x ∈ present h, h x = j := by
    rw [sum_present,hist_length,card_univ,Fintype.card_fin]
  have hs : (present h).filter (fun x => h x = 1) = singles h := by
    ext x
    simp only [mem_filter,mem_present,mem_singles]
    omega
  have hh : ∑ _x ∈ present h, 2 ≤ ∑ x ∈ present h, (h x + if h x = 1 then 1 else 0) := by
    refine sum_le_sum fun x hx => ?_
    have := mem_present.mp hx
    split <;> omega
  rw [sum_add_distrib,he,← sum_filter,hs,sum_const,sum_const] at hh
  simp only [smul_eq_mul,mul_one] at hh
  change upHalf j ≤ upHalf (singles h).card + (j - (univ.image f).card)
  have hc : present h = univ.image f := hist_present _ _
  rw [← hc]
  unfold upHalf
  omega

theorem repeated_power {s t : ℕ} (h : SmallScale n j β) (hs : upHalf j ≤ s + t) :
    (24*β^2)^s ≤ 24^j * (β^2)^upHalf j * (1/β^2)^t := by
  have hp := h.pos
  have hβ : 0 < β^2 := by positivity
  have hu : upHalf j ≤ j := by unfold upHalf; omega
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have he : (β^2)^t ≤ (24*β^2)^t := by gcongr; nlinarith
  calc
    _ ≤ (24*β^2)^s * (24*β^2)^t := by gcongr
    _ = (24*β^2)^(s+t) := (pow_add _ _ _).symm
    _ ≤ (24*β^2)^upHalf j := pow_le_pow_of_le_one (by positivity) h.pay hs
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hu) (by positivity)

theorem read_bound (h : SmallScale n j β) (f : Fin j → Fin n) :
    ‖readToken f‖ ≤ (24*β^2)^upHalf (singles (hist univ f)).card * 16^j := by
  have hj : j ≤ n := by have := h.cube; omega
  rw [readToken_eq h.order hj]
  simpa only [hist_length,card_univ,Fintype.card_fin] using
    parity_bound (d:=hist univ f) h (by rw [hist_length,card_univ,Fintype.card_fin]; omega)

theorem read_trivial (h : SmallScale n j β) (f : Fin j → Fin n) :
    ‖readToken f‖ ≤ 16^j :=
  (read_bound h f).trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by positivity) h.pay))

theorem read_paid (h : SmallScale n j β) (f : Fin j → Fin n) :
    ‖readToken f‖ ≤ 384^j * (β^2)^upHalf j * (1/β^2)^repeats f := by
  refine (read_bound h f).trans ((mul_le_mul_of_nonneg_right
    (repeated_power h (repetitions f)) (by positivity : 0 ≤ (16:ℝ)^j)).trans_eq ?_)
  rw [show (384:ℝ) = 24*16 by norm_num,mul_pow]
  ring

end

end ArrayPermanents.Coefficients
