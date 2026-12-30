module

public import ArrayPermanents.Coefficients.Reveal
public import NearTransversals.ScaleSums

@[expose] public section

/-! A binomial coefficient costs two powers of the small radius per active row. -/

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

def growth (d : ℕ) : ℝ := 16 * 384^(d-1) * 2^(d-1)

theorem growth_pos (d : ℕ) : 0 < growth d := by unfold growth; positivity

theorem token_product (h : SmallScale n j β) (i : Fin d) (v : Rows d n j) :
    ‖∏ a, readToken (column v a)‖ ≤
      (16^j * (384^j * (β^2)^upHalf j)^(d-1)) * payment β (univ.erase i) v := by
  rw [norm_prod,← mul_prod_erase _ (fun a => ‖readToken (column v a)‖) (mem_univ i)]
  have he := prod_le_prod₀ (s:=univ.erase i) (fun _ _ => norm_nonneg _)
    (fun a _ => read_paid h (column v a))
  refine (mul_le_mul (read_trivial h _) he (by positivity) (by positivity)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin,← mul_assoc,payment]

theorem mean_bound (hd : 0 < d) (h : SmallScale n j β) (hw : Polystochastic w) :
    ‖mean w j‖ ≤ growth d ^ j * (β^2)^(upHalf j * (d-1)) := by
  let i : Fin d := ⟨0,hd⟩
  let S := (univ : Finset (Fin d)).erase i
  have hs : S ≠ univ := by
    intro he
    have hu : i ∉ S := notMem_erase i univ
    rw [he] at hu
    exact hu (mem_univ _)
  have hc : S.card = d-1 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  let R := (16:ℝ)^j * (384^j * (β^2)^upHalf j)^(d-1)
  have hm := payment_bound h hw hs le_rfl
  rw [hc] at hm
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left hm (by unfold R; positivity : 0 ≤ R)).trans_eq ?_))
  · rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sample_nonneg hw v),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (token_product h i v) (sample_nonneg hw v)
  unfold R growth
  rw [pow_mul,mul_pow,← pow_mul (384:ℝ),Nat.mul_comm j (d-1),pow_mul]
  ring

def gain (d j : ℕ) := upHalf j * (d-1) - j

theorem growth_gain (hd : 4 ≤ d) (hj : 3 ≤ j) :
    j + (d-2) + ((j-3)/2) ≤ upHalf j * (d-1) := by
  unfold upHalf
  have hp := Nat.mul_le_mul_right (d-4) (show 2 ≤ (j+1)/2 by omega)
  rw [show (j+1)/2 * (d-1) = ((j+1)/2)*(d-4) + ((j+1)/2)*3 by
    rw [← Nat.mul_add,show d-4+3 = d-1 by omega]]
  omega

theorem term_bound (hd : 4 ≤ d) (h : SmallScale n j β) (hw : Polystochastic w)
    (hj : 3 ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    ‖(k.choose j:ℂ)*mean w j‖ ≤ (4*growth d)^j * (β^2)^gain d j := by
  have he : upHalf j * (d-1) = j + gain d j := by
    unfold gain
    have := growth_gain hd hj
    omega
  rw [norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (mean_bound (by omega) h hw)
    (Nat.cast_nonneg (k.choose j) : (0:ℝ) ≤ _)).trans ?_
  rw [he,pow_add,mul_pow]
  have hu := mul_le_mul_of_nonneg_right (h.choose hjk hk)
    (by have := growth_pos d; positivity : 0 ≤ growth d ^ j * (β^2)^gain d j)
  linarith only [hu]

end

end ArrayPermanents.Coefficients
