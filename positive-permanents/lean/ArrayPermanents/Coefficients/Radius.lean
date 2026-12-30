module

public import ArrayPermanents.Coefficients.TailTerm

@[expose] public section

/-! Choice of a central cutoff and a geometric envelope uniform in the degree. -/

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

variable {α R : ℝ}

def charge (d : ℕ) : ℝ := 2 * (4*growth d*2^(d-2))

def cutoff (d : ℕ) : ℝ := (min (1/16) (1/charge d))^2

theorem charge_one (d : ℕ) : 1 ≤ charge d := by
  have hp := one_le_pow₀ (n:=d-1) (by norm_num : (1:ℝ) ≤ 384)
  have hq := one_le_pow₀ (n:=d-1) (by norm_num : (1:ℝ) ≤ 2)
  have hr := one_le_pow₀ (n:=d-2) (by norm_num : (1:ℝ) ≤ 2)
  have hh : 1 ≤ growth d := by
    unfold growth
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hp) hq
  unfold charge
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hh) hr)

theorem cutoff_pos (d : ℕ) : 0 < cutoff d := by
  have hh : 0 < charge d := lt_of_lt_of_le zero_lt_one (charge_one d)
  unfold cutoff
  positivity

theorem radius (hn : 0 < n) (hj : 0 < j) (ha : α ≤ cutoff d) (hc : j ≤ ⌊α*n⌋₊)
    (hp : 0 < α) : ∃ β : ℝ, SmallScale n j β ∧ β ≤ 1/charge d := by
  let β := Real.sqrt ((j:ℝ)/n)
  have hβ : 0 < β := by unfold β; positivity
  have he : β^2 = (j:ℝ)/n := Real.sq_sqrt (by positivity)
  have hh : 0 < charge d := lt_of_lt_of_le zero_lt_one (charge_one d)
  have hu : β ≤ min (1/16) (1/charge d) := by
    rw [← sq_le_sq₀ hβ.le (by positivity),he]
    refine le_trans ?_ ha
    rw [div_le_iff₀ (by positivity)]
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  exact ⟨β,⟨hn,hj,hβ,hu.trans (min_le_left _ _),
    by rw [he,div_mul_cancel₀ _ (by positivity)]⟩,hu.trans (min_le_right _ _)⟩

theorem geometric_payment (hR : 1 ≤ R) (hβ : 0 ≤ β) (hb : β ≤ 1/R)
    {t : ℕ} (hj : j ≤ 4+2*t) : R^j * (β^2)^t ≤ R^4 := by
  have hr : 0 < R := by linarith
  have hh : R*β ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hr).mp hb
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hj) (by positivity : 0 ≤ (β^2)^t)).trans ?_
  rw [pow_add,pow_mul,mul_assoc,← mul_pow,← mul_pow]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) hh))

theorem geometric_term (hd : 4 ≤ d) (h : SmallScale n j β) (hb : β ≤ 1/charge d)
    (hj : 3 ≤ j) :
    (4*growth d)^j * (β^2)^gain d j ≤
      ((1:ℝ)/2)^j * charge d ^ 4 / (n:ℝ)^(d-2) := by
  have hn := h.order
  have hp := growth_pos d
  let t := gain d j - (d-2)
  have hg := growth_gain hd hj
  have ht : gain d j = d-2+t := by unfold t gain; omega
  have hi : j ≤ 4+2*t := by unfold t gain; omega
  have he : (β^2)^(d-2) = (j:ℝ)^(d-2)/(n:ℝ)^(d-2) := by
    rw [← h.square,mul_pow,mul_div_cancel_right₀ _ (by positivity)]
  have hh : (j:ℝ)^(d-2) ≤ ((2:ℝ)^(d-2))^j := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le) _
  have hx := geometric_payment (charge_one d) h.pos.le hb hi
  rw [ht,pow_add,he]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ((1:ℝ)/2)^j)) (by positivity))
  have hz : (1:ℝ)/2 * charge d = 4*growth d*2^(d-2) := by unfold charge; ring
  rw [← mul_assoc (((1:ℝ)/2)^j),← mul_pow,hz,mul_pow]
  calc
    _ ≤ (4*growth d)^j * (((2:ℝ)^(d-2))^j/(n:ℝ)^(d-2) * (β^2)^t) := by rw [← mul_pow (4:ℝ)]; gcongr
    _ = _ := by ring

theorem envelope (k : ℕ) : ∑ j ∈ range (k+1), ((1:ℝ)/2)^j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
  have hh : (0:ℝ) ≤ ((1:ℝ)/2)^(k+1) := by positivity
  rw [div_le_iff_of_neg (by norm_num : (1:ℝ)/2 - 1 < 0)]
  linarith

end

end ArrayPermanents.Coefficients
