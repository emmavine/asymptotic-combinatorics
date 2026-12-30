module

public import SteinerMatchings.Rows.Principal
public import SteinerMatchings.Scalar
public import NearTransversals.Compression

@[expose] public section

/-! Amplitude defect and the cost of the forbidden points. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows

namespace Budget

variable {d n r R N k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {β H τ : ℝ}

theorem sq_le (h : Matrices.Data w v) (i : Fin n) :
    amplitude v i ^ 2 ≤ 1 + 4*(1-value w v) := by
  have hc := Saturation.peak_amplitude (by have := h.dim; omega) h.order h.bal h.peak i
  have he := pow_le_pow_left₀ (mul_nonneg h.pos.le (Saturation.amplitude_nonneg _ _)) hc 2
  rw [mul_pow,one_pow] at he
  have hp : 1/2 ≤ value w v ^ 2 := by nlinarith [h.peak.high]
  refine (mul_le_mul_iff_right₀ (pow_pos h.pos 2)).mp (he.trans ?_)
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hp),sq_nonneg (1-value w v)]

theorem defect_sum (h : Matrices.Data w v) :
    ∑ i, Words.defect (Directions.scaled v i) ≤ 8*n*(1-value w v) := by
  have he (i : Fin n) : Words.defect (Directions.scaled v i) ≤
      (8*(1-value w v)+1) - amplitude v i ^ 2 := by
    change |amplitude v i ^ 2 - 1| ≤ _
    rw [abs_le]
    constructor <;> linarith [h.le,sq_le h i]
  refine (sum_le_sum (s := univ) (fun x _ => he x)).trans_eq ?_
  rw [sum_sub_distrib,Saturation.sum_amplitude_sq h.unit,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem dev_sum (h : Matrices.Data w v) (hD : D.card ≤ R) :
    ∑ i, Sectors.deviation D v i ≤ 8*n*(1-value w v) + R := by
  unfold Sectors.deviation
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    nsmul_eq_mul,mul_one]
  exact add_le_add (defect_sum h) (by exact_mod_cast hD)

theorem dev_nonneg (D : Finset (Fin n)) (v : Vec (Fin n)) (i : Fin n) :
    0 ≤ Sectors.deviation D v i := by
  unfold Sectors.deviation Words.defect
  split <;> positivity

theorem dev_le (h : Matrices.Data w v) (D : Finset (Fin n)) (i : Fin n) :
    Sectors.deviation D v i ≤ 4 := by
  have hh := Words.defect_le (show ‖Directions.scaled v i‖ ≤ 2 from h.amp _)
  unfold Sectors.deviation
  split <;> linarith

theorem positive_scale (hd : 4 ≤ d) (hn : 0 < n) (hN : 0 < N) :
    0 < Scalar.scale d R n N := by
  unfold Scalar.scale
  have : 0 < d := by omega
  positivity

theorem scale_eq (hn : 0 < n) :
    Scalar.scale d R n N ^ 2 * n = (((d+R)*N:ℕ):ℝ) := by
  rw [Scalar.scale,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity),Nat.cast_mul]

theorem allowance {a : ℝ} {m : ℕ} (hd : 4 ≤ d) (hβ : 0 < β)
    (b : Scalar.Ready d H β τ) (hp : 1 ≤ a) (ha : a ≤ H) (hm : m = 1 → a = 1) :
    Exposure.Allow β H a m := by
  refine ⟨hβ,hp,ha,?_,hm⟩
  have hh : (4:ℝ) ≤ d := by exact_mod_cast hd
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ H^6 * β)
    (by linarith : 1 ≤ 128*(d:ℝ))).trans b.pay

end Budget

end

end SteinerMatchings
