module

public import SteinerMatchings.Saturation.Samples
public import SteinerMatchings.Saturation.Repeats

@[expose] public section

/-! The first-order deficit of a peak controls its weighted phase error. -/

namespace SteinerMatchings.Saturation

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Laws Directions
open scoped Real

variable {d n k r : ℕ} {w : Table d n} {v : Vec (Fin n)} {ε : ℝ}
variable {E : System n} {η γ δ : ℝ}

open Signs

theorem pairCount_nonneg (d : ℕ) : 0 ≤ pairCount d := Nat.cast_nonneg _

theorem distinctPart_nonneg (d n : ℕ) : 0 ≤ distinctPart d n := by
  unfold distinctPart
  positivity

theorem decomposition_point (hn : d ≤ n) (E : System n) (x : Word d n) :
    Laws.density (completion d E) x =
      distinctPart d n * Laws.genuine d E x + repeated x / (n : ℝ)^d := by
  have hp : (n.descFactorial d : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  unfold Laws.density distinctPart Laws.genuine repeated
  split_ifs with hi
  · rw [zero_div, add_zero, div_mul_div_comm, mul_comm ((n : ℝ)^d), mul_div_mul_left _ _ hp]
  · rw [completion, if_neg hi, mul_zero, zero_add]

theorem decomposition (hn : d ≤ n) (E : System n) (F : Word d n → ℝ) :
    av (Laws.density (completion d E)) F =
      distinctPart d n * av (Laws.genuine d E) F + iid (fun x => repeated x * F x) := by
  unfold av iid
  rw [mul_sum, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [decomposition_point hn]
  ring

theorem distinctPart_lower (h : Size d n δ) (hE : IsDesign d E) :
    1 / 2 ≤ distinctPart d n := by
  have hw := Design.balanced h.dim h.dn hE
  have hq := Design.genuine h.dim h.dn hE
  have he := decomposition h.dn E (fun _ => 1)
  have he' : (1 : ℝ) = distinctPart d n + iid (repeated (d := d) (n := n)) := by
    simpa only [av, mul_one, hw.total (by have := h.dim; omega) h.order, hq.total] using he
  have hc := mul_le_mul_of_nonneg_left (iid_mono (d := d) (n := n) repeated_le) h.npos.le
  rw [iid_ties h.order] at hc
  apply le_of_mul_le_mul_left _ h.npos
  linarith [h.twice, congrArg (fun t => (n : ℝ) * t) he']

theorem form_scaled (hn : 0 < n) (w : Table d n) (v : Vec (Fin n)) :
    cav (Laws.density w) (rowValue v) = Laws.form w v := by
  rw [cav, Laws.form, evaluate]
  apply sum_congr rfl
  intro x _
  have hs := root_ne hn
  have he : (n : ℂ)^d = ((√(n : ℝ) : ℂ)^d)^2 := by
    rw [← root_sq n, ← pow_mul, Nat.mul_comm, pow_mul]
  simp only [Laws.density, rowValue, Directions.scaled, coefficient, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, he]
  field_simp

theorem gap_average (hd : 0 < d) (hn : 0 < n) (hw : Laws.Balanced w) (v : Vec (Fin n)) :
    av (Laws.density w) (gap v) = 1 - value w v := by
  have hc : av (Laws.density w) (fun _ => 1) = 1 := by simp only [av, mul_one, hw.total hd hn]
  unfold gap
  rw [av_sub, hc, ← cav_re, form_scaled hn, value]

theorem row_identity (v : Vec (Fin n)) (x : Word d n) :
    rowValue v x = (rowAmplitude v x : ℂ) * ∏ i, Directions.phase v (x i) := by
  simp only [rowValue, rowAmplitude, Complex.ofReal_prod, ← prod_mul_distrib, recompose]

theorem row_gap (v : Vec (Fin n)) (x : Word d n) :
    gap v x = 1 - rowAmplitude v x + (1/2) * (rowAmplitude v x * rowError v x) := by
  have he : ‖∏ i, Directions.phase v (x i)‖ = 1 := by simp [norm_prod, phase_unit]
  rw [gap, rowError, Complex.norm_sub_one_sq_eq_of_norm_eq_one he, row_identity,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem gap_genuine (h : Size d n δ) {q : Table d n} (hq : DistinctLaw q)
    (hv : energy v = 1) :
    weighted q v / 2 ≤ av q (gap v) := by
  have he : gap v = (fun x : Word d n =>
      1 - rowAmplitude v x + (1/2) * (rowAmplitude v x * rowError v x)) :=
    funext (row_gap v)
  rw [he, av_add, av_sub, av_const hq, av_mul]
  change weighted q v / 2 ≤ 1 - av q (rowAmplitude v) + 1/2 * weighted q v
  linarith [weighted_amplitude h hq hv]

theorem weighted_nonneg {q : Table d n} (hq : DistinctLaw q) (v : Vec (Fin n)) :
    0 ≤ weighted q v :=
  sum_nonneg fun x _ => mul_nonneg (hq.nonneg x)
    (mul_nonneg (prod_nonneg fun _ _ => amplitude_nonneg _ _) (sq_nonneg _))

theorem loss_nonneg {q : Table d n} (hq : DistinctLaw q) (v : Vec (Fin n)) :
    0 ≤ loss q v :=
  div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (distinctPart_nonneg _ _))
    (weighted_nonneg hq v)) (by norm_num)

theorem loss_first (h : Size d n δ) (hE : IsDesign d E)
    (hv : Peak (completion d E) (1/4) v) (hl : Laws.linear v = 0) :
    loss (Laws.genuine d E) v + pairCount d ≤
      (n : ℝ) * (1 - value (completion d E) v) + δ := by
  have hw := Design.balanced h.dim h.dn hE
  have hq := Design.genuine h.dim h.dn hE
  have he := decomposition h.dn E (gap v)
  rw [gap_average (by have := h.dim; omega) h.order hw] at he
  have hr := repeated_lower h.dim h.order hl (peak_two h.dim h.order hw hv)
  have hg := mul_le_mul_of_nonneg_left (gap_genuine h hq hv.unit) (distinctPart_nonneg d n)
  have hm := mul_le_mul_of_nonneg_left hg (sq_nonneg (n : ℝ))
  have hs := congrArg (fun t => (n : ℝ)^2 * t) he
  apply le_of_mul_le_mul_left _ h.npos
  unfold loss
  linarith [h.slack]

theorem cost_step (d : ℕ) : CostStep d := by
  intro n δ E v h hE hv hl
  refine ⟨distinctPart_lower h hE, ?_⟩
  have hw := Design.balanced h.dim h.dn hE
  have hh := peak_value (by have := h.dim; omega) h.order hw hv
  have hc := mul_le_of_le_one_left (pairCount_nonneg d) hh
  have hp := h.npos
  have he : (n : ℝ) * base (completion d E) v =
      (n : ℝ) * value (completion d E) v + value (completion d E) v * pairCount d := by
    unfold base
    field_simp
  linarith [loss_first h hE hv hl]

end

end SteinerMatchings.Saturation
