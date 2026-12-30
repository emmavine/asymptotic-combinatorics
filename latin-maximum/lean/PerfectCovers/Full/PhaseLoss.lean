module

public import NearTransversals.RowKinds

@[expose] public section

/-! The stationary contraction gives the average error in the phase of a single triple. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {w : Array3 n}

variable {a : Point n} {lam : ℝ}

theorem point_mean (hw : Polystochastic w) (hn : 0 < n) (i : Fin 3) (f : Fin n → ℝ) :
    ∑ v, probability w v * f (v i) = (∑ x, f x) / n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hy : ∀ x y z : Fin n, put (i+2) x y z i = y := by
    intro x y z
    simpa only [show i+2+1 = i by fin_cases i <;> decide] using put_second (i+2) x y z
  rw [box_sum_last (i+2)]
  simp only [hy, ← sum_mul, hw.prob_line, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  field_simp

theorem box_le (h : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam) (v : Box n) :
    ‖boxProd a v‖ ≤ 8 := by
  rw [boxProd,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => (h.amplitude hw hl i).bounded (v i))).trans ?_
  norm_num

theorem box_sq_le (h : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam) (v : Box n) :
    ‖boxProd a v‖^2 ≤ 1 + 28*(1-lam) := by
  have hp := sub_nonneg.mpr h.le
  let t := 1 + 4*(1-lam)
  have ht : t ≤ 2 := by unfold t; linarith
  have ht' : 0 ≤ t := by unfold t; positivity
  have he : t^2+t+1 ≤ 7 := by nlinarith
  rw [boxProd,norm_prod,← prod_pow]
  refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => h.sq_le hw hl (i,v i))).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  unfold t at he
  nlinarith only [mul_le_mul_of_nonneg_left he hp]

theorem sq_diff (z : ℂ) : ‖z-1‖^2 = ‖z‖^2 - 2*z.re + 1 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  ring

theorem mean_phase_sq (h : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam) :
    ∑ v, probability w v * ‖boxProd a v-1‖^2 ≤ 30*(1-lam) := by
  have hm : ∑ v, probability w v * (boxProd a v).re = lam := by
    simpa only [cubic, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      congrArg Complex.re h.cubic_eq
  have he (v : Box n) : probability w v * ‖boxProd a v-1‖^2 ≤
      (2+28*(1-lam))*probability w v - 2*(probability w v * (boxProd a v).re) := by
    rw [sq_diff]
    nlinarith only [mul_le_mul_of_nonneg_left (box_sq_le h hw hl v) (hw.prob_nonneg v)]
  refine (sum_le_sum (s := univ) (fun v _ => he v)).trans ?_
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hm, hw.prob_total h.size]
  linarith

theorem probability_sq (hw : Polystochastic w) (hn : 0 < n) (f : Box n → ℝ) :
    (∑ v, probability w v * f v)^2 ≤ ∑ v, probability w v * (f v)^2 := by
  let t := ∑ v, probability w v * f v
  have he (v : Box n) : 2*t*(probability w v * f v)-t^2*probability w v ≤
      probability w v * (f v)^2 := by
    nlinarith only [mul_nonneg (hw.prob_nonneg v) (sq_nonneg (f v-t))]
  have hh := sum_le_sum (s := univ) (fun v _ => he v)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hw.prob_total hn] at hh
  unfold t at hh
  linarith

def penalty (a : Point n) (v : Box n) :=
  ‖boxProd a v - 1‖ + ∑ i, defects a (i,v i)

theorem penalty_nonneg (a : Point n) (v : Box n) : 0 ≤ penalty a v :=
  add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

def loss (t : ℝ) := √(30*t) + 24*t

theorem loss_mono {x y : ℝ} (h : x ≤ y) : loss x ≤ loss y := by
  unfold loss
  gcongr

theorem penalty_mean (h : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam) :
    ∑ v, probability w v * penalty a v ≤ loss (1-lam) := by
  have ht := (probability_sq hw h.size (fun v => ‖boxProd a v-1‖)).trans (mean_phase_sq h hw hl)
  have he : ∑ v, probability w v * ‖boxProd a v - 1‖ ≤ √(30*(1-lam)) := by
    exact Real.le_sqrt_of_sq_le ht
  simp only [penalty,mul_add,sum_add_distrib]
  refine add_le_add he ?_
  simp only [mul_sum]
  rw [sum_comm]
  have hn : (0:ℝ) < n := by exact_mod_cast h.size
  have hd (i : Fin 3) : ∑ v, probability w v * defects a (i,v i) ≤ 8*(1-lam) := by
    rw [point_mean hw h.size i (fun x => defects a (i,x)), div_le_iff₀ hn]
    exact (h.defect_sum hw hl i).trans_eq (by ring)
  refine (sum_le_sum (s := univ) (fun i _ => hd i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith

end Full

end

end PerfectCovers
