module

public import SteinerMatchings.Matrices.Reading

@[expose] public section

/-! Uniform positive bounds for separate and pooled pairs. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions

namespace Matrices

variable {r n : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)} {t : ℝ}

/-- The uniform hypotheses needed in the expansion about a direction. -/
structure Data (w : Table (r+2) n) (v : Vec (Fin n)) : Prop where
  dim : 2 ≤ r
  order : 0 < n
  bal : Balanced w
  sym : Symmetric w
  rep : Exposure.Repetition w
  peak : Peak w (1/4) v

theorem Data.unit (h : Data w v) : energy v = 1 := h.peak.unit

theorem Data.pos (h : Data w v) : 0 < value w v := by
  linarith [h.peak.high]

theorem Data.le (h : Data w v) : value w v ≤ 1 :=
  Saturation.peak_value (by have := h.dim; omega) h.order h.bal h.peak

theorem Data.amp (h : Data w v) (i : Fin n) : amplitude v i ≤ 2 :=
  Saturation.peak_two (by have := h.dim; omega) h.order h.bal h.peak i

def Faint (d : ℕ) (H τ : ℝ) : Prop := ((2:ℝ)^d * H^6)^2 * (2*τ) ≤ 1

variable {N : ℕ} {a H : ℝ}

theorem cutoff (d : ℕ) : ((d.choose 2:ℕ):ℝ) ≤ 2^d := by
  exact_mod_cast Nat.choose_le_two_pow d 2

theorem large_enough (d : ℕ) : (2:ℝ)^d * 2^d ≤ Exposure.bound d := by
  rw [← pow_add,Exposure.bound]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem Data.measure (h : Data w v) (ht : Faint (r+2) H (1-value w v))
    {m : Word (r+2) n → ℂ}
    (hu : ∀ x, ‖m x‖ ≤ 2^(r+2) * ‖entry w v x‖)
    (hg : ∀ x, ‖m x‖ ≠ 0 → Exposure.ties (front r) x ≠ 0 → a^6 ≤ N) :
    Exposure.Measure w N H a (front r) (fun x => ‖m x‖) where
  nonneg _ := norm_nonneg _
  upper x := by
    refine (mul_le_mul_of_nonneg_right (hu x) (by positivity : 0 ≤ (n:ℝ)^(r+2))).trans ?_
    rw [mul_assoc]
    have he := entry_upper h.bal h.order h.dim h.peak h.pos.le h.amp x
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
      ((large_enough _).trans (le_mul_of_one_le_right (Exposure.bound_pos _).le
        (le_add_of_nonneg_left (h.bal.nonneg x))))
  small _ := by
    refine (mul_le_mul_of_nonneg_right (sum_le_sum (s := univ) (fun x _ => hu x))
      (show 0 ≤ H^6 by positivity)).trans ?_
    rw [← mul_sum,mul_right_comm,← sq_le_sq₀ (by positivity) zero_le_one,
      one_pow,mul_pow]
    have hh := entry_sum_sq h.bal h.order (by have := h.dim; omega) h.peak
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ht
  gain x hx _ hz := hg x hx hz

def pooled (w : Table (r+2) n) (v : Vec (Fin n)) (x : Word (r+2) n) :=
  (((r+2).choose 2:ℕ):ℂ) * diag w v x

theorem Data.diagonal (h : Data w v) (ht : Faint (r+2) H (1-value w v))
    (ha : a^6 ≤ N ∨ v = Laws.center n) :
    Exposure.Measure w N H a (front r) (fun x => ‖pooled w v x‖) := by
  refine h.measure ht (fun x => ?_) (fun x hx _ => ?_)
  · rw [pooled,norm_mul,Complex.norm_natCast]
    exact mul_le_mul (cutoff _) (diag_le _ _ _) (norm_nonneg _) (by positivity)
  · rcases ha with hh|hh
    · exact hh
    · subst v
      simp only [pooled,center_diag h.bal h.order h.dim,mul_zero,norm_zero,ne_eq,not_true_eq_false] at hx

theorem Data.off_diagonal (h : Data w v) (ht : Faint (r+2) H (1-value w v)) :
    Exposure.Measure w N H a (front r) (fun x => ‖off w v x‖) := by
  refine h.measure ht (fun x => ?_) (fun _ hx hh => (hh (off_no_ties hx)).elim)
  exact (off_le _ _ _).trans (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (by norm_num)))

end Matrices

end

end SteinerMatchings
