module

/- Adapted from ProperPlex/Diagonal/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Diagonal.Error

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Z : ℝ} {e f : E} {i j : Fin m} {v : V}

def comparison (ρ : ℕ) (k : Fin m → ℕ) (i : Fin m) :=
  3*(1-(k i : ℝ)/ρ)/(k i : ℝ)

def diagonalC (m : ℕ) (α : ℝ) := 3 * (3*errorC m α + 300*m) / α

theorem errorC_nonneg (m : ℕ) (ha : 0 < α) : 0 ≤ errorC m α := by
  have := totalC_nonneg m ha
  unfold errorC
  positivity

theorem diagonalC_nonneg (m : ℕ) (ha : 0 < α) : 0 ≤ diagonalC m α := by
  have := errorC_nonneg m ha
  unfold diagonalC
  positivity

theorem ratio_le (hh : Splitting.Sizes α ρ ok k) (hρ : 0 < ρ) (i : Fin m) :
    (k i : ℝ)/ρ ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact_mod_cast (single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq hh.1

theorem degree_bound (hg : Geometry A n ρ q w)
    (ha : 0 < α) (hh : Splitting.Sizes α ρ ok k) (i : Fin m) :
    α * n/3 ≤ (k i : ℝ) := by
  have he : (n : ℝ) ≤ 3 * ρ := by exact_mod_cast hg.degree_lo
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left he ha.le]) (hh.2 i).1

theorem comparison_bound (hg : Geometry A n ρ q w) (hn : 0 < n)
    (ha : 0 < α) (hh : Splitting.Sizes α ρ ok k) (i : Fin m) :
    |comparison ρ k i| ≤ (9 / α)/n := by
  have he := degree_bound hg ha hh i
  have hp := hg.degree_pos hn
  have hk : 0 < (k i : ℝ) := lt_of_lt_of_le (by positivity) he
  have ht := sub_nonneg.mpr (ratio_le hh hp i)
  rw [comparison,abs_of_nonneg (by positivity)]
  apply le_trans (b := 3 / (α * n / 3))
  · apply le_trans (b := 3 / (k i : ℝ))
    · exact div_le_div_of_nonneg_right (by linarith only [show 0 ≤ (k i : ℝ)/ρ by positivity]) hk.le
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) he
  exact le_of_eq (by field_simp; norm_num)

variable (U : Directions b A q w (active A X) p)

theorem Directions.cell_estimate (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G) (hV : Fintype.card V ≤ 3*n)
    (ha : 0 < α) (hu : α ≤ 1) (hl : Law A n r ρ α k b (active A X) G p)
    (he : e ∈ G) (i : Fin m) :
    |3*(1-(k i : ℝ)/ρ) - k i * U.sigma e i e i| ≤
      (3*errorC m α + 300*m)/(r : ℝ)^3 := by
  have h₁ : |3*(1-p e i) - k i * U.sigma e i e i| ≤
      3 * (errorC m α/(r : ℝ)^3) := by
    have hu' := sum_le_sum (s := A e) fun v hv =>
      U.letter_estimate hg hs hc hV ha hu hl he i hv
    have hx := (abs_sum_le_sum_abs _ _).trans hu'
    rw [sum_sub_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hg.three] at hx
    rw [sigma,form_parts]
    push_cast at hx
    exact hx
  have h₂ : |3*(1-(k i : ℝ)/ρ) - 3*(1-p e i)| ≤ 3*(100*m/(r : ℝ)^3) := by
    rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<3)]
    exact mul_le_mul_of_nonneg_left (hl.typical _ he i) (by norm_num)
  exact ((abs_sub_le _ _ _).trans (add_le_add h₂ h₁)).trans_eq (by ring)

theorem Directions.diagonal (hg : Geometry A n ρ q w)
    (hs : Scale n r) (hc : Common A n r X G) (hV : Fintype.card V ≤ 3*n)
    (ha : 0 < α) (hh : Splitting.Sizes α ρ ok k)
    (hl : Law A n r ρ α k b (active A X) G p)
    (he : e ∈ G) (i : Fin m) :
    |U.sigma e i e i - comparison ρ k i| ≤ diagonalC m α/(n * (r : ℝ)^3) := by
  have hn := hs.n_pos
  have hr := hs.r_pos
  have hu := alpha_le_one (hg.degree_pos hn) hh i
  have ht := U.cell_estimate hg hs hc hV ha hu hl he i
  have hk := degree_bound hg ha hh i
  have hk' : 0 < (k i : ℝ) := lt_of_lt_of_le (by positivity) hk
  have hh' : k i * |U.sigma e i e i - comparison ρ k i| ≤
      (3*errorC m α + 300*m)/(r : ℝ)^3 := by
    rw [← abs_of_pos hk',← abs_mul,mul_sub,comparison,mul_div_cancel₀ _ hk'.ne',abs_sub_comm]
    exact ht
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < α*n/3)).mp
  apply ((mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans hh').trans_eq
  rw [diagonalC]
  field_simp

end

end ProperPlex.Covariance
