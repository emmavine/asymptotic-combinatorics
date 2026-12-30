module

public import NearTransversals.SingleProfiles

@[expose] public section

/-! Uniform estimates on the truncated single-block series. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Reveal Real

variable {n k j d : ℕ} {a : Point n} {E : System n} {lam : ℝ} {s : Savings} {p : Parameters}

theorem scale_length {β : ℝ} {N : ℕ} (h : SmallScale n N β) : 24*N ≤ n := by
  have hh := mul_le_mul_of_nonneg_right h.pay (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_assoc,h.square,one_mul] at hh
  exact_mod_cast hh

theorem item_bound (hE : IsSteiner E) (hf : Frame (incidence E) a lam)
    (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam) (hk : k < n/3) (hj : j ≤ k)
    (hd : d ≤ 4) (hd' : d ≤ n-3*k) (r : Fin j → Choice3) :
    ‖item (incidence E) a lam k ⌊p.α*n⌋₊ j r‖ ≤ s.cost/(√(n:ℝ))^d * (1/8)^j := by
  have hc := s.cost_pos
  rw [item]
  split
  · rename_i hpass
    have hu := (rows_le_slots _).trans hpass
    rw [index_card] at hu
    have hb := cutoff_bound p (show j+(n-3*k) ≤ 3 * ⌊p.α*n⌋₊ by omega)
    have hr := hs.reserve hf.size (by omega : 0 < j+(n-3*k)) hb
      (sub_nonneg.mpr hf.le) (show 1-lam ≤ p.ε by linarith)
    have ht : 3/4 ≤ lam := by linarith [p.epsilon_small,p.alpha_small]
    have hn : n ≤ 4*(k-j) := by have := scale_length hr.scale; omega
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hf.pos.le]
    exact (mul_le_mul_of_nonneg_left (single_bound hE hf ht hr r)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hf.pos.le _))).trans
      (Savings.term hr hf.pos.le (hs.beta hf.size hb) hd hd' hj (by omega) hn)
  · rw [norm_zero]
    positivity

theorem series_bound (hE : IsSteiner E) (hf : Frame (incidence E) a lam)
    (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam) (hk : k < n/3)
    (hd : d ≤ 4) (hd' : d ≤ n-3*k) :
    ‖series (incidence E) a lam k ⌊p.α*n⌋₊‖ ≤ 2*s.cost/(√(n:ℝ))^d := by
  rw [mul_div_assoc]
  exact sum_profiles _ (div_nonneg s.cost_pos.le (by positivity)) _
    (fun _ hj => item_bound hE hf hs hl hk hj hd hd')

end

end NearTransversals.OneBlock
