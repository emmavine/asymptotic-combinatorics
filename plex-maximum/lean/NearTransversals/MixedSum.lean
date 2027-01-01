module

public import NearTransversals.MixedProfiles
public import NearTransversals.ScaleTerm

@[expose] public section

/-! The mixed contribution after extraction of the perpendicular degrees. -/

namespace NearTransversals

open Finset Reveal Real
open scoped BigOperators Classical

noncomputable section

variable {n k j d : ℕ} {a : Point n} {w : Array3 n} {lam : ℝ} {s : Savings} {p : Parameters}

theorem cutoff_bound (p : Parameters) {N n : ℕ} (h : N ≤ 3 * ⌊p.α*n⌋₊) :
    (N:ℝ) ≤ 3*p.α*n := by
  rw [mul_assoc]
  have he : (N:ℝ) ≤ 3 * ((⌊p.α*n⌋₊:ℕ):ℝ) := by exact_mod_cast h
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.floor_le
    (mul_nonneg p.alpha_pos.le (Nat.cast_nonneg _))) (by norm_num))

theorem Frame.item_bound (hf : Frame w a lam) (hw : Polystochastic w)
    (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam) (hk : k < n) (hj : j ≤ k)
    (hd : d ≤ 4) (hd' : d ≤ 3*(n-k)) (r : Fin j → Choice3) :
    ‖mixedItem w a lam k ⌊p.α*n⌋₊ j r‖ ≤ s.cost/(√(n:ℝ))^d * (1/8)^j := by
  have hc := s.cost_pos
  rw [mixedItem]
  split
  · rename_i hpass
    have hu := hpass.length
    rw [mixedIndex_card] at hu
    have hb := cutoff_bound p hu
    have hr := hs.reserve hf.size (by omega : 0 < j+3*(n-k)) hb
      (sub_nonneg.mpr hf.le) (show 1-lam ≤ p.ε by linarith)
    have ht : 3/4 ≤ lam := by linarith [p.epsilon_small,p.alpha_small]
    have hn : n ≤ 4*(k-j) := by have := hr.scale.cube; omega
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hf.pos.le]
    exact (mul_le_mul_of_nonneg_left (hf.profile_bound hw ht hr r)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hf.pos.le _))).trans
      (Savings.term hr hf.pos.le (hs.beta hf.size hb) hd hd' hj hk.le hn)
  · rw [norm_zero]
    positivity

theorem half_sum (m : ℕ) : ∑ j ∈ range m, (1/2:ℝ)^j ≤ 2 := by
  have hh := geom_sum_mul (1/2:ℝ) m
  linarith only [hh,show (0:ℝ) ≤ (1/2:ℝ)^m by positivity]

theorem sum_profiles (C : ℝ) (hc : 0 ≤ C)
    (f : (j : ℕ) → (Fin j → Choice3) → ℂ)
    (h : ∀ j ≤ k, ∀ r, ‖f j r‖ ≤ C * (1/8)^j) :
    ‖∑ j ∈ range (k+1), ∑ r, f j r‖ ≤ 2*C := by
  have he (j : ℕ) (hj : j ∈ range (k+1)) :
      ‖∑ r, f j r‖ ≤ (1/2:ℝ)^j * C := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun r _ =>
      h j (Nat.le_of_lt_succ (mem_range.mp hj)) r)).trans_eq ?_)
    rw [sum_const,card_univ,choice_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_comm C,← mul_assoc,← mul_pow]
    norm_num
  refine (norm_sum_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (half_sum _) hc

theorem Frame.mixed_bound (hf : Frame w a lam) (hw : Polystochastic w)
    (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam) (hk : k < n)
    (hd : d ≤ 4) (hd' : d ≤ 3*(n-k)) :
    ‖mixedSum w a lam k ⌊p.α*n⌋₊‖ ≤ 2*s.cost/(√(n:ℝ))^d := by
  rw [mul_div_assoc]
  exact sum_profiles _ (div_nonneg s.cost_pos.le (by positivity)) _
    (fun _ hj => hf.item_bound hw hs hl hk hj hd hd')

theorem Frame.mixed_near (hf : Frame w a lam) (hw : Polystochastic w)
    (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam) (hk : k < n) :
    ‖mixedSum w a lam k ⌊p.α*n⌋₊‖ ≤ 2*s.cost/((n:ℝ)*√n) := by
  have he := hf.mixed_bound hw hs hl hk (d := 3) (by decide) (by omega)
  rwa [pow_succ,sq_sqrt (by positivity)] at he

end

end NearTransversals
