module

public import PositivePermanents.Three.Choice

@[expose] public section

/-! Uniform trilinear bound, including the empty profile. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal PerfectCovers.Full Real

namespace Three

variable {n j : ℕ} {u : Point n} {lam : ℝ} {w : Array3 n}
  {p : Parameters} {s : Savings}

theorem zero_item (w : Array3 n) (hu : UnitBlocks u) (hl : 0 ≤ lam)
    (m : ℕ) (r : Fin 0 → Choice3) :
    ‖mixedItem w (scaled u) lam n m 0 r‖ ≤ Envelope.rate n (1-lam) := by
  rw [mixedItem,Nat.sub_self]
  split
  · rw [row_empty,product_scaled,Nat.choose_zero_right,Nat.cast_one,one_mul,
      Nat.sub_zero,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
    refine (mul_le_of_le_one_right (by positivity) (PerfectCovers.Z_le hu)).trans ?_
    have he := Envelope.power hl n
    rw [show (n:ℝ)*(lam-1) = -(n:ℝ)*(1-lam) by ring] at he
    exact he.trans (le_add_of_nonneg_right (by positivity))
  · rw [norm_zero]
    exact (Envelope.rate_pos _ _).le

theorem estimate (hf : Frame w (scaled u) lam) (hw : Polystochastic w)
    (hu : UnitBlocks u) (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam)
    (hj : j ≤ n) (r : Fin j → Choice3) :
    ‖mixedItem w (scaled u) lam n ⌊p.α*n⌋₊ j r‖ ≤
      constant s * Envelope.rate n (1-lam) * (1/8)^j := by
  have hc := zero_lt_one.trans_le (one_le_constant s)
  have he := Envelope.rate_pos n (1-lam)
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · rw [pow_zero,mul_one]
    exact (zero_item w hu hf.pos.le _ r).trans (le_mul_of_one_le_left he.le (one_le_constant _))
  rw [mixedItem,Nat.sub_self]
  split
  · rename_i hpass
    have hh := hpass.length
    rw [mixedIndex_card,mul_zero,add_zero] at hh
    have hr := hs.reserve hf.size hj' (cutoff_bound p hh) (sub_nonneg.mpr hf.le)
      (show 1-lam ≤ p.ε by linarith)
    have ht : 3/4 ≤ lam := by linarith [p.epsilon_small,p.alpha_small]
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hf.pos.le]
    have hb := hf.profile_bound (h:=0) hw ht hr r
    simp only [mul_zero,add_zero] at hb
    exact (mul_le_mul_of_nonneg_left hb
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hf.pos.le _))).trans (sharp_term hj ht hr)
  · rw [norm_zero]
    positivity

theorem series (hf : Stationary w u lam) (hw : Polystochastic w) (hn : 0 < n)
    (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam) :
    ‖part w n p.α u‖ ≤ 2*constant s * Envelope.rate n (1-lam) := by
  rw [full_mixed hf hn p,mul_assoc]
  exact sum_profiles _ (mul_nonneg (zero_le_one.trans (one_le_constant _))
    (Envelope.rate_pos _ _).le) _ (fun _ hj => estimate (hf.frame hn) hw hf.1 hs hl hj)

end Three

end

end PositivePermanents
