module

public import PerfectCovers.Full.Decay
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! The binomial weight and the inactive power preserve the comparison at a fixed degree. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Reveal NearTransversals.Words Real Filter

namespace Full

variable {n j k : ℕ} {u a : Point n} {lam β R : ℝ} {w : Array3 n}
    {p : Parameters} {s : Savings}

theorem power_gap (hl : 0 ≤ lam) (hh : lam ≤ 1) (j : ℕ) :
    1-lam^j ≤ j*(1-lam) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [ih, mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hl hh (n:=j))) (sub_nonneg.mpr hh)]

theorem orient_card (r : Fin j → Choice3) (i : MixedIndex j 0) :
    (profile 0 r i).places.card = 2 ∨ (profile 0 r i).places.card = 3 := by
  rcases i with t|⟨b,x⟩
  · simp only [profile,Sum.elim_inl]
    cases r t <;> simp [chosen]
  · exact Fin.elim0 x

theorem neutral_short (hw : Polystochastic w) (hn : 0 < n) (hs : s.Fits p.α p.ε)
    (hj : j ≤ n) (hj' : 0 < j) (r : Fin j → Choice3)
    (hp : Pass ⌊p.α*n⌋₊ (profile 0 r)) :
    ‖(n.choose j:ℂ) * rowMean w (fun _ => 1) 1 (profile 0 r)‖ ≤ s.cost := by
  have he := neutral_item hw hn hs hj hj' r
  rw [mixedItem,Nat.sub_self,if_pos hp,Complex.ofReal_one,one_pow,mul_one] at he
  exact he.trans (mul_le_of_le_one_right s.cost_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))

theorem item_algebra (hj : j ≤ n) (X Y : ℂ) :
    (n.choose j:ℂ) * (lam:ℂ)^(n-j) * X - multiplier u lam * ((n.choose j:ℂ)*Y) =
    (n.choose j:ℂ) * (lam:ℂ)^(n-j) * (X-Z u*Y) +
      (lam:ℂ)^(n-j) * Z u * ((1-lam^j:ℝ):ℂ) * ((n.choose j:ℂ)*Y) := by
  have he : (lam:ℂ)^n = (lam:ℂ)^(n-j)*(lam:ℂ)^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  rw [multiplier,he]
  push_cast
  ring

theorem item_algebra_bound (hj : j ≤ n) (X Y : ℂ)
    (hu : UnitBlocks u) (hl : 0 ≤ lam) (he : lam ≤ 1)
    {A : ℝ} (hX : (n:ℝ)^j * ‖X-Z u*Y‖ ≤ A)
    (hY : ‖(n.choose j:ℂ)*Y‖ ≤ s.cost) :
    ‖(n.choose j:ℂ) * (lam:ℂ)^(n-j) * X - multiplier u lam * ((n.choose j:ℂ)*Y)‖ ≤
      A + j*(1-lam)*s.cost := by
  rw [item_algebra hj]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hl]
    refine le_trans ?_ hX
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hl he)).trans
        (by exact_mod_cast Nat.choose_le_pow n j)) (norm_nonneg _)
  · rw [norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hl he))]
    have h1 := mul_le_one₀ (pow_le_one₀ hl he (n:=n-j)) (norm_nonneg _) (Z_le hu)
    exact mul_le_mul ((mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ hl he)) h1).trans
      (power_gap hl he j)) hY (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr he))

theorem difference_bound (hf : Frame w (scaled u) lam) (hw : Polystochastic w)
    (hu : UnitBlocks u) (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam) (hj : j ≤ n) (hj' : 0 < j)
    (hr : AtDegree n j β R (1-lam)) {D : ℝ} (hD : 0 < D) (he : loss (1-lam) ≤ D)
    (r : Fin j → Choice3) :
    ‖itemDiff w u lam ⌊p.α*n⌋₊ j r‖ ≤ rowError j R β D + j*(1-lam)*s.cost := by
  rw [itemDiff,mixedItem,mixedItem,Nat.sub_self]
  split
  · rename_i hpass
    have hl' : 3/4 ≤ lam := by linarith [p.epsilon_small,p.alpha_small,hl]
    have hr' : AtDegree n (Fintype.card (MixedIndex j 0)) β R (1-lam) := by
      simpa only [mixedIndex_card,mul_zero,add_zero] using hr
    have hX := row_compare hf hw hl' hu hr' hD he (profile 0 r) (orient_card r)
    simp only [mixedIndex_card,mul_zero,add_zero] at hX
    rw [Complex.ofReal_one,one_pow,mul_one]
    exact item_algebra_bound hj _ _ hu hf.pos.le hf.le hX
      (neutral_short hw hf.size hs hj hj' r hpass)
  · rw [mul_zero,sub_zero,norm_zero]
    have hp := sub_nonneg.mpr hf.le
    have hc := s.cost_pos
    unfold rowError twinError budgetFactor
    positivity

end Full

end

end PerfectCovers
