module

public import ArrayPermanents.Extrema.Pool
public import ArrayPermanents.Extrema.Tail

@[expose] public section

/-! A fixed margin leaves more than half the capacity and more than a third of the order. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {A S : Finset (Point d n)} {C K δ ε : ℝ}

def Large (w : Weights d n) (δ : ℝ) : Prop :=
  if d = 3 then 3/8 ≤ value w else 1/2 + 4*δ ≤ value w

theorem capacity_term (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (h : d = 3) :
    multiplier w * (capacity w / 2) ≤ 1/3 := by
  rw [multiplier,capacity,if_pos h,if_pos h,neg_div,Real.exp_neg,inv_mul_eq_div]
  have hx := hw.density_le_one hd hn
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (density w / 2)])

theorem large_margin (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hl : Large w δ) :
    multiplier w * (capacity w / 2) + 3*δ ≤ value w ∧ 1/3 + 3*δ ≤ value w := by
  unfold Large at hl
  split at hl
  · rename_i h
    constructor <;> linarith [capacity_term hd hn hw h]
  · rename_i h
    rw [multiplier,capacity,if_neg h,if_neg h]
    constructor <;> linarith

theorem value_card (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (hA : Family w C A)
    (hs : S ⊆ A) (he : Approximation w S ε) :
    value w ≤ multiplier w * ((S.card:ℝ) / n) + ε := by
  have hp := (multiplier_range hw hd hn).1
  have hh : ‖∑ u ∈ S, weight w u‖ ≤ (S.card:ℝ) :=
    (norm_sum_le _ _).trans ((sum_le_sum (fun u hu => hA.mass u (hs hu))).trans_eq (by simp))
  have ht := (norm_le_norm_sub_add _ _).trans (add_le_add he le_rfl)
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ multiplier w),Complex.norm_natCast] at ht
  rw [← mul_div_assoc,add_comm]
  exact ((le_abs_self _).trans ht).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by linarith)) (Nat.cast_nonneg _)))

theorem threshold_size (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) (hA : Family w C A)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hl : Large w δ) (he : ε ≤ δ)
    (ht : Approximation w (keep w A K) ε) :
    (capacity w / 2 + 2*δ)*n ≤ ((keep w A K).card:ℝ) ∧
      (1/3 + 2*δ)*n ≤ ((keep w A K).card:ℝ) := by
  obtain ⟨hl₁,hl₂⟩ := large_margin hd hn hw hδ hδ' hl
  have hv := value_card (S:=keep w A K) hd hn hw hA (filter_subset _ _) ht
  obtain ⟨hp,hq⟩ := multiplier_range hw hd hn
  have hn' : 0 < (n:ℝ) := by positivity
  constructor
  · apply (le_div_iff₀ hn').mp
    apply le_of_mul_le_mul_left _ (by linarith : 0 < multiplier w)
    linarith [mul_le_mul_of_nonneg_right hq hδ.le]
  · apply (le_div_iff₀ hn').mp
    have hu := mul_le_of_le_one_left
      (show 0 ≤ ((keep w A K).card:ℝ)/n by positivity) hq
    linarith

theorem many (hA : Family w C A) (hK : 0 < K) (hδ : 0 < δ)
    (hn : C*(1+34*budget d C K)^2 < δ*n)
    (hb : (capacity w / 2 + 2*δ)*n ≤ ((keep w A K).card:ℝ)) :
    (keep w A (34*budget d C K)).card < 2*(keep w A K).card := by
  have hp := budget_lower d (by linarith [hA.bound] : 0 ≤ C) hK.le
  have h := hA.count (34*budget d C K) (by linarith)
  have he : ((keep w A (34*budget d C K)).card:ℝ) < 2*((keep w A K).card:ℝ) := by
    linarith [mul_nonneg hδ.le (Nat.cast_nonneg n : (0:ℝ) ≤ _)]
  exact_mod_cast he

end

end ArrayPermanents.Extrema
