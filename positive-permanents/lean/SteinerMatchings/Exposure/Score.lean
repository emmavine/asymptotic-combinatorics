module

public import SteinerMatchings.Exposure.Means

@[expose] public section

/-! The extra gain for a pair and the logarithmic estimate for each row. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {d n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def extra (S : I → Finset (Fin d)) (v : I → Word d n) (i : I) (σ : Ranking I) :=
  (S i).card = 2 ∧ (ties (S i) (v i) ≠ 0 ∨ (old (supports S v) σ i).card = 0)

def creditMean (S : I → Finset (Fin d)) (v : I → Word d n) (i : I) :=
  𝔼 σ : Ranking I, flag (extra S v i σ)

variable (S : I → Finset (Fin d)) (v : I → Word d n) (i : I)

theorem mean_pair (hd : 4 ≤ d) (hs : (S i).card = 2) :
    2 + 1/6 ≤ average S v i + creditMean S v i := by
  by_cases ht : ties (S i) (v i) = 0
  · have hh : (supports S v i).card = 2 := by
      unfold supports
      have := ties_sum (S i) (v i)
      omega
    have hc : keep (S i) (v i) = supports S v i :=
      keep_eq (by intro e; rw [e,card_univ,Fintype.card_fin] at hs; omega) _
    refine (gain_pair hh).trans (add_le_add ?_ ?_)
    · have h := loss_bound S v i
      rw [hc,inter_eq_right.mpr (lone_subset _ _),ht,add_zero] at h
      refine expect_le_expect fun σ _ => ?_
      rw [gain,credit_short ((old_lone_le _ _ _).trans hh.le),earned,hc,ht]
      simp only [Nat.cast_le]
      change _ ≤ 2*0 + 2*(old (supports S v) σ i).card + _
      omega
    · refine expect_le_expect fun σ _ => flag_mono ?_
      simp [extra,bonus,hh,hs,ht]
  · have hb := mean_short S v i hd hs.le
    rw [hs,Nat.cast_ofNat] at hb
    have hh : 1 ≤ creditMean S v i :=
      mean_ge_const fun _ => (flag_pos ⟨hs,Or.inl ht⟩).ge
    linarith

theorem mean_both (hd : 4 ≤ d) (hs : (S i).Nonempty) :
    (width (S i).card:ℝ) ≤ average S v i ∧
    (width (S i).card:ℝ) + (active (S i).card:ℝ)/6 ≤ average S v i + creditMean S v i := by
  have hp := card_pos.mpr hs
  have hb : 0 ≤ creditMean S v i := expect_nonneg fun _ _ => flag_nonneg _
  rcases (show (S i).card = 1 ∨ (S i).card = 2 ∨ 3 ≤ (S i).card by omega) with h|h|h
  · have he := mean_short S v i hd (by omega)
    rw [h,Nat.cast_one] at he
    norm_num [h,width,active]
    exact ⟨he,by linarith⟩
  · have he := mean_short S v i hd h.le
    rw [h,Nat.cast_ofNat] at he
    norm_num [h,width,active]
    exact ⟨he,by linarith [mean_pair S v i hd h]⟩
  · have he := mean_wide S v i hd h
    norm_num [width,active,show (S i).card ≠ 1 by omega]
    constructor <;> linarith

def logGain (β a : ℝ) (S : I → Finset (Fin d)) (v : I → Word d n) (i : I)
    (σ : Ranking I) :=
  earned S v i σ * log β⁻¹ + flag (extra S v i σ) * (6 * log a)

structure Allow (β H a : ℝ) (m : ℕ) : Prop where
  pos : 0 < β
  one : 1 ≤ a
  le : a ≤ H
  small : H^6 * β ≤ 1
  free : m = 1 → a = 1

variable {β a H : ℝ} {m : ℕ}

theorem Allow.apos (h : Allow β H a m) : 0 < a := zero_lt_one.trans_le h.one

theorem Allow.log_le (h : Allow β H a m) : 6 * log a ≤ log β⁻¹ := by
  have ht : a^6 * β ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.apos.le h.le 6) h.pos.le).trans h.small
  have hl := log_le_log (pow_pos h.apos 6) (show a^6 ≤ β⁻¹ by
    rw [← one_div,le_div_iff₀ h.pos]; exact ht)
  simpa only [log_pow,Nat.cast_ofNat] using hl

theorem log_lower (hd : 4 ≤ d) (hs : (S i).Nonempty) (h : Allow β H a (S i).card) :
    width (S i).card * log β⁻¹ + log a ≤ 𝔼 σ : Ranking I, logGain β a S v i σ := by
  obtain ⟨h₁,h₂⟩ := mean_both S v i hd hs
  have he : (active (S i).card:ℝ) * log a = log a := by
    by_cases hm : (S i).card = 1
    · simp [h.free hm]
    · simp [active,hm]
  simp only [logGain,expect_add_distrib,← expect_mul]
  unfold average at h₁ h₂
  unfold creditMean at h₂
  linarith only [he,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h.log_le),
    mul_le_mul_of_nonneg_right h₂ (log_nonneg h.one)]

theorem exp_gain (h : Allow β H a (S i).card) (σ : Ranking I) :
    exp (logGain β a S v i σ) =
    (β⁻¹)^(earned S v i σ) * (if extra S v i σ then a^6 else 1) := by
  have he : (6:ℝ) * log a = log (a^6) := by rw [Real.log_pow,Nat.cast_ofNat]
  rw [logGain,exp_add,exp_nat_mul,exp_log (inv_pos.mpr h.pos),he]
  by_cases hx : extra S v i σ
  · rw [flag_pos hx,one_mul,exp_log (pow_pos h.apos _),if_pos hx]
  · rw [flag_neg hx,zero_mul,exp_zero,if_neg hx]

end Exposure

end

end SteinerMatchings
