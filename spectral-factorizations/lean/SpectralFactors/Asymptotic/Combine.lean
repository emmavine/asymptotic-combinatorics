module

public import SpectralFactors.Asymptotic.Skeleton

@[expose] public section

/-! Both lower estimates and the upper estimate have a common power saving. -/

namespace SpectralFactors.Asymptotic

open Finset Real
open scoped Classical

noncomputable section

variable {d : ℕ} {a b c K : ℝ} {V : Type} [Fintype V] {G : Edges V}

lemma power_error {x y A H : ℝ} (hd : 1 ≤ d) (hy : y ≤ x) (hA : 0 ≤ A) (hh : A ≤ H) :
    A*(d:ℝ)^(-x) ≤ H*(d:ℝ)^(-y) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hd' (neg_le_neg hy)) hA).trans
    (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (Nat.cast_nonneg d) _))

lemma Window.near (w : Window d a b) (h : Near G ((d:ℝ)^(-b))) :
    Near G (Scale.unit ⌈(d:ℝ)^a⌉₊) := by
  obtain ⟨S,hs⟩ := h
  exact ⟨S,hs.trans (mul_le_mul_of_nonneg_right w.low (Nat.cast_nonneg G.card))⟩

lemma Window.far_expansion (w : Window d a b)
    (hx : Expands G univ ((d:ℝ)^(-a)*d/2)) :
    Expands G univ ((d:ℝ)^(-b)*d/2) :=
  (w.expand hx).weaken (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right w.low (Nat.cast_nonneg d)) (by norm_num))

lemma common_lower [Nonempty V] {d₀ : ℕ} (hK : 0 < K) (hl : FiniteLower)
    (hf : LowerStep False b b c K d₀) (hd : d₀ ≤ d) (w : Window d a b)
    (hv : Even (Fintype.card V)) (hs : Simple G) (hr : Regular G d)
    (hx : Expands G univ ((d:ℝ)^(-a)*d/2)) :
    log d - 2 - (33+K)*(d:ℝ)^(-(min (a/2) c)) ≤ rate G d := by
  by_cases hn : Near G ((d:ℝ)^(-b))
  · have hh := hl w.large V hv G hs hr (w.expand hx) (w.near hn)
    have he := power_error w.positive (min_le_left (a/2) c)
      (by norm_num : (0:ℝ) ≤ 1) (by linarith only [hK] : 1 ≤ 33+K)
    linarith only [hh,w.loss,he]
  have hh := hf d hd V hv G hs hr (w.far_expansion hx) (by simpa [Branch] using hn)
  have he := power_error w.positive (min_le_right (a/2) c) hK.le
    (by linarith : K ≤ 33+K)
  unfold lower at hh
  linarith only [hh,he]

theorem combine : Combine := by
  intro he hl a b c K d₀ _ ha hK hf hu d hd w V _ _ hv G hs hr hx
  have hp := (col_pos_iff G d).mpr (he w.large V hv G hs hr (w.expand hx))
  have h₁ := common_lower hK hl hf hd w hv hs hr hx
  have h₂ := hu d w.positive V G hs hr hp
  have hc : min (a/2) c ≤ 1/2 :=
    (min_le_left _ _).trans (by linarith only [ha])
  have h₃ := power_error w.positive hc (by norm_num : (0:ℝ) ≤ 32)
    (by linarith only [hK] : 32 ≤ 33+K)
  refine ⟨hp,abs_le.mpr ?_⟩
  change _ ≤ rate G d - _ ∧ rate G d - _ ≤ _
  constructor <;> linarith only [h₁,h₂,h₃]
end

end SpectralFactors.Asymptotic
