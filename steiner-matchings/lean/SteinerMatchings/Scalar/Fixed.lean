module

public import SteinerMatchings.Scalar.Tail
public import SteinerMatchings.Scalar.Choices

@[expose] public section

/-! Choosing the gain after fixing the index and absolute accuracy. -/

namespace SteinerMatchings.Scalar

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

variable {d R j n p M : ℕ} {C α t b τ H β K e : ℝ}

theorem large_order (d R j : ℕ) (K : ℝ) (hb : 0 < b) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ scale d R n (j+2) ≤ b ∧
      ∀ τ : ℝ, (n:ℝ)*τ ≤ K → τ ≤ t := by
  obtain ⟨N,hN⟩ := exists_nat_gt
    (max (0:ℝ) (max (((d+R:ℕ):ℝ)*((j+2:ℕ):ℝ)/b^2) (K/t)))
  refine ⟨N,?_⟩
  intro n hn
  have hh := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn)
  obtain ⟨hp,hh⟩ := max_lt_iff.mp hh
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hh
  have hn' : 0 < n := by exact_mod_cast hp
  refine ⟨hn', scale_le hn' hb ?_, ?_⟩
  · rw [mul_comm (b^2)]
    exact (div_le_iff₀ (by positivity : 0 < b^2)).mp h₁.le
  · intro τ hτ
    exact le_of_mul_le_mul_left (hτ.trans ((div_le_iff₀ ht).mp h₂.le)) hp

theorem adjustment : Adjustment := by
  intro d R C α t h j K e _ he
  let H := max 1 (envelope C d R j / e)
  have hh : 1 ≤ H := le_max_left _ _
  have hu : envelope C d R j ≤ e * H := by
    rw [mul_comm, ← div_le_iff₀ he]
    exact le_max_right _ _
  obtain ⟨b,t',hb,ht,_,_,hr⟩ := available h.dim h.base hh
  have hd : 0 < d+R := by have := h.dim; omega
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one h.base
  have hq : 0 < remainder C d R j := by unfold remainder; positivity
  obtain ⟨N,hN⟩ := large_order d R j K
    (lt_min hb (div_pos he hq)) (lt_min h.pos ht)
  refine ⟨N,?_⟩
  intro n hn p τ hp _ hm _ hk
  obtain ⟨hn',hs,hτ⟩ := hN n hn
  obtain ⟨hb',he'⟩ := le_min_iff.mp hs
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (hτ τ hk)
  by_cases hh' : p ≤ 2
  · have hs' := (scale_mono d R n (show j+p ≤ j+2 by omega)).trans hb'
    refine ⟨H, hr hs' h₂, ?_⟩
    rw [if_pos hh']
    exact (size_geometric h.dim h.base hn' hp (h.ratio hn' hm)).trans hu
  · refine ⟨4*C, h.ready hn' hm h₁, ?_⟩
    rw [if_neg hh', mul_one]
    apply (size_tail h.base hn' (by omega) (h.ratio hn' hm)).trans
    rw [mul_comm, ← le_div_iff₀ hq]
    exact (scale_mono d R n (by omega : 1 ≤ j+2)).trans he'

end

end SteinerMatchings.Scalar
