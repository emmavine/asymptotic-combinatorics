module

public import RainbowMatchings.Orders.Data
public import RainbowMatchings.Orders.Examples

@[expose] public section

/-! Combining all error estimates with a common constant. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Orders

/-- After h is fixed, the graph size, labels and colouring follow the choice of constants. -/
theorem sufficient (hl : ∀ h, LocalInput h) (ht : TailEstimate)
    (hp : ∃ P, Multipliers P) (hd : ProductEstimate) (he : EulerEstimate) :
    AllOrders := by
  obtain ⟨P,hP⟩ := hp
  refine ⟨P,hP,?_⟩
  intro h
  obtain ⟨d,hD,C,hC,N,hN⟩ := hl h
  obtain ⟨M,hM⟩ := ht d hD (h+1)
  obtain ⟨U,hU,hu⟩ := hd P hP h C hC
  obtain ⟨V,hV,hv⟩ := he P h C hC
  refine ⟨C+1+U+V,by linarith,N+M+8*h+4,?_⟩
  intro n hn m hm s χ hχ
  have hn1 : 1 ≤ n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hn0 : 0 < (n:ℝ) := by linarith
  obtain ⟨a,ha,hb,hf,hw,hg,hr⟩ := hN n (by omega) s χ hχ
  obtain ⟨hlate,hcut⟩ := hM n (by omega)
  have hc := recovered hb (show 4*h+1+1 ≤ n/2 by omega) hg
  have hlw (i : ℕ) (hi : i ≤ 4*h+1) :
      |logWeight s χ (i+1)| ≤ C / (n:ℝ)^((i+2)/4) := by
    refine le_trans ?_ (hw i hi)
    rw [← hc i hi,abs_mul,abs_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by simp)
  have hx : Data h (n/d) C (1/(n:ℝ)^(h+1)) (b s χ) (logWeight s χ) := by
    refine ⟨hb,hf,?_,?_,?_,hlate,hC,by positivity⟩
    · simpa [ha] using hc 0 (Nat.zero_le _)
    · intro i hi
      rw [hc i (by omega)]
      exact (hw i (by omega)).trans (div_le_self (by linarith) (one_le_pow₀ hn'))
    · intro j hj
      rw [← mul_div_assoc,mul_one]
      have heq : ∑ i ∈ range (4*h+2), ((i:ℝ)+1) * logWeight s χ (i+1) *
          back (b s χ) i j = ∑ i ∈ range (4*h+2), a i * back (b s χ) i j := by
        exact sum_congr rfl fun i hi => by rw [hc i (Nat.le_of_lt_succ (mem_range.mp hi))]
      rw [heq]
      exact hr j hj
  constructor
  · intro i hi hi'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact (hlw k (by omega)).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · have hs : 16*(n/d) ≤ n := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ hD).trans (Nat.div_mul_le_self n d)
    have h₁ := hu hn1 hs hf
    have h₂ := hv hn1 hx
    apply (abs_sub_le _ (window s χ d) _).trans
    apply (add_le_add (hcut m hm s χ hχ) (abs_sub_le _ (testSum P h n (n/d) (b s χ)) _)).trans
    rw [window]
    apply (add_le_add le_rfl (add_le_add h₁ h₂)).trans
    rw [← mul_div_assoc,mul_one,← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Orders

end

end RainbowMatchings
