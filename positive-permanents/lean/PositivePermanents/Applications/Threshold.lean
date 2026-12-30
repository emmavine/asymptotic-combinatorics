module

public import PositivePermanents.Applications.Count

@[expose] public section

/-! Counting above the dyadic codegree threshold. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents

namespace Applications

variable {d n : ℕ}

def DyadicCounting (d : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (∃ m : ℕ, Odd m ∧ n = 2^t*m) →
      ∀ (r : ℕ) (E : Finset (Cell d n)), (1/(2:ℝ)^t + η)*n ≤ r → Codegree E r →
        let b := (n.factorial:ℝ)^(d-1) * ((r:ℝ)/n)^n
        c*b ≤ perfectCount E ∧ (perfectCount E:ℝ) ≤ C*b

theorem above (hd : 0 < d) (hb : Bounded d) : DyadicCounting d := by
  intro t ht η hη
  let γ := 1/(2:ℝ)^t + η
  have hg : 0 < γ := by unfold γ; positivity
  have hp : 1/γ < ((2^t-1:ℕ):ℝ) + 1 := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)),Nat.cast_one,Nat.cast_pow,
      Nat.cast_ofNat,sub_add_cancel,div_lt_iff₀ hg,mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^t)).mp (lt_add_of_pos_right _ hη)
  obtain ⟨c,hc,h⟩ := hb 1 (1/γ) (2^t-1) zero_lt_one (by positivity) hp
  obtain ⟨N,hN,h⟩ := h 1 zero_lt_one
  refine ⟨c,((2^t-1:ℕ):ℝ)+1,hc,by positivity,N,hN,?_⟩
  rintro n hn ⟨m,_,hm⟩ r E hr hE
  have hn' : 0 < n := by omega
  have hr' : 0 < r := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hr)
  have hw := (lines hr').mpr hE
  have hv := witness hw (by positivity : 0 < 1/γ) zero_lt_one (dense_light hd hn' hg hr hw).ge
  rw [div_one] at hv
  obtain ⟨hu,hl⟩ := h n hn _ hw hv
  dsimp only
  rw [← edge_count hd hn' hr' E]
  exact ⟨mul_le_mul_of_nonneg_right (hl (safe_below d hm)) (by positivity),
    mul_le_mul_of_nonneg_right hu (by positivity)⟩

end Applications

end

end PositivePermanents
