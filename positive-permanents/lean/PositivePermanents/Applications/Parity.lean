module

public import PositivePermanents.Applications.Light

@[expose] public section

/-! The size required by a parity obstruction. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents

namespace Applications

variable {d n t r : ℕ} {w : Weights d n} {E : Finset (Cell d n)} {C α γ : ℝ}

theorem safe_below (d : ℕ) {m : ℕ} (h : n = 2^t*m) : Safe d n (2^t-1) := by
  intro q k hq hq' hn
  by_cases hk : Even k
  · exact Or.inr (Or.inr hk)
  have hc : Nat.Coprime (2^t) k :=
    (Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp hk)).pow_left _
  have hx : 2^t ∣ q*k := ⟨m,hn.symm.trans h⟩
  have hh := Nat.le_of_dvd hq (hc.dvd_of_dvd_mul_right hx)
  omega

theorem dyadic (hd : 0 < d) (hb : Bounded d) : DyadicLower d := by
  intro t ht ε he
  let D := (2:ℝ)^t - min ε 1
  have hp : (2:ℝ) ≤ 2^t := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
  have hD : 0 < D := by unfold D; linarith [min_le_right ε 1]
  have hq : D < ((2^t-1:ℕ):ℝ) + 1 := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)),Nat.cast_one,Nat.cast_pow,
      Nat.cast_ofNat]
    unfold D
    linarith [lt_min he zero_lt_one]
  obtain ⟨c,hc,h⟩ := hb 1 D (2^t-1) zero_lt_one hD hq
  obtain ⟨N,hN,h⟩ := h 1 zero_lt_one
  refine ⟨c,hc,N,hN,?_⟩
  rintro n hn ⟨m,_,hm⟩ w hw hs
  have hh : second w ≤ D := hs.trans (sub_le_sub_left (min_le_left _ _) _)
  exact (h n hn w hw (entire hd (by omega) hw hh)).2 (safe_below d hm)

end Applications

end

end PositivePermanents
