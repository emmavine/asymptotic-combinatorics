module

public import BlockLaws.Balance.Leading

@[expose] public section

namespace BlockLaws.Balance

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {m x r : ℕ}

theorem finite_factor (hn : 0 < n) (hs : 2 ≤ scale n) (hi : (i:ℝ) ≤ scale n^4) :
    let f := (1 - 1/(n:ℝ)) ^ (i^3)
    1/2 ≤ f ∧ f ≤ 1 ∧ 1-f ≤ 1/scale n ^ 21 := by
  dsimp only
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := scale_pos hn
  have ho : (1:ℝ)/n ≤ 1 := one_div_le_one_div_of_le zero_lt_one hn' |>.trans (by norm_num)
  have he : (i:ℝ)^3 / n ≤ 1/scale n^21 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ (scale n^4)^3 * scale n^21 := by gcongr
      _ = scale n^33 := by ring
      _ ≤ scale n^160 := pow_le_pow_right₀ (scale_ge hn) (by decide)
      _ = _ := scale_full n
  have hu : 1 / scale n ^ 21 ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact hs.trans (le_self_pow₀ (scale_ge hn) (by decide))
  have hl := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/n:ℝ) by linarith) (i^3)
  rw [← sub_eq_add_neg, Nat.cast_pow,mul_neg,← sub_eq_add_neg,mul_one_div] at hl
  have hh : 0 ≤ 1 - 1/(n:ℝ) := sub_nonneg.mpr ho
  exact ⟨by linarith,pow_le_one₀ hh (sub_le_self _ (by positivity)),by linarith⟩

theorem renormalize {p g e C f : ℝ} (hg : 0 ≤ g) (he : 0 ≤ e) (hc : 0 ≤ C)
    (hp : |p - g| ≤ C * e * g) (hl : 1/2 ≤ f) (hu : f ≤ 1) (hd : 1-f ≤ e) :
    |p - g*f| ≤ (2*(C+1)) * e * (g*f) := by
  refine (abs_sub_le p g (g*f)).trans ?_
  rw [show g-g*f = (1-f)*g by ring,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu) hg)]
  calc
    _ ≤ C*e*g + e*g := add_le_add hp (mul_le_mul_of_nonneg_right hd hg)
    _ = (2*(C+1))*e*(g*(1/2)) := by ring
    _ ≤ _ := by gcongr

/-- Both normalizations give the same uniform relative accuracy. -/
theorem latin_balanced : LatinBalanced := by
  obtain ⟨C,hC,N,hN,hU⟩ := balanced 1 le_rfl
  refine ⟨2*(C+1),by positivity,max N (2^160),by omega,?_⟩
  intro n hn i m x hi he hp hx L h
  have hn' : 0 < n := hN.trans ((le_max_left ..).trans hn)
  have hs : (2:ℝ) ≤ scale n := scale_cut (by norm_num)
    (by exact_mod_cast (show 2^160 ≤ n from (le_max_right ..).trans hn))
  have hd := (valid_equal hn' hi he hp).dim hn'
  obtain ⟨hf,hf',ht⟩ := finite_factor hn' hs hd
  obtain ⟨ha,hb⟩ := hU n ((le_max_left ..).trans hn) i m x hi he hp
    (by simpa using hx) _ (incidence_simple h)
  refine ⟨ha,?_⟩
  have := scale_pos hn'
  rw [div_eq_mul_one_div,correctedTerm]
  rw [div_eq_mul_one_div] at hb
  exact renormalize (e:=1 / scale n ^ 21) (g:=mainTerm n i 1)
    (by unfold mainTerm; positivity) (by positivity) hC.le hb hf hf' ht

end
end BlockLaws.Balance
