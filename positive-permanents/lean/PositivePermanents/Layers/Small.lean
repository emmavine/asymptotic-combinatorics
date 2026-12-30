module

public import PositivePermanents.Layers.Power

@[expose] public section

/-! An admissible array of small permanent at every large order. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema Real

namespace Layers

variable {d n : ℕ} [NeZero n] {a : Labels d n (ZMod n)} {p : ℝ}

omit [NeZero n] in
theorem small (hd : 0 < d) (hn : 4 ≤ n)
    (hu : ∀ w : Weights d n, Polystochastic w → normalized w n ≤ 2*n) :
    ∃ w : Weights d n, Polystochastic w ∧ 1-2/√(n:ℝ) ≤ density w ∧
      normalized w n ≤ 1024/n := by
  have hn' : 0 < n := by omega
  by_cases hx : Odd d ∧ Even n
  · obtain ⟨w,hw,hf,hz⟩ := Cyclic.vanishing hx.1 hn' hx.2
    exact ⟨w,hw,by rw [hf]; exact sub_le_self _ (by positivity),by rw [hz]; positivity⟩
  let _ : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨a,ha⟩ := Cyclic.labels d (show n = n*1 by simp)
  have hb : balance a = 0 := by
    rw [balance_of_regular ha,one_smul]
    rcases Nat.even_or_odd d with he | ho
    · exact PerfectCovers.Groups.even_multiple he _
    have hn₁ : Odd n := Nat.not_even_iff_odd.mp (fun h => hx ⟨ho,h⟩)
    rw [PerfectCovers.Groups.odd_total (by rwa [ZMod.card]),smul_zero]
  let p := 1/√(n:ℝ)
  obtain ⟨hp,hpow⟩ := small_power hn
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hp₁ : p ≤ 1 := by unfold p; linarith
  refine ⟨blend a p,blend_valid ha hp₀ hp₁,?_,?_⟩
  · simpa only [p,← mul_div_assoc,mul_one] using density_blend hd ha hp₀ hp₁
  rw [split_value hb (by omega)]
  have he (y) := hu _ (sheet_valid ha y)
  have ht (x : ℝ) (hv : x ≤ 256/(n:ℝ)^2) (y) :
      x * normalized (sheet a y) n ≤ 512/n := by
    refine (mul_le_mul hv (he y) (Noise.nonnegative (sheet_valid ha y)) (by positivity)).trans_eq ?_
    field_simp
    ring
  exact (add_le_add (ht _ (power hn') 0) (ht _ hpow 1)).trans_eq (by ring)

end Layers

end

end PositivePermanents
