module

public import SteinerMaxima.Rank.Scope
public import SteinerMaxima.Prices.Conclusion

@[expose] public section

/-! A common range for the cutoff, the defect and the order. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Rank

namespace Decay

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ α : ℝ} {d m k j i l : ℕ} {H : Site n}

def cap : ℝ := 1/10^250

theorem cap_pos : 0 < cap := by norm_num [cap]

lemma cap_small : cap ≤ 1/100 := by norm_num [cap]

def funds (n j : ℕ) (τ : ℝ) := 8+4*(j:ℝ)+n*τ

structure Range (n d k h : ℕ) (α τ : ℝ) : Prop where
  large : (10:ℝ)^510 ≤ n
  lo : 3 ≤ d
  hi : d ≤ 4
  cover : d*k+h=n
  cut : h ≤ 8
  positive : 0 < α
  thin : α ≤ cap
  pos : 0 ≤ τ
  near : τ ≤ cap

variable {h : ℕ}

lemma Range.posn (p : Range n d k h α τ) : 0 < (n:ℝ) :=
  lt_of_lt_of_le (by positivity) p.large

lemma Range.size (p : Range n d k h α τ) : (100:ℝ) ≤ n :=
  le_trans (by rw [show (100:ℝ) = 10^2 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by decide)) p.large

lemma Range.count (p : Range n d k h α τ) : 100 ≤ n := by exact_mod_cast p.size

lemma Range.le (p : Range n d k h α τ) : k ≤ n := by
  have := Nat.mul_le_mul_right k p.lo
  have := p.cover
  omega

lemma Range.height (p : Range n d k h α τ) : τ ≤ 1 := p.near.trans (cap_small.trans (by norm_num))

lemma Range.floor (p : Range n d k h α τ) :
    (⌊α*n⌋₊:ℝ) ≤ cap * n := by
  have := p.positive
  exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right p.thin (by positivity))

lemma Range.width (p : Range n d k h α τ) :
    100 * ⌊α*n⌋₊ ≤ n := by
  have : (⌊α*n⌋₊:ℝ) ≤ 1/100 * n :=
    p.floor.trans (mul_le_mul_of_nonneg_right cap_small (by positivity))
  have hl : (100:ℝ)*⌊α*n⌋₊ ≤ n := by linarith
  exact_mod_cast hl

lemma Range.slack (p : Range n d k h α τ) (hj : 2*j ≤ ⌊α*n⌋₊) :
    (n:ℝ)/10 ≤ ((k-j:ℕ):ℝ) := by
  have := Nat.mul_le_mul_right k p.hi
  have := p.cover
  have := p.cut
  have := p.count
  have := p.width
  have hc : n ≤ 10*(k-j) := by omega
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<10),mul_comm]
  exact_mod_cast hc

lemma Range.money (p : Range n d k h α τ) (hj : 2*j ≤ ⌊α*n⌋₊) :
    Budget n (funds n j τ) := by
  have hv := p.pos
  refine ⟨p.large,by unfold funds; positivity,?_⟩
  have hj' : 2*(j:ℝ) ≤ (⌊α*n⌋₊:ℝ) := by exact_mod_cast hj
  have hc := hj'.trans p.floor
  have hs := mul_le_mul_of_nonneg_left p.near (Nat.cast_nonneg n)
  unfold funds
  unfold cap at hc hs
  have hl : (10:ℝ)^250 ≤ n := le_trans (pow_le_pow_right₀ (by norm_num) (by decide)) p.large
  linarith only [hc,hs,hl]

end Decay

end

end SteinerMaxima
