module

public import SteinerMaxima.Shift.Pin

@[expose] public section

/-! Fixed numerical margins for the two induction steps. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift

namespace Prices

variable {n : ℕ}

def boost : ℝ := 10^48
def ceiling : ℝ := 10^15
def decay : ℝ := 1/1024
def radius (n : ℕ) (T : ℝ) : ℝ := (10^240+10^66*T)/(n:ℝ)
def room (T : ℝ) : ℝ := 10^260+T/100

structure Budget (n : ℕ) (T : ℝ) : Prop where
  large : (10:ℝ)^510 ≤ n
  nonneg : 0 ≤ T
  small : 10^245 * T ≤ n

theorem boost_ge : 1 ≤ boost := by norm_num [boost]
theorem boost_pos : 0 < boost := lt_of_lt_of_le zero_lt_one boost_ge
theorem ceiling_pos : 0 < ceiling := by norm_num [ceiling]
theorem decay_pos : 0 < decay := by norm_num [decay]
theorem room_pos {T : ℝ} (ht : 0 ≤ T) : 0 < room T := by unfold room; positivity

variable {T U : ℝ}

theorem Budget.pos (h : Budget n T) : 0 < (n:ℝ) :=
  lt_of_lt_of_le (by positivity) h.large

theorem Budget.order (h : Budget n T) : 0 < n := by exact_mod_cast h.pos

theorem Budget.radius_pos (h : Budget n T) : 0 < radius n T := by
  have := h.pos
  have ht := h.nonneg
  unfold radius
  positivity

theorem Budget.radius_eq (h : Budget n T) :
    (n:ℝ) * radius n T = 10^240 + 10^66*T :=
  mul_div_cancel₀ _ h.pos.ne'

set_option maxHeartbeats 600000 in
theorem Budget.radius_le (h : Budget n T) : radius n T * ceiling ≤ 1 := by
  rw [radius,div_mul_eq_mul_div,div_le_iff₀ h.pos,ceiling]
  have h₁ := h.small
  have h₂ := h.large
  rw [show (510:ℕ) = 255+255 by decide,pow_add] at h₂
  norm_num at h₁ ⊢
  rw [show (10:ℝ)^255 = 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num] at h₂
  linarith only [h₁,h₂,h.nonneg]

theorem Budget.cover (h : Budget n T) {s : ℕ} (hs : 1+(s:ℝ) ≤ T) :
    10^230 * (penalties (radius n T) ceiling s * (1+(s:ℝ))) ≤ n * radius n T := by
  unfold penalties
  split_ifs with hsmall
  · have hs' : (s:ℝ) ≤ 3 := by exact_mod_cast hsmall
    rw [h.radius_eq]
    linarith only [hs',h.nonneg]
  · have e := mul_le_mul_of_nonneg_left hs h.radius_pos.le
    have d := mul_le_mul_of_nonneg_left h.small h.radius_pos.le
    rw [ceiling]
    linarith only [e,d]

set_option maxHeartbeats 1200000 in
theorem Budget.free (h : Budget n T) (hu : 0 ≤ U) (hu' : U ≤ 10*T) :
    400 * (100000 / (n:ℝ) * (U * U) + 200000 * U/boost +
      n*100000*(radius n T*ceiling/boost^2)) +
      (4*boost)^4 * 200000 ≤ decay * room T := by
  have u2 : U*U ≤ 100 * (n:ℝ) * T / 10^245 := by
    have ht := mul_le_mul_of_nonneg_right h.small h.nonneg
    have hu₂ := mul_self_le_mul_self hu hu'
    linarith only [ht,hu₂]
  have hdiv : 100000 / (n:ℝ) * (U*U) ≤ 100000 * (100*T/10^245) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ h.pos]
    linarith only [u2]
  rw [boost,ceiling,decay,room]
  have he := h.radius_eq
  rw [show (260:ℕ) = 130+130 by decide,pow_add]
  norm_num at hdiv he ⊢
  linarith only [hdiv,he,h.nonneg,hu']

set_option maxHeartbeats 1600000 in
theorem Budget.pin (h : Budget n T) (hu : U ≤ 10*T)
    {s : ℕ} (hs : 1 + (s:ℝ) ≤ T) {g : ℝ} (hg : 1 ≤ g) :
    8*boost * ((4000 * (100000 / (n:ℝ) * U) +
      100000 * (400 * (radius n T*ceiling)/boost^2)) +
      (2/boost) * radius n T * (g / 1000000) +
      (4*boost)^3 * penalties (radius n T) ceiling s * (100000*(1+(s:ℝ))/n)) ≤
      decay * (radius n T * g) := by
  have hcov := h.cover hs
  have hg' := mul_le_mul_of_nonneg_left hg (mul_pos h.pos h.radius_pos).le
  have hu₁ : (n:ℝ) * (100000 / n * U) = 100000 * U := by
    rw [← mul_assoc, mul_div_cancel₀ _ h.pos.ne']
  have hu₂ : (n:ℝ) * (100000*(1+(s:ℝ))/n) = 100000*(1+(s:ℝ)) :=
    mul_div_cancel₀ _ h.pos.ne'
  apply (mul_le_mul_iff_right₀ h.pos).mp
  have c := congrArg (fun z : ℝ => penalties (radius n T) ceiling s * z) hu₂
  unfold boost decay ceiling
  unfold ceiling at c hcov
  have he := h.radius_eq
  simp only [show (10:ℝ)^15 = 1000000000000000 by norm_num] at c
  norm_num at hcov he hg' hu₁ ⊢
  linarith only [hu, he, hg', h.nonneg, hcov, c, hu₁]

end Prices

end

end SteinerMaxima
