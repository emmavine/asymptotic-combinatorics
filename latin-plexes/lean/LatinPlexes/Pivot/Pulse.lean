module

public import LatinPlexes.Data

@[expose] public section

/-! A uniform pivot and its moments on distinct slots. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)

namespace Pivot

variable {r : ℕ}

def pulse (a i : Fin r) : ℝ := 1 - if i = a then (r:ℝ) else 0

def spike (a i : Entry r) : ℝ :=
  pulse a.1 i.1 * pulse a.2.1 i.2.1 * pulse a.2.2 i.2.2

def radius (r : ℕ) : ℝ := 1/(2*(r:ℝ)^3)

theorem radius_pos (hr : 1 ≤ r) : 0 < radius r := by
  unfold radius
  positivity

theorem radius_le (hr : 1 ≤ r) : radius r ≤ 1 := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp := one_le_pow₀ h (n:=3)
  unfold radius
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem total (a : Fin r) : ∑ i, pulse a i = 0 := by
  simp [pulse,sum_sub_distrib]

theorem squares (a : Fin r) : ∑ i, pulse a i ^ 2 = (r:ℝ) * (r-1:ℝ) := by
  have hw (i : Fin r) : pulse a i ^ 2 = 1 + if i=a then (r:ℝ)^2-2*r else 0 := by
    unfold pulse
    split <;> ring
  simp only [hw,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true]
  ring

theorem pulse_bound (a i : Fin r) : |pulse a i| ≤ (r:ℝ) := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from Nat.zero_lt_of_lt a.isLt)
  unfold pulse
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem spike_bound (a i : Entry r) : |spike a i| ≤ (r:ℝ)^3 := by
  unfold spike
  rw [abs_mul,abs_mul,pow_succ,pow_two]
  exact mul_le_mul (mul_le_mul (pulse_bound _ _) (pulse_bound _ _)
    (abs_nonneg _) (Nat.cast_nonneg _)) (pulse_bound _ _) (abs_nonneg _) (by positivity)

theorem positive {t : ℝ} (ht : |t| < radius r) (a i : Entry r) :
    1/2 ≤ 1 + t * spike a i := by
  have hr := Nat.zero_lt_of_lt a.1.isLt
  have hl := (lt_div_iff₀ (by positivity : 0 < 2*(r:ℝ)^3)).mp ht
  have hb : |t * spike a i| ≤ |t| * (r:ℝ)^3 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (spike_bound a i) (abs_nonneg _)
  linarith [(abs_le.mp hb).1]

theorem sum_pulse {α : Type*} (S : Finset α) {f : α → Fin r}
    (hf : Set.InjOn f (↑S : Set α)) :
    (∑ a, ∏ x ∈ S, pulse a (f x)) = (r:ℝ)*(1-S.card) := by
  have h (a : Fin r) :
      (∏ x ∈ S, pulse a (f x)) = 1 - if a ∈ S.image f then (r:ℝ) else 0 := by
    split
    next ha =>
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      rw [prod_eq_single_of_mem i hi]
      · simp [pulse]
      · intro j hj hji
        have hn : f j ≠ f i := fun e => hji (hf hj hi e)
        simp [pulse,hn]
    next ha =>
      rw [sub_zero]
      exact prod_eq_one fun i hi => by
        have hn : f i ≠ a := fun e => ha (mem_image.mpr ⟨i,hi,e⟩)
        simp [pulse,hn]
  simp only [h,sum_sub_distrib,← sum_filter]
  rw [show univ.filter (fun a => a ∈ S.image f) = S.image f by ext; simp]
  simp [card_image_of_injOn hf]
  ring

end Pivot

end

end LatinPlexes
