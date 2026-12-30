module

public import SteinerMaxima.Pinned.Advance

@[expose] public section

/-! A uniform estimate on fields with at least three requirements. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed

namespace Pinned

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z p q : Fin n} {a : Tail n}

variable {T τ : ℝ} {j A : ℕ}

def amount (A : ℕ) (T : ℝ) : ℝ :=
  2^A * (1+(10^240+10^66*T)*ceiling) * Real.exp (room T)

lemma amount_nonneg (A : ℕ) (h : 0 ≤ T) : 0 ≤ amount A T := by
  have := ceiling_pos
  unfold amount
  positivity

lemma small (ht : Centered u t) (hm : Control u t τ) (h : Budget n T)
    (hT : (A:ℝ)+n*τ ≤ T) (hL : L+4*j ≤ A) :
    Small u (Y u t j) L (amount A T) (amount A T/n) := by
  have hn := amount_nonneg A h.nonneg
  have hr := h.radius_pos
  have he := ceiling_pos
  have hc : 0 ≤ (10:ℝ)^240+10^66*T := by have := h.nonneg; positivity
  have h₀ : ∀ i : ℕ, 0 ≤ i → i ≤ 0+4*j → ‖(1 : ℕ → ℂ) i‖ ≤ 1 := by simp
  have h₁ (H S : Site n) (hl : H.card+S.card ≤ L) :
      ((H.card+S.card+4*j : ℕ):ℝ)+n*τ ≤ T :=
    (add_le_add_left (Nat.cast_le.mpr (by omega : H.card+S.card+4*j ≤ A)) _).trans hT
  have h₂ : level T j 1 ≤ Real.exp (room T) := by
    simpa using level_fixed h.nonneg (by norm_num : (0:ℝ) ≤ 1) j
  have h₃ := level_nonneg h.nonneg (by norm_num : (0:ℝ) ≤ 1) j
  refine ⟨X_fresh u t 1 j 0, X_compatible u t 1 j 0, hm.bounded, hn, by positivity, ?_, ?_⟩
  · intro H S hl
    have hu := (recurrence ht 1).term hm h (by norm_num : (0:ℝ) ≤ 1) (h₁ H S hl) h₀
    refine hu.trans (mul_le_mul ?_ h₂ h₃ ?_)
    · refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show H.card ≤ A by omega)).trans ?_
      apply le_mul_of_one_le_right (by positivity)
      exact le_add_of_nonneg_right (by positivity)
    · positivity
  · intro H S hs hl
    have hu := (recurrence ht 1).term_mark hm h (by norm_num : (0:ℝ) ≤ 1) (h₁ H S hl) h₀ hs
    refine hu.trans ((mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show H.card ≤ A by omega)) (mul_le_mul_of_nonneg_left h₂ (by positivity :
      0 ≤ radius n T * ceiling)) (by positivity) (by positivity)).trans ?_)
    unfold amount radius
    rw [show (2:ℝ)^A * (((10^240+10^66*T) / n * ceiling) * Real.exp (room T)) =
      (2^A * ((10^240+10^66*T) * ceiling) * Real.exp (room T)) / n by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
      (Real.exp_pos _).le) (by positivity)

lemma prev_small (ht : Centered u t) (hm : Control u t τ) (h : Budget n T)
    (hT : (A:ℝ)+n*τ ≤ T) (hL : L+4*j ≤ A) (I : Site n) (hi : I.card ≤ L) :
    ‖prev u t j I ∅‖ ≤ amount A T := by
  cases j with
  | zero => simpa [prev] using amount_nonneg A h.nonneg
  | succ j =>
    exact (small ht hm h hT (L:=L) (j:=j) (by omega)).plain I ∅ (by simpa)

def price (C T : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => increase C T (price C T j)

lemma price_nonneg (hc : 0 ≤ C) (ht : 0 ≤ T) (j : ℕ) : 0 ≤ price C T j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [price, increase]; positivity

theorem resolve (ht : Centered u t) (hm : Control u t τ) (hf : FourBound t) (h : Budget n T)
    (hT : (A:ℝ)+n*τ ≤ T) (hL : L+4*j ≤ A) :
    Resolved t (Y u t j) (prev u t j) L (price (amount A T) T j/(n:ℝ)^2) := by
  induction j generalizing L with
  | zero =>
    simp only [Y_zero, price, zero_div]
    refine ⟨le_rfl, ?_, ?_⟩
    · intro H S hs _
      have he : S ≠ ∅ := by intro he; simp [he] at hs
      simp [initial,he]
    · intros
      simp [initial,prev]
  | succ j ih =>
    have hL' : L+4+4*j ≤ A := by omega
    have hz : (L:ℝ) + n*τ ≤ T :=
      (add_le_add_left (Nat.cast_le.mpr (by omega : L ≤ A)) _).trans hT
    exact advance (small ht hm h hT hL') (prev_small ht hm h hT hL')
      (ih hL') ht hm hf hz (price_nonneg (amount_nonneg A h.nonneg) h.nonneg j)

end Pinned

end

end SteinerMaxima
