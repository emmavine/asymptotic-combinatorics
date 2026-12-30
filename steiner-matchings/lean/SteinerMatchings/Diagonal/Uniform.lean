module

public import SteinerMatchings.Diagonal.Base
public import SteinerMatchings.Diagonal.Coefficients

@[expose] public section

/-! Uniform error estimate by induction on the number of tilted positions. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

theorem Control.step_bound (h : Control v K) (hn : 0 < n) (hs : n ≤ 2*S.card)
    (F : Fin n → ℂ) {G : ℂ} {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ i ∈ S, ‖(n:ℂ) * F i‖ ≤ A)
    (hg : (S.card:ℂ) * G = ∑ i ∈ S, correction v i * F i) :
    (n:ℝ) * ‖(n:ℂ) * G‖ ≤ 2 * (14*K) * A := by
  have he : (n:ℝ) ≤ 2*(S.card:ℝ) := by exact_mod_cast hs
  have hh : (S.card:ℝ) * ‖(n:ℂ)*G‖ ≤ 14*K*A := by
    rw [← Complex.norm_natCast S.card, ← norm_mul, mul_left_comm, hg, mul_sum]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.correction_sum hn S) ha)
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm _ (correction v i), norm_mul]
    exact mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)
  calc
    _ ≤ 2 * (S.card:ℝ) * ‖(n:ℂ) * G‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ = 2 * ((S.card:ℝ) * ‖(n:ℂ)*G‖) := mul_assoc _ _ _
    _ ≤ 2 * (14*K*A) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

theorem unshift {n : ℕ} (hn : 0 < n) {X Y : ℂ} {A B : ℝ}
    (hx : (n:ℝ) * ‖X + Y‖ ≤ A) (hy : ‖Y‖ ≤ B) :
    ‖X‖ ≤ A + B := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := (le_mul_of_one_le_left (norm_nonneg _) hp).trans hx
  simpa only [add_sub_cancel_right] using (norm_sub_le (X+Y) Y).trans (add_le_add he hy)

theorem bound_nonneg (hK : 0 ≤ K) (J k : ℕ) : 0 ≤ bound J K k := by
  induction k with
  | zero => rw [bound, losses]; positivity
  | succ k ih => rw [bound]; positivity

theorem uniform : Uniform := by
  intro J n hn v K h k
  have hn' : 0 < n := by omega
  induction k with
  | zero =>
    intro S hs
    exact h.mixed_zero_bound hn (by omega)
  | succ k ih =>
    intro S hs
    obtain ⟨hl,hu⟩ := size_bounds hn (S := S) (by omega)
    have H (i : Fin n) (hi : i ∈ S) :
        ‖(n:ℂ) * mixed v (S.erase i) k‖ ≤ bound J K k + Real.exp K := by
      have he : (S.erase i)ᶜ.card + k ≤ J := by
        rw [card_compl, Fintype.card_fin, card_erase_of_mem hi]
        rw [card_compl, Fintype.card_fin] at hs
        omega
      exact unshift hn' (ih _ he) (h.target_le hn' _)
    have he := h.step_bound hn' (S := S) (by omega) (fun i => mixed v (S.erase i) k)
      (add_nonneg (bound_nonneg h.nonneg J k) (Real.exp_pos K).le) H
      (mixed_succ hn' v (by omega))
    have hh := add_le_add (ih S (by omega)) he
    rw [bound]
    apply le_trans _ hh
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hc : (n:ℂ) * mixed v S (k+1) + target v S =
        ((n:ℂ) * mixed v S k + target v S) +
        (n:ℂ) * (mixed v S (k+1) - mixed v S k) := by ring
    rw [hc]
    exact norm_add_le _ _

end

end SteinerMatchings.Diagonal
