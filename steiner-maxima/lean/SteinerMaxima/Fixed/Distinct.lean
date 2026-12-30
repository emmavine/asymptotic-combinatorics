module

public import SteinerMaxima.Fixed.Clean

@[expose] public section

/-! Two constraints or at least one mark on a distinct word. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations

namespace Fixed

variable {n : ℕ}
variable {u : Phase n} {F : Field n} {L : ℕ} {C E : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z : Fin n}

lemma Small.two_loss (h : Small u F L C E) (hd : x ≠ y) (hy : y ∉ l)
    (hl : H.card + (x::y::l).length ≤ L) :
    ‖act (D u) (x::y::l) F H ∅ - (-u x) * act (D u) (y::l) F H {x}‖ ≤
      2 * Shift.loss u H x * (2 * 3^l.length * (Shift.loss u H y * C + E)) := by
  have hh := card_insert_le x H
  simp only [List.length_cons] at hl
  have hy' : Shift.loss u (insert x H) y = Shift.loss u H y := by
    simp [Shift.loss, Ne.symm hd]
  refine single_loss (h.phase x) (h.fresh.word (y::l)) (word_compatible u h.compatible (y::l))
    (notMem_empty _) (h.single hy (by simp only [List.length_cons]; omega)) ?_
  rw [← hy']
  exact h.single hy (by simp only [List.length_cons]; omega)

lemma Small.distinct (h : Small u F L C E) (hc : (x::y::l).Nodup)
    (hl : H.card + (x::y::l).length ≤ L) (hk : l.length ≤ 2) :
    ‖act (D u) (x::y::l) F H ∅ - U u (x::y::l) * F H (x::y::l).toFinset‖ ≤
      500 * (Shift.loss u H x * Shift.loss u H y * C + losses u H (x::y::l) * E) := by
  obtain ⟨hx, h₀⟩ := List.nodup_cons.mp hc
  have h₁ := h.two_loss (by intro he; exact hx (by simp [he])) (List.nodup_cons.mp h₀).1 hl
  have hc' : Clear {x} (y::l) := by
    refine ⟨h₀, fun z hz => ?_⟩
    simpa using show z ≠ x from fun he => hx (he ▸ hz)
  have he := h.clean (H:=H) hc' (singleton_nonempty _) (by
    simp only [List.length_cons] at hl
    simp only [card_singleton, List.length_cons]; omega)
  rw [union_singleton] at he
  rw [U_cons, mul_assoc, List.toFinset_cons]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((-u x) * act (D u) (y::l) F H {x}) _).trans ?_
  rw [← mul_sub, norm_mul, norm_neg]
  refine (add_le_add h₁ (mul_le_mul (h.phase x) he (norm_nonneg _) (by norm_num))).trans ?_
  have hx₀ := loss_nonneg u H x
  have hy₀ := loss_nonneg u H y
  have h₀' := losses_nonneg u H (y::l)
  have hE := h.pos
  have hC := h.nonneg
  have r : 3^l.length ≤ (9:ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk).trans (by norm_num)
  have r' : 6^(y::l).length ≤ (216:ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) (show (y::l).length ≤ 3 by simp; omega)).trans
      (by norm_num)
  rw [losses_cons u H x (y::l)]
  linarith only [mul_le_mul_of_nonneg_right r
      (show 0 ≤ Shift.loss u H x * (Shift.loss u H y * C + E) by positivity),
    mul_le_mul_of_nonneg_right r' (show 0 ≤ losses u H (y::l) * E by positivity),
    show 0 ≤ Shift.loss u H x * Shift.loss u H y * C by positivity,
    show 0 ≤ Shift.loss u H x * E by positivity, show 0 ≤ losses u H (y::l) * E by positivity]

end Fixed

end

end SteinerMaxima
