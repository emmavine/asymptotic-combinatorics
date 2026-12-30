module

public import SteinerMaxima.Fixed.Small

@[expose] public section

/-! Approximation on distinct letters and the singleton estimate. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations

namespace Fixed

variable {n : ℕ}
variable {u : Phase n} {F : Field n} {L : ℕ} {C E : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z : Fin n}

lemma norm_split (a b : ℂ) : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by
  simpa only [sub_add_cancel] using norm_add_le (a-b) b

lemma single_loss (hu : ‖u x‖ ≤ 2) (hf : Fresh u F) (hk : Compatible F)
    (hx : x ∉ S) {A : ℝ} (h : ‖F H S‖ ≤ A) (h' : ‖F (insert x H) S‖ ≤ A) :
    ‖D u x F H S - (-u x) * F H (insert x S)‖ ≤ 2 * loss u H x * A := by
  have ha := (norm_nonneg _).trans h
  have hL := loss_nonneg u H x
  have hb := abs_nonneg (delta u x)
  by_cases hh : x ∈ H
  · rw [D_apply, N_apply, if_pos hh, hk H (insert x S) x hh (mem_insert_self _ _),
      mul_zero, sub_zero, zero_sub, norm_neg, norm_mul]
    exact mul_le_mul (hu.trans (by unfold loss; split <;> linarith)) h (norm_nonneg _) (by positivity)
  rw [hf.eval hh hx, neg_mul, sub_neg_eq_add, sub_add_cancel, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul (by unfold loss; split <;> linarith) h' (norm_nonneg _) (by positivity)

lemma Small.loss (h : Small u F L C E) (hx : x ∉ S)
    (hl : H.card + S.card + (x::l).length ≤ L) :
    ‖act (D u) (x::l) F H S - (-u x) * act (D u) l F H (insert x S)‖ ≤
      2 * Shift.loss u H x * (3^l.length * C) := by
  have hh := card_insert_le x H
  simp only [List.length_cons] at hl
  exact single_loss (h.phase x) (h.fresh.word l) (word_compatible u h.compatible l)
    hx (h.raw (by omega)) (h.raw (by omega))

lemma Small.surviveLoss (h : Small u F L C E) (hx : x ∉ S)
    (hl : H.card + S.card + (x::l).length ≤ L) (hz : z ∈ S) (hn : z ∉ l) :
    ‖act (D u) (x::l) F H S - (-u x) * act (D u) l F H (insert x S)‖ ≤
      2 * Shift.loss u H x * (3^l.length * E) := by
  have hh := card_insert_le x H
  simp only [List.length_cons] at hl
  exact single_loss (h.phase x) (h.fresh.word l) (word_compatible u h.compatible l)
    hx (h.survive (by omega) hz hn) (h.survive (by omega) hz hn)

lemma Small.single (h : Small u F L C E) (hx : x ∉ l)
    (hl : H.card + (x::l).length ≤ L) :
    ‖act (D u) (x::l) F H ∅‖ ≤ 2 * 3^l.length * (Shift.loss u H x * C + E) := by
  have h₁ := h.loss (S:=∅) (x:=x) (l:=l) (H:=H) (by simp) (by simpa using hl)
  have h₂ := h.survive (l:=l) (H:=H) (S:={x}) (by
    simp only [List.length_cons] at hl
    simp only [card_singleton]; omega) (mem_singleton_self x) hx
  refine (norm_split _ ((-u x) * act (D u) l F H {x})).trans ?_
  rw [norm_mul, norm_neg]
  refine (add_le_add h₁ (mul_le_mul (h.phase x) h₂ (norm_nonneg _) (by norm_num))).trans ?_
  exact le_of_eq (by ring)

lemma Small.clean (h : Small u F L C E) (hc : Clear S l) (hs : S.Nonempty)
    (hl : H.card + S.card + l.length ≤ L) :
    ‖act (D u) l F H S - U u l * F H (l.toFinset ∪ S)‖ ≤
      6^l.length * losses u H l * E := by
  induction l generalizing S with
  | nil => simp [U, losses]
  | cons x l ih =>
    obtain ⟨hx, h₀, h₁⟩ := hc.split
    obtain ⟨z,hz⟩ := hs
    have h₂ := h.surviveLoss hx hl hz (fun hm => h₀.2 z hm hz)
    have h₃ := card_insert_le x S
    simp only [List.length_cons] at hl
    have h₄ := ih h₁ (insert_nonempty x S) (by omega)
    rw [U_cons, mul_assoc, List.toFinset_cons, insert_union, ← union_insert]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((-u x) * act (D u) l F H (insert x S)) _).trans ?_
    rw [← mul_sub, norm_mul, norm_neg]
    refine (add_le_add h₂ (mul_le_mul (h.phase x) h₄ (norm_nonneg _) (by norm_num))).trans ?_
    rw [losses_cons, List.length_cons, pow_succ']
    have hx₀ := loss_nonneg u H x
    have h₀' := losses_nonneg u H l
    have hE := h.pos
    have hr := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 6) l.length
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ Shift.loss u H x * E by positivity),
      show 0 ≤ 6^l.length * Shift.loss u H x * E by positivity,
      show 0 ≤ 6^l.length * losses u H l * E by positivity]

end Fixed

end

end SteinerMaxima
