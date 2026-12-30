module

public import SteinerMatchings.Signs.Reduction

@[expose] public section

/-! Variance and the first three centered terms. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {τ η V : ℝ} {μ : ℂ} {w : Fin n → ℂ} {q : Word d n → ℝ}

/-- The fluctuation around a fixed center. -/
def fluct (w : Fin n → ℂ) (μ : ℂ) (z : Fin n) : ℂ := w z - μ

structure Centered (w : Fin n → ℂ) (μ : ℂ) (V τ : ℝ) : Prop where
  unit : ∀ z, ‖w z‖ = 1
  norm : ‖μ‖ ≤ 1
  sum_zero : ∑ z, fluct w μ z = 0
  sum_sq : ∑ z, ‖fluct w μ z‖^2 = (n : ℝ) * V
  eq : V = 1 - ‖μ‖^2
  nonneg : 0 ≤ V
  small : 2 * V ≤ τ^2

theorem variance_sum (hw : ∀ z, ‖w z‖ = 1) (hm : (n : ℂ) * μ = ∑ z, w z) :
    ∑ z, ‖fluct w μ z‖^2 = (n : ℝ) * (1 - ‖μ‖^2) := by
  have hc : ∑ z, (w z * conj μ).re = (n : ℝ) * ‖μ‖^2 := by
    rw [← Complex.re_sum, ← sum_mul, ← hm, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have he (z : Fin n) : ‖fluct w μ z‖^2 = 1 + ‖μ‖^2 - 2 * (w z * conj μ).re := by
    rw [fluct, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hw, one_pow]
  simp only [he, sum_sub_distrib, ← mul_sum, hc, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem centered_exists (h : Scale d n τ η) (hw : ∀ z, ‖w z‖ = 1)
    (hs : (1 - η) * n ≤ ‖∑ z, w z‖) : ∃ μ V, Centered w μ V τ := by
  have hn := h.npos
  have hn' : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := h.size; have := h.dim; omega)
  let m := (∑ z, w z) / (n : ℂ)
  have he : (n : ℂ) * m = ∑ z, w z := mul_div_cancel₀ _ hn'
  have hnrm : (n : ℝ) * ‖m‖ = ‖∑ z, w z‖ := by rw [← he, norm_mul]; simp
  have hm : ‖m‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ hn
    rw [hnrm, mul_one]
    exact (norm_sum_le _ _).trans_eq (by simp [hw])
  have hl : 1 - η ≤ ‖m‖ := by
    apply le_of_mul_le_mul_left _ hn
    rw [hnrm, mul_comm]
    exact hs
  refine ⟨m, 1 - ‖m‖^2, hw, hm, ?_, variance_sum hw he, rfl, ?_, ?_⟩
  · simp [fluct, sum_sub_distrib, he]
  · nlinarith [norm_nonneg m]
  · nlinarith [h.eta_square, h.eta_pos, sq_nonneg (1 - ‖m‖)]

namespace Centered

variable (c : Centered w μ V τ) (h : Scale d n τ η) (hq : DistinctLaw q)

include c h hq

theorem slot_zero (a : Fin d) : cav q (fun x => fluct w μ (x a)) = 0 := by
  have hn : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := h.size; have := h.dim; omega)
  have hh := cav_slot hq h.dn (by have := h.dim; omega) a (fluct w μ)
  rw [c.sum_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hn

theorem slot_sq (a : Fin d) : av q (fun x => ‖fluct w μ (x a)‖^2) = V := by
  apply mul_left_cancel₀ h.npos.ne'
  exact (av_slot hq h.dn (by have := h.dim; omega) a (fun z => ‖fluct w μ z‖^2)).trans c.sum_sq

theorem pair (a b : Fin d) (hab : a ≠ b) :
    ‖cav q (fun x => fluct w μ (x a) * fluct w μ (x b))‖ ≤ τ * V := by
  have hn : (0 : ℝ) < (n : ℝ) - 1 := by linarith [h.n4]
  have hh := cav_pair hq h.dn (by have := h.dim; omega) a b hab (fluct w μ) (fluct w μ)
  have hc : ‖(n : ℂ) - 1‖ = (n : ℝ) - 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
  apply le_of_mul_le_mul_left _ hn
  rw [← hc, ← norm_mul, hh, c.sum_zero, hc]
  calc
    _ ≤ av q (fun x => ‖fluct w μ (x a) * (0 - fluct w μ (x a))‖) := norm_cav_le hq _
    _ = V := by simpa [norm_mul, sq] using c.slot_sq h hq a
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left c.nonneg h.large

theorem pair_sq (a b : Fin d) (hab : a ≠ b) :
    av q (fun x => ‖fluct w μ (x a)‖^2 * ‖fluct w μ (x b)‖^2) ≤ 2 * V^2 := by
  let f := fun z => ‖fluct w μ z‖^2
  have hn : (0 : ℝ) < (n : ℝ) - 1 := by linarith [h.n4]
  have hh := av_pair hq h.dn (by have := h.dim; omega) a b hab f f
  have hs : ∑ z, f z = (n : ℝ) * V := c.sum_sq
  apply le_of_mul_le_mul_left _ hn
  change ((n : ℝ) - 1) * av q (fun x => f (x a) * f (x b)) ≤ _
  rw [hh, hs]
  calc
    _ ≤ av q (fun x => ((n : ℝ) * V) * f (x a)) := by
      apply av_mono hq
      intro x
      nlinarith [sq_nonneg (f (x a))]
    _ = ((n : ℝ) * V) * V := by rw [av_mul, show av q (fun x => f (x a)) = V from c.slot_sq h hq a]
    _ ≤ _ := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) - 2 by linarith [h.n4]) (sq_nonneg V)]

theorem triple (a b l : Fin d) (hab : a ≠ b) :
    av q (fun x => ‖fluct w μ (x a)‖ * ‖fluct w μ (x b)‖ * ‖fluct w μ (x l)‖) ≤ 2 * τ * V := by
  let f := fun z => ‖fluct w μ z‖
  apply le_of_mul_le_mul_left _ h.pos
  rw [← av_mul]
  calc
    _ ≤ av q (fun x => f (x a)^2 * f (x b)^2 + τ^2 * f (x l)^2) := by
      apply av_mono hq
      intro x
      change τ * (f (x a) * f (x b) * f (x l)) ≤ _
      nlinarith [sq_nonneg (f (x a) * f (x b) - τ * f (x l)),
        sq_nonneg (f (x a) * f (x b)), sq_nonneg (τ * f (x l))]
    _ ≤ 2 * V^2 + τ^2 * V := by
      rw [av_add, av_mul, show av q (fun x => f (x l)^2) = V from c.slot_sq h hq l]
      exact add_le_add_left (c.pair_sq h hq a b hab) _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right c.small c.nonneg]

end Centered

end

end SteinerMatchings.Signs
