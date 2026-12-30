module

public import SteinerMatchings.Signs.Centered

@[expose] public section

/-! Two inductions control the contribution of the centered terms. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {τ η V : ℝ} {μ : ℂ} {w : Fin n → ℂ} {q : Word d n → ℝ}

/-- The product of phases on the selected slots. -/
def phaseProd (w : Fin n → ℂ) (s : Finset (Fin d)) (x : Word d n) : ℂ :=
  ∏ i ∈ s, w (x i)

theorem phaseProd_unit (hw : ∀ z, ‖w z‖ = 1) (s : Finset (Fin d)) (x : Word d n) :
    ‖phaseProd w s x‖ = 1 := by
  simp [phaseProd, norm_prod, hw]

theorem split_product (q : Word d n → ℝ) (w : Fin n → ℂ) (μ : ℂ)
    (F : Word d n → ℂ) (l : Fin d) (s : Finset (Fin d)) (hl : l ∉ s) :
    ‖cav q (fun x => F x * phaseProd w (insert l s) x)‖ ≤
      ‖μ‖ * ‖cav q (fun x => F x * phaseProd w s x)‖ +
      ‖cav q (fun x => F x * fluct w μ (x l) * phaseProd w s x)‖ := by
  have he (x : Word d n) : F x * phaseProd w (insert l s) x =
      μ * (F x * phaseProd w s x) + F x * fluct w μ (x l) * phaseProd w s x := by
    rw [phaseProd, prod_insert hl, fluct, phaseProd]
    ring
  simp only [he, cav_add, cav_mul]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul])

namespace Centered

variable (c : Centered w μ V τ) (h : Scale d n τ η) (hq : DistinctLaw q)

include c h hq

theorem two_fluctuations (a b : Fin d) (hab : a ≠ b) (s : Finset (Fin d)) :
    ‖cav q (fun x => fluct w μ (x a) * fluct w μ (x b) * phaseProd w s x)‖ ≤
      (1 + 2 * (s.card : ℝ)) * τ * V := by
  induction s using Finset.induction_on with
  | empty => simpa [phaseProd] using c.pair h hq a b hab
  | @insert l s hl ih =>
    apply (split_product q w μ (fun x => fluct w μ (x a) * fluct w μ (x b)) l s hl).trans
    have hc : ‖cav q (fun x => fluct w μ (x a) * fluct w μ (x b) *
        fluct w μ (x l) * phaseProd w s x)‖ ≤ 2 * τ * V := by
      apply (norm_cav_le hq _).trans
      simpa only [norm_mul, phaseProd_unit c.unit, mul_one] using c.triple h hq a b l hab
    have hh := add_le_add (le_trans (mul_le_of_le_one_left (norm_nonneg _) c.norm) ih) hc
    exact hh.trans_eq (by rw [card_insert_of_notMem hl, Nat.cast_add, Nat.cast_one]; ring)

theorem one_fluctuation (a : Fin d) (s : Finset (Fin d)) (ha : a ∉ s) :
    ‖cav q (fun x => fluct w μ (x a) * phaseProd w s x)‖ ≤ (s.card : ℝ)^2 * τ * V := by
  induction s using Finset.induction_on with
  | empty => simp [phaseProd, c.slot_zero h hq a]
  | @insert l s hl ih =>
    have hne : a ≠ l := fun he => ha (he ▸ mem_insert_self _ _)
    have hnot : a ∉ s := fun ha' => ha (mem_insert_of_mem ha')
    apply (split_product q w μ (fun x => fluct w μ (x a)) l s hl).trans
    have hh := add_le_add (le_trans (mul_le_of_le_one_left (norm_nonneg _) c.norm) (ih hnot))
      (c.two_fluctuations h hq a l hne s)
    exact hh.trans_eq (by rw [card_insert_of_notMem hl, Nat.cast_add, Nat.cast_one]; ring)

theorem product_bound :
    ‖cav q (phaseProd w univ)‖ ≤ ‖μ‖ + (d : ℝ)^2 * τ * V := by
  let a : Fin d := ⟨0, by have := h.dim; omega⟩
  let s := univ.erase a
  have hnot : a ∉ s := notMem_erase _ _
  have hs : insert a s = univ := insert_erase (mem_univ a)
  have he : ‖cav q (phaseProd w s)‖ ≤ 1 := by
    apply (norm_cav_le hq _).trans_eq
    simp only [phaseProd_unit c.unit, av_const hq]
  have hp := split_product q w μ (fun _ => 1) a s hnot
  simp only [hs, one_mul] at hp
  apply hp.trans
  refine add_le_add (mul_le_of_le_one_right (norm_nonneg _) he) ?_
  apply (c.one_fluctuation h hq a s hnot).trans
  have hs' : (s.card : ℝ) ≤ d := by
    exact_mod_cast (show s.card ≤ d by simpa using card_le_univ s)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs' 2) h.pos.le) c.nonneg

end Centered

/-- Squaring a unit complex number costs at most four times the original squared error. -/
theorem square_real_lower {z : ℂ} (hz : ‖z‖ = 1) :
    1 - 2 * ‖z - 1‖^2 ≤ (z^2).re := by
  have h1 : ‖z^2‖ = 1 := by rw [norm_pow, hz, one_pow]
  have h2 : ‖z^2 - 1‖ ≤ ‖z - 1‖ * 2 := by
    rw [show z^2 - 1 = (z - 1) * (z + 1) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (by rw [hz, norm_one]; norm_num))
      (norm_nonneg _)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one h1] at h3
  nlinarith

theorem product_lower {φ : Fin n → ℂ} (hφ : ∀ z, ‖φ z‖ = 1) (hq : DistinctLaw q) :
    1 - 2 * av q (fun x => ‖phaseProd φ univ x - 1‖^2) ≤
      ‖cav q (phaseProd (fun z => φ z ^ 2) univ)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [cav_re]
  calc
    _ = av q (fun x => 1 - 2 * ‖phaseProd φ univ x - 1‖^2) := by
      rw [av_sub, av_const hq, av_mul]
    _ ≤ _ := ?_
  apply av_mono hq
  intro x
  simpa only [phaseProd, prod_pow] using square_real_lower (phaseProd_unit hφ univ x)

theorem variance_bound {φ : Fin n → ℂ} (h : Scale d n τ η) (hq : DistinctLaw q)
    (hφ : ∀ z, ‖φ z‖ = 1) (c : Centered (fun z => φ z ^ 2) μ V τ) :
    V ≤ 8 * av q (fun x => ‖phaseProd φ univ x - 1‖^2) := by
  have he := (product_lower hφ hq).trans (c.product_bound h hq)
  have hs := mul_le_mul_of_nonneg_right h.small c.nonneg
  nlinarith [c.eq, sq_nonneg (1 - ‖μ‖), c.nonneg]

end

end SteinerMatchings.Signs
