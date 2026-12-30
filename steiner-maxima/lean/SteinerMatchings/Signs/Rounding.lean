module

public import SteinerMatchings.Signs.Nearest

@[expose] public section

/-! From quantitative phase bounds to nearly balanced columns of signs. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {τ η : ℝ} {q : Word d n → ℝ} {φ ψ : Fin n → ℂ}

theorem unit_mul_sub_mul {a b c e : ℂ} (ha : ‖a‖ = 1) (he : ‖e‖ = 1) :
    ‖a * b - c * e‖ ≤ ‖a - c‖ + ‖b - e‖ := by
  rw [show a * b - c * e = (a - c) * e + a * (b - e) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, ha, he, mul_one, one_mul])

theorem unit_prod_sq {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖^2 ≤
      (s.card : ℝ) * ∑ i ∈ s, ‖f i - g i‖^2 := by
  apply le_trans _ (sum_sq_bound s (fun i => ‖f i - g i‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have he : ‖∏ j ∈ s, g j‖ = 1 := by simp [norm_prod, hg]
    exact (unit_mul_sub_mul (hf i) he).trans (add_le_add_right ih _)

theorem norm_sum_close (K : ℝ) {f g : Fin n → ℂ} (h : ∀ z, ‖f z - g z‖ ≤ K) :
    ‖∑ z, g z‖ ≤ ‖∑ z, f z‖ + K * n := by
  have hh : ‖(∑ z, f z) - ∑ z, g z‖ ≤ K * n := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have := sum_le_sum (s := univ) (fun z _ => h z)
    simpa [mul_comm] using this
  have he := dist_triangle (∑ z, g z) (∑ z, f z) (0 : ℂ)
  simp only [dist_eq_norm, sub_zero] at he
  rw [norm_sub_rev] at he
  linarith

namespace Approximation

variable (A : Approximation φ η) (B : Approximation ψ η)

def target (d : ℕ) : ℝ := nearest 1 (A.center^d)

theorem column (h : Scale d n τ η) (hm : ‖∑ z, φ z‖ ≤ η * n) :
    |∑ z, A.sign z| ≤ 4 * τ * n := by
  have he := norm_sum_close τ (A.close h)
  rw [← mul_sum, ← Complex.ofReal_sum, norm_mul, A.unit, Complex.norm_real,
    Real.norm_eq_abs] at he
  nlinarith [mul_le_mul_of_nonneg_right h.eta_le h.npos.le, mul_nonneg h.pos.le h.npos.le]

theorem overlap (h : Scale d n τ η) (hφ : ∀ z, ‖φ z‖ = 1)
    (hm : ‖∑ z, conj (φ z) * ψ z‖ ≤ η * n) :
    |∑ z, A.sign z * B.sign z| ≤ 4 * τ * n := by
  let f := fun z => conj (φ z) * ψ z
  let b := conj A.center * B.center
  let g := fun z => b * ((A.sign z * B.sign z : ℝ) : ℂ)
  have hb : ‖b‖ = 1 := by simp [b, A.unit, B.unit]
  have hc (z : Fin n) : ‖f z - g z‖ ≤ 2 * τ := by
    have heg : g z = conj (A.center * (A.sign z : ℂ)) * (B.center * (B.sign z : ℂ)) := by
      simp only [g, b, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
      ring
    rw [heg]
    have ha : ‖conj (φ z)‖ = 1 := by simp [hφ]
    apply (unit_mul_sub_mul ha (B.phase_unit z)).trans
    rw [← map_sub, Complex.norm_conj]
    linarith [A.close h z, B.close h z]
  have he := norm_sum_close (2 * τ) hc
  unfold g f at he
  rw [← mul_sum, ← Complex.ofReal_sum, norm_mul, hb, Complex.norm_real,
    Real.norm_eq_abs] at he
  nlinarith [mul_le_mul_of_nonneg_right h.eta_le h.npos.le, mul_nonneg h.pos.le h.npos.le]

theorem product_error (h : Scale d n τ η) (hq : DistinctLaw q) (hφ : ∀ z, ‖φ z‖ = 1) :
    (n : ℝ) * av q (fun x => ‖phaseProd φ univ x -
      A.center^d * (entry A.sign univ x : ℂ)‖^2) ≤ (d : ℝ)^2 * (32 * η) := by
  let f := fun z => ‖φ z - A.center * (A.sign z : ℂ)‖^2
  have he (x : Word d n) :
      ‖phaseProd φ univ x - A.center^d * (entry A.sign univ x : ℂ)‖^2 ≤
        (d : ℝ) * ∑ i, f (x i) := by
    have hh := unit_prod_sq univ (fun i => φ (x i)) (fun i => A.center * (A.sign (x i) : ℂ))
      (fun i => hφ _) (fun i => A.phase_unit _)
    simpa only [phaseProd, entry, f, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      Complex.ofReal_prod] using hh
  apply (mul_le_mul_of_nonneg_left (av_mono hq he) h.npos.le).trans
  rw [av_mul, av_sum, mul_left_comm, mul_sum]
  have hslot (i : Fin d) : (n : ℝ) * av q (fun x => f (x i)) = ∑ z, f z :=
    av_slot hq h.dn (by have := h.dim; omega) i f
  simp only [hslot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← sq]
  rw [mul_assoc ((d : ℝ)^2) 32 η]
  exact mul_le_mul_of_nonneg_left A.error (sq_nonneg _)

theorem budget (h : Scale d n τ η) (hq : DistinctLaw q) (hφ : ∀ z, ‖φ z‖ = 1)
    (hp : (n : ℝ) * av q (fun x => ‖phaseProd φ univ x - 1‖^2) ≤ η) :
    (n : ℝ) * defect q A.sign (A.target d) ≤ 1 / 128 := by
  have hb : ‖A.center^d‖ = 1 := by rw [norm_pow, A.unit, one_pow]
  have he (x : Word d n) :
      |entry A.sign univ x - A.target d| ≤ 2 * ‖phaseProd φ univ x - 1‖^2 +
        2 * ‖phaseProd φ univ x - A.center^d * (entry A.sign univ x : ℂ)‖^2 := by
    apply (nearest_target hb (entry_unit A.sign_unit univ x)).trans
    rw [norm_sub_rev]
    have hh := norm_sub_sq_le 1 (phaseProd φ univ x) (A.center^d * (entry A.sign univ x : ℂ))
    rw [norm_sub_rev 1 (phaseProd φ univ x)] at hh
    exact hh
  apply (mul_le_mul_of_nonneg_left (av_mono hq he) h.npos.le).trans
  rw [av_add, av_mul, av_mul]
  linarith [A.product_error h hq hφ, h.eta_budget]

end Approximation

theorem rounding (h : Scale d n τ η) (hq : DistinctLaw q) : Rounding q τ η := by
  intro J Φ hu hm hc hs hp
  have ha (i : Fin J) := approximate h hq (hu i) (hs i) (hp i)
  let A (i : Fin J) : Approximation (Φ i) η := Classical.choice (ha i)
  let B : SignFamily q J := {
    col := fun i => (A i).sign
    target := fun i => (A i).target d
    unit := fun i => (A i).sign_unit
    unit_target := fun _ => nearest_unit _ _
    budget := fun i => (A i).budget h hq (hu i) (hp i) }
  exact ⟨B, fun i => (A i).column h (hm i),
    fun i j hij => (A i).overlap (A j) h (hu i) (hc i j hij)⟩

end

end SteinerMatchings.Signs
