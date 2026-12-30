module

public import SteinerMatchings.Signs.Moments

@[expose] public section

/-! The last proper moment forces the integer sum of each column to vanish. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {τ η t u : ℝ} {q : Word d n → ℝ} {σ ρ : Fin n → ℝ}

theorem abs_product_error {a b c e : ℝ} (ha : |a| = 1) (he : |e| = 1) :
    |a * b - c * e| ≤ |a - c| + |b - e| := by
  rw [show a * b - c * e = (a - c) * e + a * (b - e) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, ha, he, mul_one, one_mul])

theorem defect_pair (hq : DistinctLaw q) (hu : ∀ z, |σ z| = 1) (hv : |u| = 1) :
    defect q (fun z => σ z * ρ z) (t * u) ≤ defect q σ t + defect q ρ u := by
  unfold defect
  rw [← av_add]
  apply av_mono hq
  intro x
  rw [entry_pair]
  exact abs_product_error (entry_unit hu univ x) hv

theorem last_moment (h : Scale d n τ η) (hq : DistinctLaw q) (hu : ∀ z, |σ z| = 1)
    (t : ℝ) (a : Fin d) :
    |(n : ℝ) * moment q σ (univ.erase a) - t * (∑ z, σ z)| ≤ (n : ℝ) * defect q σ t := by
  have he (x : Word d n) : |entry σ (univ.erase a) x - t * σ (x a)| =
      |entry σ univ x - t| := by
    rw [← entry_erase hu a univ (mem_univ a), ← sub_mul, abs_mul, hu, mul_one]
  rw [← av_slot hq h.dn (by have := h.dim; omega) a σ, mul_left_comm t, ← mul_sub,
    abs_mul, abs_of_pos h.npos]
  apply mul_le_mul_of_nonneg_left _ h.npos.le
  rw [moment, ← av_mul, ← av_sub]
  apply (abs_av_le hq _).trans_eq
  exact av_congr he

theorem zero_of_small_sign_sum (hu : ∀ z, |σ z| = 1) (hs : |∑ z, σ z| < 1) :
    ∑ z, σ z = 0 := by
  have he (z : Fin n) : ∃ k : ℤ, σ z = (k : ℝ) := by
    rcases sign_cases (hu z) with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  choose k hk using he
  have hh : ∑ z, σ z = ((∑ z, k z : ℤ) : ℝ) := by simp only [hk, Int.cast_sum]
  rw [hh] at hs ⊢
  have hs' : |∑ z, k z| < 1 := by exact_mod_cast hs
  rw [abs_lt] at hs'
  rw [show (∑ z, k z) = 0 by omega, Int.cast_zero]

theorem balance_one (h : Scale d n τ η) (hq : DistinctLaw q)
    (hu : ∀ z, |σ z| = 1) (ht : |t| = 1)
    (hm : |∑ z, σ z| ≤ 4 * τ * n) (hp : (n : ℝ) * defect q σ t ≤ 1 / 64) :
    ∑ z, σ z = 0 := by
  let a : Fin d := ⟨0, by have := h.dim; omega⟩
  have hs : (univ.erase a).card + 1 = d := by
    simpa only [card_univ, Fintype.card_fin] using card_erase_add_one (mem_univ a)
  have he := moment_long h hq hu hm (univ.erase a) (by have := h.dim; omega) (by omega)
  have hb := (last_moment h hq hu t a).trans hp
  have hc := abs_sub ((n : ℝ) * moment q σ (univ.erase a))
    ((n : ℝ) * moment q σ (univ.erase a) - t * (∑ z, σ z))
  rw [sub_sub_cancel, abs_mul, ht, one_mul, abs_mul, abs_of_pos h.npos] at hc
  apply zero_of_small_sign_sum hu
  linarith

theorem balancing (h : Scale d n τ η) (hq : DistinctLaw q) : Balancing q τ := by
  intro J A hA
  constructor
  · intro i
    exact balance_one h hq (A.unit i) (A.unit_target i) (hA.column i)
      (by linarith [A.budget i])
  · intro i j hij
    have hu (z : Fin n) : |A.col i z * A.col j z| = 1 := by
      rw [abs_mul, A.unit, A.unit, one_mul]
    have ht : |A.target i * A.target j| = 1 := by
      rw [abs_mul, A.unit_target, A.unit_target, one_mul]
    apply balance_one h hq hu ht (hA.pair i j hij)
    have hh := defect_pair (ρ := A.col j) (t := A.target i) hq (A.unit i) (A.unit_target j)
    linarith [mul_le_mul_of_nonneg_left hh h.npos.le, A.budget i, A.budget j]

end

end SteinerMatchings.Signs
