module

public import SteinerMatchings.Signs.Squares

@[expose] public section

/-! The arithmetic and second-moment obstructions. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n J : ℕ} {τ η : ℝ} {q : Word d n → ℝ}

theorem order_divisible_by_four (A : SignFamily q J) (hA : Balanced A)
    (i j : Fin J) (hij : i ≠ j) : 4 ∣ n := by
  let P := fun z => A.col i z = 1 ∧ A.col j z = 1
  have he (z : Fin n) : (1 + A.col i z) * (1 + A.col j z) =
      if P z then (4 : ℝ) else 0 := by
    rcases sign_cases (A.unit i z) with hi | hi <;>
      rcases sign_cases (A.unit j z) with hj | hj <;> norm_num [P, hi, hj]
  have hs : ∑ z, (1 + A.col i z) * (1 + A.col j z) = (n : ℝ) := by
    simp only [add_mul, mul_add, one_mul, mul_one, sum_add_distrib, hA.column, hA.pair i j hij,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
  have hh : (n : ℝ) = 4 * ((univ.filter P).card : ℝ) := by
    rw [← hs]
    simp only [he, ← sum_filter, sum_const, nsmul_eq_mul]
    ring
  exact ⟨(univ.filter P).card, by exact_mod_cast hh⟩

theorem column_count (h : Scale d n τ η) (hlo : (1 - η) * n ≤ (J : ℝ))
    (hhi : (J : ℝ) ≤ (1 + η) * n) : 2 ≤ J ∧ (J : ℝ) ≤ 2 * n := by
  have hh := mul_le_mul_of_nonneg_right h.eta_max h.npos.le
  constructor
  · have hj : (2 : ℝ) ≤ J := by linarith [h.n4]
    exact_mod_cast hj
  · linarith [h.npos]

theorem squares_incompatible (h : Scale d n τ η) (hlo : (1 - η) * n ≤ (J : ℝ))
    (hhi : (J : ℝ) ≤ (1 + η) * n) (S T U : ℝ)
    (hs : (J : ℝ) * (n - J * (1 / 50 : ℝ)) ≤ n * S)
    (ht : ((n : ℝ) - 1) * T = (J : ℝ) * (n - J))
    (ht0 : 0 ≤ T) (hu : (n : ℝ) * U ≤ (J : ℝ)^2 / 64)
    (hc : S ≤ 2 * T + 2 * U) : False := by
  obtain ⟨hj, hh⟩ := column_count h hlo hhi
  have hj' : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have he : (n : ℝ) - J ≤ (n : ℝ) / 64 := by
    linarith [mul_le_mul_of_nonneg_right h.eta_max h.npos.le]
  have hT : (n : ℝ) * T ≤ n * (J : ℝ) / 32 := by
    linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith [h.n4]) ht0,
      mul_le_mul_of_nonneg_left he hj'.le]
  linarith [mul_le_mul_of_nonneg_left hh hj'.le, mul_le_mul_of_nonneg_left hc h.npos.le,
    mul_pos h.npos hj']

theorem two_complements (hq : DistinctLaw q) (S T : Word d n → ℝ) :
    av q (fun x => (S x)^2) ≤ 2 * av q (fun x => (T x)^2) +
      2 * av q (fun x => (S x - T x)^2) := by
  rw [← av_mul, ← av_mul, ← av_add]
  apply av_mono hq
  intro x
  nlinarith [sq_nonneg (S x - 2 * T x)]

theorem obstruction (h : Scale d n τ η) (hq : DistinctLaw q) : Obstruction q η := by
  intro hmod J hlo hhi A hA
  by_cases hd : d = 4
  · have hj := (column_count h hlo hhi).1
    have hh := order_divisible_by_four A hA ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    rw [hd, Nat.mod_eq_zero_of_dvd hh] at hmod
    omega
  · have h5 : 5 ≤ d := by have := h.dim; omega
    let a : Fin d := ⟨0, by omega⟩
    let b : Fin d := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b]
    let s : Finset (Fin d) := {a, b}ᶜ
    have hs : s.card = d - 2 := by simp [s, card_compl, hab]; omega
    have hc : sᶜ = {a, b} := compl_compl _
    have hl := A.first_lower h hq hA s (by omega) (by omega)
    have ht := A.second_exact h hq hA a b hab
    have hu := A.difference_upper hq s
    rw [hc] at hu
    exact squares_incompatible h hlo hhi _ _ _ hl ht
      (av_nonneg hq (fun _ => sq_nonneg _)) hu
      (two_complements hq (A.first s) (A.second {a, b}))

end

end SteinerMatchings.Signs
