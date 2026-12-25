module

public import Marginals.Full.Correction
public import Marginals.Full.Common

@[expose] public section

/-! # Section 3.4: in a good state there is a law with almost the right marginals (theorem of Birkhoff) -/

namespace Marginals.Full
open Finset

/-- Theorem of Birkhoff, for functions. -/
theorem exists_law {n : ℕ} {X : Fin n → Fin n → ℝ} (h0 : ∀ x u, 0 ≤ X x u) (hr : ∀ x, ∑ u, X x u = 1)
    (hc : ∀ u, ∑ x, X x u = 1) : ∃ p : Equiv.Perm (Fin n) → ℝ, (∀ τ, 0 ≤ p τ) ∧ ∑ τ, p τ = 1 ∧
      ∀ x u, ∑ τ with τ x = u, p τ = X x u := by
  have hM : Matrix.of X ∈ doublyStochastic ℝ (Fin n) := mem_doublyStochastic_iff_sum.2 ⟨h0, hr, hc⟩
  obtain ⟨p, hp0, hp1, hp⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  refine ⟨p, hp0, hp1, fun x u => ?_⟩
  have h := congrFun (congrFun hp x) u
  rw [Matrix.sum_apply] at h
  rw [sum_filter]
  refine Eq.trans (sum_congr rfl fun τ _ => ?_) h
  simp [Matrix.smul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Two rows have many common free columns. -/
theorem common_free {n : ℕ} {P : Pars} (hP : P.Valid n) {Y : Fin n → Fin n → ℕ → ℝ} (hY : Weight P.a P.ω Y)
    {σ : ℕ → Equiv.Perm (Fin n)} {k : ℕ} (hk : k < P.m) (hg : Good P Y σ k) (x x' : Fin n) :
    P.s ^ 2 / 2 * n ≤ ((univ.filter fun u => Free σ k x u ∧ Free σ k x' u).card : ℝ) := by
  have hs := hP.s_pos
  have hkm : k ≤ P.m := hk.le
  rcases eq_or_ne x x' with rfl | hx
  · have h1 : (univ.filter fun u => Free σ k x u ∧ Free σ k x u) = univ.filter fun u => Free σ k x u := by simp
    rw [h1, card_free_row hg.compatible x, Nat.cast_sub (hk.le.trans hP.m_lt.le)]
    have h2 : P.s ^ 2 / 2 ≤ P.ε := by
      have e1 : P.s ≤ P.ε := by
        have := mul_le_mul_of_nonneg_left hP.a_le hP.eps_pos.le
        have := hP.eps_pos
        unfold Pars.s; linarith
      have e2 := s_le_half hP
      nlinarith
    have h3 : (k : ℝ) ≤ P.m := by exact_mod_cast hkm
    calc P.s ^ 2 / 2 * n ≤ P.ε * n := by gcongr
      _ ≤ n - P.m := hP.rest_ge
      _ ≤ n - k := by linarith
  · have h1 := hg.codeg x x' hx
    have h2 : coDeg Y σ k x x' ≤
        ((univ.filter fun u => Free σ k x u ∧ Free σ k x' u).card : ℝ) * (1 / P.s ^ 2) := by
      rw [coDeg, card_filter]; push_cast; rw [sum_mul]
      refine sum_le_sum fun u _ => ?_
      split_ifs with h
      · calc _ ≤ 1 / P.s * (1 / P.s) := mul_le_mul (dens_le hP hY hkm x u) (dens_le hP hY hkm x' u)
              (dens_nonneg hP hY hkm x' u) (by positivity)
          _ = _ := by ring
      · rw [zero_mul]
        rcases not_and_or.1 h with h | h <;> simp [dens, h]
    have h3 : (n : ℝ) / 2 * P.s ^ 2 ≤ ((univ.filter fun u => Free σ k x u ∧ Free σ k x' u).card : ℝ) := by
      calc _ ≤ ((univ.filter fun u => Free σ k x u ∧ Free σ k x' u).card : ℝ) * (1 / P.s ^ 2) * P.s ^ 2 := by
            gcongr; exact h1.trans h2
        _ = _ := by field_simp
    linarith

theorem draw : Draw := by
  intro n P hP Y hY σ k hk hg
  have hs := hP.s_pos
  have hε := hP.eps_pos
  have ha := hP.a_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have hkn : k < n := hk.trans hP.m_lt
  obtain ⟨f, hf0, hfr, hfc, hfb⟩ := correction n (fun x u => Free σ k x u) (P.s ^ 2 / 2) P.ε (P.env n k)
    (by positivity) hε (common_free hP hY hk hg)
    (fun u => by
      rw [card_free_col hg.compatible u, Nat.cast_sub hkn.le]
      have : (k : ℝ) ≤ P.m := by exact_mod_cast hk.le
      have := hP.rest_ge
      linarith)
    (fun x => 1 - rowSum Y σ k x k) (fun u => 1 - colSum Y σ k u k)
    (by simp only [sum_sub_distrib, rowSum, colSum]; rw [sum_comm (f := fun x u => Y x u k * dens Y σ k x u)])
    (fun x => by rw [abs_sub_comm]; exact hg.row x k hkn) (fun u => by rw [abs_sub_comm]; exact hg.col u k hkn)
  have hsmall : ∀ x u, |f x u| ≤ P.corr n k / n := fun x u => (hfb x u).trans (le_of_eq (by
    unfold Pars.corr; field_simp; ring))
  have hX0 : ∀ x u, 0 ≤ Y x u k * dens Y σ k x u + f x u := by
    intro x u
    by_cases h : Free σ k x u
    · have h1 : P.a / n ≤ Y x u k * dens Y σ k x u := by
        calc P.a / n = P.a / n * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul (hY.lower x u k hkn) (one_le_dens hP hY hk.le h) zero_le_one
              (weight_pos hP hY hkn x u).le
      have h2 : P.corr n k / n ≤ P.a / n := by
        gcongr; exact (corr_le hP hkn.le).trans hP.phi_le_a
      have := (abs_le.1 (hsmall x u)).1
      linarith
    · rw [hf0 x u h, dens, if_neg h]; simp
  obtain ⟨p, hp0, hp1, hp⟩ := exists_law hX0
    (fun x => by rw [sum_add_distrib, hfr]; simp [rowSum]) (fun u => by rw [sum_add_distrib, hfc]; simp [colSum])
  refine ⟨f, p, hp0, hp1, fun τ hτ x => ?_, hp, hsmall, hf0⟩
  by_contra h
  have h1 := hp x (τ x)
  rw [hf0 x (τ x) h, dens, if_neg h, mul_zero, add_zero] at h1
  exact hτ ((sum_eq_zero_iff_of_nonneg fun τ _ => hp0 τ).1 h1 τ (by simp))

end Marginals.Full
