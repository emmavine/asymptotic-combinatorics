module

public import Marginals.Full.Common

@[expose] public section

/-! # Lemma 3.4: row and column statistics are supermartingales -/

namespace Marginals.Full
open Finset

/-- One line (row or column).  `z i` is the aimed probability that the cell `i` of the line is used, `f i` the correction,
`g i` the loss of the statistic if `i` is used. -/
theorem line_step {n : ℕ} {ι : Type*} [Fintype ι] {q : ι → ℝ} {J : ι → Fin n} {z f g : Fin n → ℝ} {φ γ L e : ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hJ : ∀ F : Fin n → ℝ, ∑ i, q i * F (J i) = ∑ u, (z u + f u) * F u)
    (hz : ∀ u, 0 ≤ z u) (hz1 : ∑ u, z u ≤ 3 / 2) (hg : ∀ u, 0 ≤ g u) (hgγ : ∀ u, g u ≤ γ) (hg1 : ∑ u, g u ≤ 3)
    (hφ : 0 ≤ φ) (hf : ∀ u, |f u| ≤ φ) (hL : 0 ≤ L) (hLγ : L * (3 / 2 * γ) ≤ 1) (he : e = 1 ∨ e = -1) :
    ∑ i, q i * Real.exp (L * (e * (∑ u, z u * g u - g (J i)))) ≤
      Real.exp (L * (3 * φ) + L ^ 2 * (5 / 2 * ∑ u, z u * g u ^ 2 + 3 * γ * φ)) := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have heabs : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  set A := ∑ u, z u * g u
  have hA0 : 0 ≤ A := sum_nonneg fun u _ => mul_nonneg (hz u) (hg u)
  have hγ : 0 ≤ γ ∨ IsEmpty (Fin n) := by
    by_cases h : Nonempty (Fin n)
    · obtain ⟨u⟩ := h; exact Or.inl ((hg u).trans (hgγ u))
    · exact Or.inr (not_nonempty_iff.1 h)
  rcases hγ with hγ | hempty
  swap
  · have : IsEmpty ι := ⟨fun i => hempty.false (J i)⟩
    simp at hq1
  have hAγ : A ≤ 3 / 2 * γ := by
    calc A ≤ ∑ u, z u * γ := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hgγ u) (hz u)
      _ = (∑ u, z u) * γ := (sum_mul _ _ _).symm
      _ ≤ _ := by gcongr
  have hfg : |∑ u, f u * g u| ≤ 3 * φ := by
    calc _ ≤ ∑ u, |f u * g u| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, φ * g u := sum_le_sum fun u _ => by
          rw [abs_mul, abs_of_nonneg (hg u)]; exact mul_le_mul_of_nonneg_right (hf u) (hg u)
      _ = φ * ∑ u, g u := (mul_sum _ _ _).symm
      _ ≤ φ * 3 := by gcongr
      _ = _ := by ring
  have hmean : ∑ i, q i * (A - g (J i)) = -∑ u, f u * g u := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1, hJ g, add_mul, sum_add_distrib]
    simp only [A]; ring
  have hsq : ∑ i, q i * (A - g (J i)) ^ 2 ≤ 5 / 2 * ∑ u, z u * g u ^ 2 + 3 * γ * φ := by
    have h1 : A ^ 2 ≤ 3 / 2 * ∑ u, z u * g u ^ 2 := by
      have h2 := sum_mul_sq_le_sq_mul_sq univ (fun u => Real.sqrt (z u)) (fun u => Real.sqrt (z u) * g u)
      have e1 : ∑ u, Real.sqrt (z u) * (Real.sqrt (z u) * g u) = A :=
        sum_congr rfl fun u _ => by rw [← mul_assoc, Real.mul_self_sqrt (hz u)]
      have e2 : ∑ u, Real.sqrt (z u) ^ 2 = ∑ u, z u := sum_congr rfl fun u _ => Real.sq_sqrt (hz u)
      have e3 : ∑ u, (Real.sqrt (z u) * g u) ^ 2 = ∑ u, z u * g u ^ 2 :=
        sum_congr rfl fun u _ => by rw [mul_pow, Real.sq_sqrt (hz u)]
      rw [e1, e2, e3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hz1 (sum_nonneg fun u _ => mul_nonneg (hz u) (sq_nonneg _)))
    have h3 : ∑ u, f u * g u ^ 2 ≤ 3 * γ * φ := by
      calc _ ≤ ∑ u, φ * (γ * g u) := sum_le_sum fun u _ => by
            calc f u * g u ^ 2 ≤ φ * g u ^ 2 :=
                  mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hf u)) (sq_nonneg _)
              _ ≤ φ * (γ * g u) := by
                  rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hgγ u) (hg u)) hφ
        _ = φ * γ * ∑ u, g u := by rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
        _ ≤ φ * γ * 3 := by gcongr
        _ = _ := by ring
    calc _ ≤ ∑ i, q i * (A ^ 2 + g (J i) ^ 2) := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hA0 (hg (J i))]) (hq0 i)
      _ = A ^ 2 + ∑ u, (z u + f u) * g u ^ 2 := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hq1, one_mul]
          rw [hJ fun u => g u ^ 2]
      _ = A ^ 2 + ∑ u, z u * g u ^ 2 + ∑ u, f u * g u ^ 2 := by simp only [add_mul, sum_add_distrib]; ring
      _ ≤ _ := by linarith
  refine exp_mean_le hq0 hq1 (fun i _ => ?_) ?_ ?_
  · rw [abs_mul, abs_mul, heabs, one_mul, abs_of_nonneg hL]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hL) hLγ
    have := hg (J i); have := hgγ (J i)
    rw [abs_le]; constructor <;> linarith
  · calc _ = L * (e * ∑ i, q i * (A - g (J i))) := by
          simp only [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ L * (3 * φ) := by
          refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hL
          rw [hmean, abs_mul, heabs, one_mul, abs_neg]; exact hfg
  · calc _ = L ^ 2 * ∑ i, q i * (A - g (J i)) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by
            rw [mul_pow, mul_pow, he2]; ring
      _ ≤ _ := by gcongr

/-- The common computation for rows and columns: `z`, `h`, `y`, `A` are the aimed probabilities, the densities, the weights of
the symbol `c` and the tails on the line. -/
theorem line_pot {n : ℕ} {P : Pars} (hP : P.Valid n) {k : ℕ} (hk : k < P.m) {ι : Type*} [Fintype ι] {q : ι → ℝ}
    {J : ι → Fin n} {yk yc h f A A' : Fin n → ℝ} {e : ℝ} {S' : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hJ : ∀ F : Fin n → ℝ, ∑ i, q i * F (J i) = ∑ u, (yk u * h u + f u) * F u)
    (hyk : ∀ u, 0 ≤ yk u) (hyc : ∀ u, 0 ≤ yc u) (hycω : ∀ u, yc u ≤ P.ω) (hh : ∀ u, 0 ≤ h u)
    (hhs : ∀ u, h u ≤ 1 / P.s) (hz : ∀ u, yk u * h u ≤ 1 / 2) (hA : ∀ u, A u = yk u + A' u)
    (hSk : ∑ u, yk u * h u ≤ 3 / 2) (hSc : ∑ u, yc u * h u ≤ 3 / 2) (hf : ∀ u, |f u| ≤ P.corr n k / n)
    (hS' : ∀ i, S' i = ∑ u, yc u * (if J i = u then 0 else h u / (1 - yk u * h u))) (he : e = 1 ∨ e = -1) :
    ∑ i, q i * Real.exp (P.L * (e * (S' i - 1) - P.env n (k + 1)) + P.L ^ 2 *
        (10 / P.s ^ 3 * ∑ u, A' u * yc u ^ 2 + 6 * P.φ * P.ω * ((n : ℝ) - (k + 1 : ℕ)) / (P.s * n))) ≤
      Real.exp (P.L * (e * (∑ u, yc u * h u - 1) - P.env n k) + P.L ^ 2 *
        (10 / P.s ^ 3 * ∑ u, A u * yc u ^ 2 + 6 * P.φ * P.ω * ((n : ℝ) - k) / (P.s * n))) := by
  have hs := hP.s_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have hω := hP.omega_nonneg
  have hL := hP.L_pos
  have hcorr := corr_nonneg hP k
  have hcorrφ : P.corr n k ≤ P.φ := corr_le hP (hk.le.trans hP.m_lt.le)
  have hd : ∀ u, 1 / 2 ≤ 1 - yk u * h u := fun u => by have := hz u; linarith
  have hd0 : ∀ u, 0 < 1 - yk u * h u := fun u => by have := hd u; linarith
  let g : Fin n → ℝ := fun u => yc u * (h u / (1 - yk u * h u))
  have hinv : ∀ u, h u / (1 - yk u * h u) ≤ 2 * h u := fun u => by
    rw [div_le_iff₀ (hd0 u)]; nlinarith [hh u, hd u]
  have hinv0 : ∀ u, 0 ≤ h u / (1 - yk u * h u) := fun u => div_nonneg (hh u) (hd0 u).le
  have hg0 : ∀ u, 0 ≤ g u := fun u => mul_nonneg (hyc u) (hinv0 u)
  have hg2 : ∀ u, g u ≤ 2 * (yc u * h u) := fun u => by
    calc g u ≤ yc u * (2 * h u) := mul_le_mul_of_nonneg_left (hinv u) (hyc u)
      _ = _ := by ring
  have hgs : ∀ u, g u ≤ 2 / P.s * yc u := fun u => by
    calc g u ≤ 2 * (yc u * h u) := hg2 u
      _ ≤ 2 * (yc u * (1 / P.s)) := by gcongr; exacts [hyc u, hhs u]
      _ = _ := by ring
  have hgγ : ∀ u, g u ≤ 2 * P.ω / P.s := fun u => by
    calc g u ≤ 2 / P.s * yc u := hgs u
      _ ≤ 2 / P.s * P.ω := by gcongr; exact hycω u
      _ = _ := by ring
  have hg1 : ∑ u, g u ≤ 3 := by
    calc _ ≤ ∑ u, 2 * (yc u * h u) := sum_le_sum fun u _ => hg2 u
      _ = 2 * ∑ u, yc u * h u := (mul_sum _ _ _).symm
      _ ≤ 3 := by linarith
  have hLγ : P.L * (3 / 2 * (2 * P.ω / P.s)) ≤ 1 := by
    have h1 := hP.omega_le
    have h2 := hP.theta_le
    have h3 := s_le_half hP
    have h4 : P.θ * P.s ^ 3 ≤ P.s := by
      have : P.s ^ 2 ≤ 1 := by nlinarith
      have h5 : P.s ^ 3 ≤ P.s := by calc P.s ^ 3 = P.s * P.s ^ 2 := by ring
                                      _ ≤ P.s * 1 := by gcongr
                                      _ = P.s := mul_one _
      have := pow_pos hs 3
      nlinarith
    have e1 : P.L * (3 / 2 * (2 * P.ω / P.s)) = 3 * (P.L * P.ω) / P.s := by ring
    rw [e1, div_le_one hs]
    have : 0 ≤ P.L * P.ω := mul_nonneg hL.le hω
    nlinarith
  have key := line_step (z := fun u => yk u * h u) (e := e) hq0 hq1 hJ (fun u => mul_nonneg (hyk u) (hh u)) hSk hg0 hgγ hg1
    (by positivity) hf hL.le hLγ he
  -- the new statistic
  have hSS : ∀ i, S' i = ∑ u, yc u * h u + (∑ u, yk u * h u * g u - g (J i)) := by
    intro i
    have e1 : ∀ u, yc u * (if J i = u then 0 else h u / (1 - yk u * h u)) = g u - if J i = u then g u else 0 := by
      intro u; split_ifs <;> simp [g]
    have e2 : ∀ u, yc u * h u = g u - yk u * h u * g u := by
      intro u
      have := (hd0 u).ne'
      calc yc u * h u = yc u * (h u / (1 - yk u * h u) * (1 - yk u * h u)) := by rw [div_mul_cancel₀ _ this]
        _ = _ := by simp only [g]; ring
    rw [hS', sum_congr rfl fun u _ => e1 u, sum_congr rfl fun u _ => e2 u]
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
    ring
  -- the variance is paid by the compensator
  have hvar : 5 / 2 * ∑ u, yk u * h u * g u ^ 2 ≤ 10 / P.s ^ 3 * ∑ u, yk u * yc u ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun u _ => ?_
    calc 5 / 2 * (yk u * h u * g u ^ 2) ≤ 5 / 2 * (yk u * (1 / P.s) * (2 / P.s * yc u) ^ 2) := by
          have h1 : yk u * h u ≤ yk u * (1 / P.s) := mul_le_mul_of_nonneg_left (hhs u) (hyk u)
          have h2 : g u ^ 2 ≤ (2 / P.s * yc u) ^ 2 := pow_le_pow_left₀ (hg0 u) (hgs u) 2
          have h3 := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (hyk u) (by positivity))
          linarith
      _ = _ := by ring
  have hAsum : ∑ u, A u * yc u ^ 2 = ∑ u, yk u * yc u ^ 2 + ∑ u, A' u * yc u ^ 2 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun u _ => by rw [hA]; ring
  have henv := env_step hP k
  set c' : ℝ := P.L * (e * (∑ u, yc u * h u - 1) - P.env n (k + 1)) + P.L ^ 2 *
        (10 / P.s ^ 3 * ∑ u, A' u * yc u ^ 2 + 6 * P.φ * P.ω * ((n : ℝ) - (k + 1 : ℕ)) / (P.s * n)) with hc'
  calc _ = Real.exp c' * ∑ i, q i * Real.exp (P.L * (e * (∑ u, yk u * h u * g u - g (J i)))) := by
        conv_rhs => rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, ← Real.exp_add, hSS i]
        congr 2
        rw [hc']; ring
    _ ≤ Real.exp c' * _ := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : 3 * (2 * P.ω / P.s) * (P.corr n k / n) ≤ 6 * P.φ * P.ω / (P.s * n) := by
          calc _ = 6 * P.corr n k * P.ω / (P.s * n) := by field_simp; ring
            _ ≤ _ := by gcongr
        have h2 : P.L ^ 2 * (5 / 2 * ∑ u, yk u * h u * g u ^ 2 + 3 * (2 * P.ω / P.s) * (P.corr n k / n)) ≤
            P.L ^ 2 * (10 / P.s ^ 3 * ∑ u, yk u * yc u ^ 2 + 6 * P.φ * P.ω / (P.s * n)) := by gcongr
        have h3 : P.L * (P.env n k + 3 * P.corr n k / n) ≤ P.L * P.env n (k + 1) := by gcongr
        have h4 : 6 * P.φ * P.ω * ((n : ℝ) - (k + 1 : ℕ)) / (P.s * n) =
            6 * P.φ * P.ω * ((n : ℝ) - k) / (P.s * n) - 6 * P.φ * P.ω / (P.s * n) := by push_cast; ring
        have h5 : P.L * (3 * (P.corr n k / n)) = P.L * (P.env n k + 3 * P.corr n k / n) - P.L * P.env n k := by ring
        rw [hc', hAsum, h4, h5]
        linarith

theorem rowStep : RowStep := by
  intro n P hP Y hY σ k hk hg f p hp e he x c hc
  have hkn : k < n := hk.trans hP.m_lt
  have hE := env_le_half hP hkn.le
  refine line_pot hP hk (J := fun τ : Equiv.Perm (Fin n) => τ x) (yk := fun u => Y x u k) (yc := fun u => Y x u c)
    (h := fun u => dens Y σ k x u) (f := fun u => f x u) (A := fun u => tail Y k x u) (A' := fun u => tail Y (k + 1) x u)
    (S' := fun τ => rowSum Y (Function.update σ k τ) (k + 1) x c)
    hp.nonneg hp.total (hp.mean_row x) (fun u => (weight_pos hP hY hkn x u).le) (fun u => (weight_pos hP hY hc x u).le)
    (fun u => hY.upper x u c hc) (dens_nonneg hP hY hk.le x) (dens_le hP hY hk.le x) (use_le_half hP hY hk x)
    (tail_succ Y hkn x) ?_ ?_ (hp.small x) (fun τ => ?_) he
  · have := (abs_le.1 (hg.row x k hkn)).2
    unfold rowSum at this; linarith
  · have := (abs_le.1 (hg.row x c hc)).2
    unfold rowSum at this; linarith
  · simp only [rowSum, dens_update hP hY hk]

theorem colStep : ColStep := by
  intro n P hP Y hY σ k hk hg f p hp e he u c hc
  have hkn : k < n := hk.trans hP.m_lt
  have hE := env_le_half hP hkn.le
  refine line_pot hP hk (J := fun τ : Equiv.Perm (Fin n) => τ.symm u) (yk := fun x => Y x u k) (yc := fun x => Y x u c)
    (h := fun x => dens Y σ k x u) (f := fun x => f x u) (A := fun x => tail Y k x u) (A' := fun x => tail Y (k + 1) x u)
    (S' := fun τ => colSum Y (Function.update σ k τ) (k + 1) u c)
    hp.nonneg hp.total (hp.mean_col u) (fun x => (weight_pos hP hY hkn x u).le) (fun x => (weight_pos hP hY hc x u).le)
    (fun x => hY.upper x u c hc) (fun x => dens_nonneg hP hY hk.le x u) (fun x => dens_le hP hY hk.le x u)
    (fun x => use_le_half hP hY hk x u) (fun x => tail_succ Y hkn x u) ?_ ?_ (fun x => hp.small x u) (fun τ => ?_) he
  · have := (abs_le.1 (hg.col u k hkn)).2
    unfold colSum at this; linarith
  · have := (abs_le.1 (hg.col u c hc)).2
    unfold colSum at this; linarith
  · have hiff : ∀ x, (τ x = u) = (τ.symm u = x) := fun x =>
      propext ⟨fun e => by simp [← e], fun e => by simp [← e]⟩
    simp only [colSum, dens_update hP hY hk, hiff]

end Marginals.Full
