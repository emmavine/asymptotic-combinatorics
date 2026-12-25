module

public import Marginals.Full.Common

@[expose] public section

/-! # Lemma 3.5: codegree statistics are supermartingales -/

namespace Marginals.Full
open Finset

/-- Sum over the columns not used by two rows which use different columns. -/
theorem sum_off_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) (G : Fin n → ℝ) :
    ∑ u, (if a = u then 0 else if b = u then 0 else G u) = ∑ u, G u - G a - G b := by
  have h : ∀ u, (if a = u then 0 else if b = u then 0 else G u) =
      G u - (if a = u then G u else 0) - (if b = u then G u else 0) := by
    intro u
    by_cases h1 : a = u
    · have h2 : b ≠ u := fun e => hab (h1.trans e.symm)
      simp [h1, h2]
    · by_cases h2 : b = u <;> simp [h1, h2]
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]

theorem codegreeStep : CodegreeStep := by
  intro n P hP Y hY σ k hk hg f p hp x x' hx
  have hs := hP.s_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have hω := hP.omega_nonneg
  have hL := hP.L_pos
  have hkn : k < n := hk.trans hP.m_lt
  have hE := env_le_half hP hkn.le
  have hcorrφ : P.corr n k ≤ P.φ := corr_le hP hkn.le
  have hcorr := corr_nonneg hP k
  let h : Fin n → Fin n → ℝ := dens Y σ k
  let z : Fin n → Fin n → ℝ := fun y u => Y y u k * h y u
  have hz0 : ∀ y u, 0 ≤ z y u := use_nonneg hP hY hk
  have hz1 : ∀ y u, z y u ≤ 1 / 2 := use_le_half hP hY hk
  have hd : ∀ y u, 0 < 1 - z y u := fun y u => by have := hz1 y u; linarith
  have hzs : ∀ y, ∑ u, z y u ≤ 3 / 2 := fun y => by
    have := (abs_le.1 (hg.row y k hkn)).2
    unfold rowSum at this
    calc ∑ u, z y u = ∑ u, Y y u k * dens Y σ k y u := rfl
      _ ≤ 3 / 2 := by linarith
  have hh0 : ∀ y u, 0 ≤ h y u := dens_nonneg hP hY hk.le
  have hhs : ∀ y u, h y u ≤ 1 / P.s := dens_le hP hY hk.le
  let r : Fin n → Fin n → ℝ := fun y u => h y u / (1 - z y u)
  have hr0 : ∀ y u, 0 ≤ r y u := fun y u => div_nonneg (hh0 y u) (hd y u).le
  have hrs : ∀ y u, r y u ≤ 2 / P.s := fun y u => by
    have h1 := hz1 y u
    calc r y u ≤ 2 * h y u := by
          simp only [r]; rw [div_le_iff₀ (hd y u)]; nlinarith [hh0 y u]
      _ ≤ 2 * (1 / P.s) := by gcongr; exact hhs y u
      _ = _ := by ring
  have hrz : ∀ y u, r y u * (1 - z y u) = h y u := fun y u => div_mul_cancel₀ _ (hd y u).ne'
  let G : Fin n → ℝ := fun u => r x u * r x' u
  have hG0 : ∀ u, 0 ≤ G u := fun u => mul_nonneg (hr0 x u) (hr0 x' u)
  have hG4 : ∀ u, G u ≤ 4 / P.s ^ 2 := fun u => by
    calc G u ≤ 2 / P.s * (2 / P.s) := mul_le_mul (hrs x u) (hrs x' u) (hr0 x' u) (by positivity)
      _ = _ := by ring
  -- the variation of the statistic
  let A : ℝ := ∑ u, G u * (z x u + z x' u - z x u * z x' u)
  have hold : coDeg Y σ k x x' = ∑ u, G u - A := by
    simp only [coDeg, A, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    have e1 := hrz x u; have e2 := hrz x' u
    calc dens Y σ k x u * dens Y σ k x' u = h x u * h x' u := rfl
      _ = _ := by rw [← e1, ← e2]; simp only [G]; ring
  have hnew : ∀ τ : Equiv.Perm (Fin n), coDeg Y (Function.update σ k τ) (k + 1) x x' =
      coDeg Y σ k x x' + (A - G (τ x) - G (τ x')) := by
    intro τ
    have e1 : coDeg Y (Function.update σ k τ) (k + 1) x x' =
        ∑ u, (if τ x = u then 0 else if τ x' = u then 0 else G u) := by
      simp only [coDeg, dens_update hP hY hk]
      refine sum_congr rfl fun u _ => ?_
      by_cases h1 : τ x = u <;> by_cases h2 : τ x' = u <;> simp [h1, h2, G, r, h, z]
    rw [e1, sum_off_pair (fun e => hx (τ.injective e)), hold]; ring
  have hA0 : 0 ≤ A := sum_nonneg fun u _ => mul_nonneg (hG0 u) (by nlinarith [hz0 x u, hz0 x' u, hz1 x u, hz1 x' u])
  have hA12 : A ≤ 12 / P.s ^ 2 := by
    calc A ≤ ∑ u, 4 / P.s ^ 2 * (z x u + z x' u) := sum_le_sum fun u _ =>
          mul_le_mul (hG4 u) (by have := mul_nonneg (hz0 x u) (hz0 x' u); linarith)
            (by nlinarith [hz0 x u, hz0 x' u, hz1 x u, hz1 x' u]) (by positivity)
      _ = 4 / P.s ^ 2 * (∑ u, z x u + ∑ u, z x' u) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ 4 / P.s ^ 2 * (3 / 2 + 3 / 2) := by gcongr <;> exact hzs _
      _ = _ := by ring
  have habs : ∀ τ : Equiv.Perm (Fin n), |A - G (τ x) - G (τ x')| ≤ 12 / P.s ^ 2 := by
    intro τ
    have h1 := hG0 (τ x); have h2 := hG0 (τ x'); have h3 := hG4 (τ x); have h4 := hG4 (τ x')
    have h5 : 12 / P.s ^ 2 = 4 / P.s ^ 2 + 4 / P.s ^ 2 + 4 / P.s ^ 2 := by ring
    have h6 : 0 < 4 / P.s ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  -- its mean
  have hmean : -(4 * P.ω / P.s ^ 4 + 8 * P.φ / P.s ^ 2) ≤ ∑ τ, p τ * (A - G (τ x) - G (τ x')) := by
    have e1 : ∑ τ, p τ * (A - G (τ x) - G (τ x')) =
        -(∑ u, G u * (z x u * z x' u)) - ∑ u, G u * (f x u + f x' u) := by
      have m1 := hp.mean_row x G
      have m2 := hp.mean_row x' G
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.total, one_mul, m1, m2]
      simp only [A, ← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      simp only [z, h]; ring
    have e2 : ∑ u, G u * (z x u * z x' u) ≤ 4 * P.ω / P.s ^ 4 := by
      calc _ ≤ ∑ u, 4 / P.s ^ 4 * P.ω * Y x' u k := sum_le_sum fun u _ => by
            have y0 := (weight_pos hP hY hkn x u).le
            have y0' := (weight_pos hP hY hkn x' u).le
            have b1 : z x u ≤ P.ω * (1 / P.s) := mul_le_mul (hY.upper x u k hkn) (hhs x u) (hh0 x u) hω
            have b2 : z x' u ≤ Y x' u k * (1 / P.s) := mul_le_mul_of_nonneg_left (hhs x' u) y0'
            calc G u * (z x u * z x' u) ≤ 4 / P.s ^ 2 * (P.ω * (1 / P.s) * (Y x' u k * (1 / P.s))) :=
                  mul_le_mul (hG4 u) (mul_le_mul b1 b2 (hz0 x' u) (by positivity))
                    (mul_nonneg (hz0 x u) (hz0 x' u)) (by positivity)
              _ = _ := by field_simp
        _ = _ := by rw [← mul_sum, hY.row x' k hkn]; ring
    have e3 : ∑ u, G u * (f x u + f x' u) ≤ 8 * P.φ / P.s ^ 2 := by
      calc _ ≤ ∑ _u : Fin n, 4 / P.s ^ 2 * (2 * (P.φ / n)) := sum_le_sum fun u _ => by
            have b1 := (le_abs_self _).trans (hp.small x u)
            have b2 := (le_abs_self _).trans (hp.small x' u)
            have b3 : P.corr n k / n ≤ P.φ / n := by gcongr
            have b4 : 0 ≤ P.φ / n := (div_nonneg hcorr hn.le).trans b3
            calc G u * (f x u + f x' u) ≤ G u * (2 * (P.φ / n)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (hG0 u)
              _ ≤ _ := mul_le_mul_of_nonneg_right (hG4 u) (by positivity)
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring
    rw [e1]; linarith
  -- the exponential bound
  have key := exp_mean_le (q := p) (X := fun τ => -(P.L / n) * (A - G (τ x) - G (τ x')))
    (μ := P.L * (4 * P.ω / P.s ^ 4 + 8 * P.φ / P.s ^ 2) / n) (v := 144 * P.L ^ 2 / (P.s ^ 4 * n ^ 2))
    hp.nonneg hp.total
    (fun τ _ => by
      have h1 := hP.L_le
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc P.L / n * |A - G (τ x) - G (τ x')| ≤ P.L / n * (12 / P.s ^ 2) := by gcongr; exact habs τ
        _ = 12 * P.L / (P.s ^ 2 * n) := by field_simp
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h1)
    (by
      calc _ = P.L / n * -(∑ τ, p τ * (A - G (τ x) - G (τ x'))) := by
            rw [← sum_neg_distrib, mul_sum]; exact sum_congr rfl fun τ _ => by ring
        _ ≤ P.L / n * (4 * P.ω / P.s ^ 4 + 8 * P.φ / P.s ^ 2) := by gcongr; linarith
        _ = _ := by ring)
    (by
      calc _ ≤ ∑ τ, p τ * (144 * P.L ^ 2 / (P.s ^ 4 * n ^ 2)) := sum_le_sum fun τ _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg τ)
            calc (-(P.L / n) * (A - G (τ x) - G (τ x'))) ^ 2 = (P.L / n) ^ 2 * |A - G (τ x) - G (τ x')| ^ 2 := by
                  rw [sq_abs]; ring
              _ ≤ (P.L / n) ^ 2 * (12 / P.s ^ 2) ^ 2 := by gcongr; exact habs τ
              _ = _ := by field_simp; norm_num
        _ = _ := by rw [← sum_mul, hp.total, one_mul])
  set c' : ℝ := P.L * (1 / 2 - coDeg Y σ k x x' / n) + ((n : ℝ) - (k + 1 : ℕ)) * coStep P n with hc'
  calc ∑ τ, p τ * coPot P Y (Function.update σ k τ) (k + 1) x x'
      = Real.exp c' * ∑ τ, p τ * Real.exp (-(P.L / n) * (A - G (τ x) - G (τ x'))) := by
        rw [mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        rw [mul_left_comm, ← Real.exp_add, coPot, hnew τ]
        congr 2
        rw [hc']; ring
    _ ≤ Real.exp c' * _ := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add, coPot]
        congr 1
        rw [hc']; unfold coStep; push_cast; ring

end Marginals.Full
