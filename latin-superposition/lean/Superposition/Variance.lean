module

public import Superposition.MainVar

/-!
# The variance from its steps: conclusion
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-! ## The theorem -/

/-- The variance is the mean of the variances for a fixed `U`. -/
theorem varR_eq {J K : Fin n → Perm (Fin n)} (hJ : LatinSeq.IsLatinSquare J) (hK : LatinSeq.IsLatinSquare K) :
    varR J K = av (varV (par J) (par K)) := by
  have mean := theoremMean n J K hJ hK
  unfold varR
  rw [average_eq]
  congr 1; funext U
  unfold varV
  congr 1; funext V
  have := numPairs_add_missing hJ hK U V
  have t : (numPairs J K U V : ℝ) + missing (par J) (par K) U V = (n : ℝ) ^ 2 := by exact_mod_cast this
  rw [mean]
  unfold dr
  rw [show (numPairs J K U V : ℝ) = (n : ℝ) ^ 2 - missing (par J) (par K) U V by linarith]
  ring

theorem varianceRate_of_steps (A : PairFormula) (M : TieMoment) (Q : QuadLink) (H : MeanH) : VarianceRate := by
  obtain ⟨C₁, C₁0, n₁, A⟩ := varV_close A
  obtain ⟨C₂, C₂0, n₂, M⟩ := av_errL M
  obtain ⟨C₃, C₃0, n₃, H⟩ := H
  refine ⟨C₁ * (1 + C₂) + C₃, by positivity, max (max n₁ n₂) (max n₃ 1), fun n hn J K hJ hK => ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have h3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h4 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have n0 : (0 : ℝ) < n := by exact_mod_cast h4
  set a := par J with ha'
  set b := par K with hb'
  have ha := par_latin hJ
  have hb := par_latin hK
  have mean := theoremMean n J K hJ hK
  have v : varR J K = av (varV a b) := by
    unfold varR
    rw [average_eq]
    congr 1; funext U
    unfold varV
    congr 1; funext V
    have := numPairs_add_missing hJ hK U V
    have t : (numPairs J K U V : ℝ) + missing a b U V = (n : ℝ) ^ 2 := by exact_mod_cast this
    rw [mean]
    unfold dr
    rw [show (numPairs J K U V : ℝ) = (n : ℝ) ^ 2 - missing a b U V by linarith]
    ring
  set e2 := Real.exp (-2) with he2
  have e2p : 0 < e2 := Real.exp_pos _
  have e2l : e2 ≤ 1 := by rw [he2]; exact Real.exp_le_one_iff.2 (by norm_num)
  have rho_eq : ∀ L : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare L → rho L = (quad (par L) : ℝ) / n ^ 3 := by
    intro L hL
    unfold rho
    rw [Q n L hL]; push_cast; ring
  have hv : |av (varV a b) - ((n : ℝ) ^ 2 * (Real.exp (-1) - 5 / 2 * e2) + e2 / (2 * n ^ 2) * av (pairsH a b))| ≤
      C₁ * (n + av (errL a b) / (n : ℝ) ^ 3) := by
    have x : av (varV a b) - ((n : ℝ) ^ 2 * (Real.exp (-1) - 5 / 2 * e2) + e2 / (2 * n ^ 2) * av (pairsH a b)) =
        av fun U => varV a b U - ((n : ℝ) ^ 2 * (Real.exp (-1) - 5 / 2 * e2) + e2 / (2 * n ^ 2) * pairsH a b U) := by
      rw [av_sub, av_add, av_const, av_mul]
    rw [x]
    refine (abs_av_le _).trans ((av_mono fun U => A n h1 a b hb U).trans (le_of_eq ?_))
    simp only [av_mul, av_add, av_const, div_eq_inv_mul]
  have hh := H n h3 a b ha hb
  have hm := M n h2 a b ha hb
  rw [← rho_eq J hJ, ← rho_eq K hK] at hh
  have hm' : av (errL a b) / (n : ℝ) ^ 3 ≤ C₂ * n := by
    rw [div_le_iff₀ (by positivity)]
    exact hm.trans (le_of_eq (by ring))
  have hh' : |e2 / (2 * n ^ 2) * (av (pairsH a b) - (n : ℝ) ^ 4 * (1 + rho J * rho K))| ≤ C₃ * n := by
    rw [abs_mul, abs_of_pos (show 0 < e2 / (2 * (n : ℝ) ^ 2) by positivity)]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    have x : e2 / (2 * (n : ℝ) ^ 2) * (C₃ * (n : ℝ) ^ 3) = e2 / 2 * (C₃ * n) := by field_simp
    rw [x]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have x : varR J K - (n : ℝ) ^ 2 * sigma2 J K =
      (av (varV a b) - ((n : ℝ) ^ 2 * (Real.exp (-1) - 5 / 2 * e2) + e2 / (2 * n ^ 2) * av (pairsH a b))) +
        e2 / (2 * n ^ 2) * (av (pairsH a b) - (n : ℝ) ^ 4 * (1 + rho J * rho K)) := by
    rw [v]; unfold sigma2
    rw [← he2]
    field_simp
    ring
  rw [x]
  refine (abs_add_le _ _).trans ((add_le_add hv hh').trans ?_)
  have := mul_le_mul_of_nonneg_left (add_le_add_left hm' (n : ℝ)) C₁0
  linarith [show C₁ * (n + C₂ * n) + C₃ * n = (C₁ * (1 + C₂) + C₃) * n by ring]

theorem variance_of_rate (h : VarianceRate) : TheoremVariance := by
  obtain ⟨C, C0, n₀, h⟩ := h
  intro ε hε
  refine ⟨max n₀ (max 1 ⌈C / ε⌉₊), fun n hn J K hJ hK => ?_⟩
  have h1 : n₀ ≤ n := (le_max_left _ _).trans hn
  have h2 : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h3 : C / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have n0 : (0 : ℝ) < n := by exact_mod_cast h2
  have k := h n h1 J K hJ hK
  have x : varR J K / (n : ℝ) ^ 2 - sigma2 J K = (varR J K - (n : ℝ) ^ 2 * sigma2 J K) / (n : ℝ) ^ 2 := by field_simp
  rw [x, abs_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity), div_le_iff₀ (by positivity)]
  refine k.trans ?_
  rw [div_le_iff₀ hε] at h3
  have := mul_le_mul_of_nonneg_right h3 n0.le
  linarith [show (n : ℝ) * ε * n = ε * (n : ℝ) ^ 2 by ring]

end Superposition
