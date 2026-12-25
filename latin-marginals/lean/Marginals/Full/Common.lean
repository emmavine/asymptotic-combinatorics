module

public import Marginals.Full.Assembly

@[expose] public section

/-!
# Facts shared by several steps (all proved)

Bounds on `tail`, `dens`, `env`, `corr`; the effect of one draw on `dens`; mean of a function of one row or one column under
a draw; degrees of the graph of free cells; the exponential bound used in the supermartingales.
-/

namespace Marginals.Full
open Finset

variable {n : ℕ} {P : Pars} {Y : Fin n → Fin n → ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin n)} {k : ℕ}

/-! ## Constants -/

theorem env_nonneg (hP : P.Valid n) (k : ℕ) : 0 ≤ P.env n k := by
  have h1 := hP.theta_pos
  have h2 : 0 < 54 / (P.ε * P.s ^ 2) := div_pos (by norm_num) (mul_pos hP.eps_pos (pow_pos hP.s_pos 2))
  have h3 := hP.K_ge
  have h4 : 0 ≤ P.K / n := div_nonneg (by linarith) (Nat.cast_nonneg n)
  unfold Pars.env
  positivity

theorem corr_le (hP : P.Valid n) (hk : k ≤ n) : P.corr n k ≤ P.φ := by
  have h1 := hP.theta_pos
  have hd : 0 < P.ε * P.s ^ 2 := mul_pos hP.eps_pos (pow_pos hP.s_pos 2)
  have h2 : 0 < 54 / (P.ε * P.s ^ 2) := div_pos (by norm_num) hd
  have h3 := hP.K_ge
  have hK : 0 ≤ P.K := by linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  refine le_trans ?_ hP.phi_ge
  unfold Pars.corr Pars.env
  gcongr
  calc (1 + P.K / n) ^ k ≤ Real.exp (P.K / n) ^ k := by
        gcongr; rw [add_comm]; exact Real.add_one_le_exp _
    _ = Real.exp (k * (P.K / n)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp P.K := by
        refine Real.exp_le_exp.2 ?_
        have : (k : ℝ) ≤ n := by exact_mod_cast hk
        calc (k : ℝ) * (P.K / n) ≤ n * (P.K / n) := by gcongr
          _ = P.K := by field_simp

theorem corr_nonneg (hP : P.Valid n) (k : ℕ) : 0 ≤ P.corr n k :=
  div_nonneg (mul_nonneg (by norm_num) (env_nonneg hP k)) (mul_nonneg hP.eps_pos.le (sq_nonneg _))

theorem s_le_half (hP : P.Valid n) : P.s ≤ 1 / 2 := hP.s_le_a.trans hP.a_le

theorem env_le_half (hP : P.Valid n) (hk : k ≤ n) : P.env n k ≤ 1 / 2 := by
  have h1 := corr_le hP hk
  have hs := hP.s_pos
  have hs2 := s_le_half hP
  have hd : 0 < P.ε * P.s ^ 2 := mul_pos hP.eps_pos (pow_pos hs 2)
  have h2 : P.φ ≤ 1 := by have := hP.phi_le_a; have := hP.a_le; linarith
  unfold Pars.corr at h1
  have h3 := (div_le_iff₀ hd).1 (h1.trans h2)
  have h4 : P.ε * P.s ^ 2 ≤ 1 := by
    have : P.s ^ 2 ≤ 1 := by nlinarith
    have := hP.eps_le; have := hP.eps_pos
    nlinarith
  linarith

/-- The allowed deviation grows enough to absorb the drift. -/
theorem env_step (hP : P.Valid n) (k : ℕ) : P.env n k + 3 * P.corr n k / n ≤ P.env n (k + 1) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have h0 := env_nonneg hP k
  have h1 : 3 * P.corr n k = 54 / (P.ε * P.s ^ 2) * P.env n k := by unfold Pars.corr; ring
  have h2 : P.env n (k + 1) = P.env n k + P.K * P.env n k / n := by unfold Pars.env; ring
  rw [h1, h2]
  have := hP.K_ge
  gcongr

/-! ## Tails and densities -/

theorem tail_succ (Y : Fin n → Fin n → ℕ → ℝ) (hk : k < n) (x u : Fin n) :
    tail Y k x u = Y x u k + tail Y (k + 1) x u := sum_eq_sum_Ico_succ_bot hk _

theorem weight_pos (hP : P.Valid n) (hY : Weight P.a P.ω Y) {j : ℕ} (hj : j < n) (x u : Fin n) : 0 < Y x u j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have ha := hP.a_pos
  exact (by positivity : 0 < P.a / n).trans_le (hY.lower x u j hj)

theorem tail_le_one (hP : P.Valid n) (hY : Weight P.a P.ω Y) (k : ℕ) (x u : Fin n) : tail Y k x u ≤ 1 := by
  rw [← hY.cell x u, range_eq_Ico]
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le k) le_rfl)
    fun j hj _ => (weight_pos hP hY (mem_Ico.1 hj).2 x u).le

theorem s_le_tail (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hk : k ≤ P.m) (x u : Fin n) : P.s ≤ tail Y k x u := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have ha := hP.a_pos
  have hkn : k ≤ n := hk.trans hP.m_lt.le
  calc P.s = P.ε * n * (P.a / n) := by unfold Pars.s; field_simp
    _ ≤ (n - P.m) * (P.a / n) := by gcongr; exact hP.rest_ge
    _ ≤ (n - k) * (P.a / n) := by gcongr
    _ = ∑ j ∈ Ico k n, P.a / n := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hkn]
    _ ≤ _ := sum_le_sum fun j hj => hY.lower x u j (mem_Ico.1 hj).2

theorem dens_nonneg (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hk : k ≤ P.m) (x u : Fin n) : 0 ≤ dens Y σ k x u := by
  have := hP.s_pos.trans_le (s_le_tail hP hY hk x u)
  unfold dens; split_ifs <;> positivity

theorem dens_le (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hk : k ≤ P.m) (x u : Fin n) : dens Y σ k x u ≤ 1 / P.s := by
  have hs := hP.s_pos
  unfold dens; split_ifs
  · exact one_div_le_one_div_of_le hs (s_le_tail hP hY hk x u)
  · positivity

theorem one_le_dens (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hk : k ≤ P.m) {x u : Fin n} (h : Free σ k x u) :
    1 ≤ dens Y σ k x u := by
  have h1 := hP.s_pos.trans_le (s_le_tail hP hY hk x u)
  rw [dens, if_pos h, le_div_iff₀ h1, one_mul]
  exact tail_le_one hP hY k x u

/-- Probability, up to the correction, that a cell is used at time `k`. -/
theorem use_le_half (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hk : k < P.m) (x u : Fin n) :
    Y x u k * dens Y σ k x u ≤ 1 / 2 := by
  have hs := hP.s_pos
  have hkn : k < n := hk.trans hP.m_lt
  calc Y x u k * dens Y σ k x u ≤ P.ω * (1 / P.s) :=
        mul_le_mul (hY.upper x u k hkn) (dens_le hP hY hk.le x u) (dens_nonneg hP hY hk.le x u) hP.omega_nonneg
    _ ≤ P.s / 2 * (1 / P.s) := by gcongr; exact hP.omega_half
    _ = 1 / 2 := by field_simp

theorem use_nonneg (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hk : k < P.m) (x u : Fin n) :
    0 ≤ Y x u k * dens Y σ k x u :=
  mul_nonneg (weight_pos hP hY (hk.trans hP.m_lt) x u).le (dens_nonneg hP hY hk.le x u)

theorem free_succ_update (τ : Equiv.Perm (Fin n)) (x u : Fin n) :
    Free (Function.update σ k τ) (k + 1) x u ↔ Free σ k x u ∧ τ x ≠ u := by
  constructor
  · intro h
    exact ⟨(free_update τ le_rfl x u).1 fun j hj => h j (by omega), by simpa using h k (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
    · exact (free_update τ le_rfl x u).2 h1 j h'
    · simpa using h2

/-- Effect of one draw on the densities. -/
theorem dens_update (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hk : k < P.m) (τ : Equiv.Perm (Fin n)) (x u : Fin n) :
    dens Y (Function.update σ k τ) (k + 1) x u =
      if τ x = u then 0 else dens Y σ k x u / (1 - Y x u k * dens Y σ k x u) := by
  have hkn : k < n := hk.trans hP.m_lt
  have h1 := hP.s_pos.trans_le (s_le_tail hP hY hk.le x u)
  have h2 := hP.s_pos.trans_le (s_le_tail hP hY (Nat.succ_le_of_lt hk) x u)
  by_cases hτ : τ x = u
  · rw [if_pos hτ, dens, if_neg fun h => ((free_succ_update τ x u).1 h).2 hτ]
  · rw [if_neg hτ]
    by_cases hf : Free σ k x u
    · rw [dens, if_pos ((free_succ_update τ x u).2 ⟨hf, hτ⟩), dens, if_pos hf]
      have h3 : tail Y (k + 1) x u = tail Y k x u - Y x u k := by rw [tail_succ Y hkn]; ring
      rw [h3] at h2 ⊢
      have h4 : 1 - Y x u k * (1 / tail Y k x u) = (tail Y k x u - Y x u k) / tail Y k x u := by field_simp
      rw [h4]
      field_simp
    · rw [dens, if_neg fun h => hf ((free_succ_update τ x u).1 h).1, dens, if_neg hf, zero_div]

/-! ## Means under a draw -/

variable {δ : ℝ} {f : Fin n → Fin n → ℝ} {p : Equiv.Perm (Fin n) → ℝ}

theorem IsDraw.mean_row (h : IsDraw Y σ k δ f p) (x : Fin n) (F : Fin n → ℝ) :
    ∑ τ, p τ * F (τ x) = ∑ u, (Y x u k * dens Y σ k x u + f x u) * F u := by
  simp_rw [← h.marginal, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  simp [ite_mul]

theorem IsDraw.mean_col (h : IsDraw Y σ k δ f p) (u : Fin n) (F : Fin n → ℝ) :
    ∑ τ, p τ * F (τ.symm u) = ∑ x, (Y x u k * dens Y σ k x u + f x u) * F x := by
  simp_rw [← h.marginal, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  have : ∀ x, (τ x = u) ↔ (x = τ.symm u) := fun x => ⟨fun e => by simp [← e], fun e => by simp [e]⟩
  simp [ite_mul, this]

/-- `e^t ≤ 1 + t + t²` in the mean: the only probabilistic inequality of the proof. -/
theorem exp_mean_le {ι : Type*} [Fintype ι] {q X : ι → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1)
    (hX : ∀ i, q i ≠ 0 → |X i| ≤ 1) {μ v : ℝ} (hμ : ∑ i, q i * X i ≤ μ) (hv : ∑ i, q i * X i ^ 2 ≤ v) :
    ∑ i, q i * Real.exp (X i) ≤ Real.exp (μ + v) := by
  have h2 : ∀ i, q i * Real.exp (X i) ≤ q i * (1 + X i + X i ^ 2) := by
    intro i
    rcases eq_or_ne (q i) 0 with h | h
    · simp [h]
    · have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hX i h))).2
      exact mul_le_mul_of_nonneg_left (by linarith) (h0 i)
  calc ∑ i, q i * Real.exp (X i) ≤ ∑ i, q i * (1 + X i + X i ^ 2) := sum_le_sum fun i _ => h2 i
    _ = 1 + ∑ i, q i * X i + ∑ i, q i * X i ^ 2 := by
        simp only [mul_add, mul_one, sum_add_distrib, h1]
    _ ≤ (μ + v) + 1 := by linarith
    _ ≤ _ := Real.add_one_le_exp _

/-! ## Degrees of the graph of free cells -/

theorem card_free_row (h : Compatible σ k) (x : Fin n) : (univ.filter fun u => Free σ k x u).card = n - k := by
  have h1 : (univ.filter fun u => Free σ k x u) = univ \ (range k).image fun j => σ j x := by
    ext u; rw [mem_filter, mem_sdiff, mem_image]; simp [Free]
  have h2 : ((range k).image fun j => σ j x).card = k := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    have hi := mem_range.1 hi; have hj := mem_range.1 hj
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact absurd e (h j hj x i hl)
    · rfl
    · exact absurd e.symm (h i hi x j hl)
  rw [h1, card_sdiff_of_subset (subset_univ _), h2, card_univ, Fintype.card_fin]

theorem card_free_col (h : Compatible σ k) (u : Fin n) : (univ.filter fun x => Free σ k x u).card = n - k := by
  have h1 : (univ.filter fun x => Free σ k x u) = univ \ (range k).image fun j => (σ j).symm u := by
    ext x
    rw [mem_filter, mem_sdiff, mem_image]
    simp only [Free, mem_univ, true_and, mem_range, not_exists, not_and]
    exact forall₂_congr fun j _ => not_congr
      ⟨fun e => by rw [← e, Equiv.symm_apply_apply], fun e => by rw [← e, Equiv.apply_symm_apply]⟩
  have h2 : ((range k).image fun j => (σ j).symm u).card = k := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    have hi := mem_range.1 hi; have hj := mem_range.1 hj
    have key : ∀ {i j}, j < k → i < j → (σ i).symm u = (σ j).symm u → False := fun {i j} hj hl e =>
      h j hj ((σ j).symm u) i hl (by rw [Equiv.apply_symm_apply, ← e, Equiv.apply_symm_apply])
    rcases lt_trichotomy i j with hl | rfl | hl
    · exact (key hj hl e).elim
    · rfl
    · exact (key hi hl e.symm).elim
  rw [h1, card_sdiff_of_subset (subset_univ _), h2, card_univ, Fintype.card_fin]

end Marginals.Full
