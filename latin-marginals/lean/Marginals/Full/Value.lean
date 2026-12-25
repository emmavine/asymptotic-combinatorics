module

public import Marginals.Full.Common

@[expose] public section

/-!
# The value of a linear form along the construction; completion by the last symbols
-/

namespace Marginals.Full
open Finset

variable {n : ℕ} {P : Pars} {l Y : Fin n → Fin n → ℕ → ℝ} {σ : ℕ → Equiv.Perm (Fin n)} {k : ℕ}

/-! ## The value -/

theorem mass_nonneg' (hP : P.Valid n) (hY : Weight P.a P.ω Y) : 0 ≤ mass l Y := mass_nonneg hP.a_pos hY

/-- The coefficients of the densities are controlled by the size of the form. -/
theorem sum_abs_coef_le (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hc : lastCost l Y P.m ≤ mass l Y) (k : ℕ) :
    ∑ x, ∑ u, |coef l Y P.m k x u| ≤ 2 * mass l Y := by
  have hmn : (0 : ℝ) < (n : ℝ) - P.m := by
    have : (P.m : ℝ) < n := by exact_mod_cast hP.m_lt
    linarith
  have h1 : ∑ x, ∑ u, |coef l Y P.m k x u| ≤ ∑ x, ∑ u, (∑ j ∈ range n, |l x u j| * Y x u j +
      (∑ j ∈ Ico P.m n, |l x u j|) * tail Y P.m x u / ((n : ℝ) - P.m)) := by
    refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
    have ht : 0 ≤ tail Y P.m x u := hP.s_pos.le.trans (s_le_tail hP hY le_rfl x u)
    have h2 : |∑ j ∈ Ico k P.m, l x u j * Y x u j| ≤ ∑ j ∈ range n, |l x u j| * Y x u j := by
      calc _ ≤ ∑ j ∈ Ico k P.m, |l x u j * Y x u j| := abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Ico k P.m, |l x u j| * Y x u j := by
            refine sum_congr rfl fun j hj => ?_
            rw [abs_mul, abs_of_pos (weight_pos hP hY ((mem_Ico.1 hj).2.trans hP.m_lt) x u)]
        _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ =>
              mul_nonneg (abs_nonneg _) (weight_pos hP hY (mem_range.1 hj) x u).le
            exact mem_range.2 ((mem_Ico.1 hj).2.trans hP.m_lt)
    have h3 : 0 ≤ (∑ j ∈ Ico P.m n, |l x u j|) * tail Y P.m x u / ((n : ℝ) - P.m) := by positivity
    unfold coef
    calc _ ≤ |∑ j ∈ Ico k P.m, l x u j * Y x u j| +
          |(∑ j ∈ Ico P.m n, |l x u j|) * tail Y P.m x u / ((n : ℝ) - P.m)| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg h3]; gcongr
  have h2 : ∑ x, ∑ u, (∑ j ∈ range n, |l x u j| * Y x u j +
      (∑ j ∈ Ico P.m n, |l x u j|) * tail Y P.m x u / ((n : ℝ) - P.m)) = mass l Y + lastCost l Y P.m := by
    simp only [mass, lastCost, sum_add_distrib]
  linarith

theorem coef_succ (hk : k < P.m) (x u : Fin n) :
    coef l Y P.m k x u = l x u k * Y x u k + coef l Y P.m (k + 1) x u := by
  unfold coef
  rw [sum_eq_sum_Ico_succ_bot hk]; ring

/-- Exact mean of the value after one draw. -/
theorem mean_value (hP : P.Valid n) (hY : Weight P.a P.ω Y) (hk : k < P.m) {δ : ℝ} {f : Fin n → Fin n → ℝ}
    {p : Equiv.Perm (Fin n) → ℝ} (hp : IsDraw Y σ k δ f p) :
    ∑ τ, p τ * value l Y P.m (Function.update σ k τ) (k + 1) = value l Y P.m σ k +
      ∑ x, ∑ u, (l x u k * f x u - coef l Y P.m (k + 1) x u *
        (dens Y σ k x u / (1 - Y x u k * dens Y σ k x u) * f x u)) := by
  -- the new cells
  have h1 : ∀ x, ∑ τ, p τ * l x (τ x) k = ∑ u, (Y x u k * dens Y σ k x u + f x u) * l x u k :=
    fun x => hp.mean_row x fun u => l x u k
  -- the new densities
  have h2 : ∀ x u, ∑ τ, p τ * dens Y (Function.update σ k τ) (k + 1) x u =
      dens Y σ k x u - dens Y σ k x u / (1 - Y x u k * dens Y σ k x u) * f x u := by
    intro x u
    have h3 := hp.mean_row x fun v => if v = u then 0 else dens Y σ k x u / (1 - Y x u k * dens Y σ k x u)
    have h4 : (0 : ℝ) < 1 - Y x u k * dens Y σ k x u := by have := use_le_half (σ := σ) hP hY hk x u; linarith
    have h5 : ∑ v, (Y x v k * dens Y σ k x v + f x v) = 1 := by
      have h := hp.mean_row x fun _ => 1
      simp only [mul_one] at h
      rw [← h, hp.total]
    calc _ = ∑ τ, p τ * (if τ x = u then 0 else dens Y σ k x u / (1 - Y x u k * dens Y σ k x u)) :=
          sum_congr rfl fun τ _ => by rw [dens_update hP hY hk]
      _ = _ := h3
      _ = (∑ v, (Y x v k * dens Y σ k x v + f x v)) * (dens Y σ k x u / (1 - Y x u k * dens Y σ k x u)) -
          (Y x u k * dens Y σ k x u + f x u) * (dens Y σ k x u / (1 - Y x u k * dens Y σ k x u)) := by
          rw [sum_mul, eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_univ u), ← sum_erase_add univ
            (fun v => (Y x v k * dens Y σ k x v + f x v) * (dens Y σ k x u / (1 - Y x u k * dens Y σ k x u))) (mem_univ u),
            if_pos rfl, mul_zero, add_zero]
          congr 1
          exact sum_congr rfl fun v hv => by rw [if_neg (ne_of_mem_erase hv)]
      _ = _ := by
          rw [h5]
          have h6 : (1 - Y x u k * dens Y σ k x u) * (dens Y σ k x u / (1 - Y x u k * dens Y σ k x u)) = dens Y σ k x u :=
            mul_div_cancel₀ _ h4.ne'
          linear_combination h6
  have h3 : ∀ τ : Equiv.Perm (Fin n), value l Y P.m (Function.update σ k τ) (k + 1) =
      ∑ j ∈ range k, ∑ x, l x (σ j x) j + (∑ x, l x (τ x) k +
        ∑ x, ∑ u, coef l Y P.m (k + 1) x u * dens Y (Function.update σ k τ) (k + 1) x u) := by
    intro τ
    rw [value, sum_range_succ, Function.update_self, add_assoc]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_range.1 hj).ne]
  simp only [h3, mul_add, sum_add_distrib, ← sum_mul, hp.total, one_mul]
  have e1 : ∑ τ, p τ * ∑ x, l x (τ x) k = ∑ x, ∑ u, (Y x u k * dens Y σ k x u + f x u) * l x u k := by
    simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun x _ => h1 x
  have e2 : ∑ τ, p τ * ∑ x, ∑ u, coef l Y P.m (k + 1) x u * dens Y (Function.update σ k τ) (k + 1) x u =
      ∑ x, ∑ u, coef l Y P.m (k + 1) x u *
        (dens Y σ k x u - dens Y σ k x u / (1 - Y x u k * dens Y σ k x u) * f x u) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← h2, mul_sum]
    exact sum_congr rfl fun τ _ => by ring
  rw [e1, e2, value, add_assoc]
  congr 1
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  rw [coef_succ hk]; ring

theorem valueStep : ValueStep := by
  intro n P hP Y hY l hc σ k hk hg f p hp
  rw [mean_value hP hY hk hp]
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have hs := hP.s_pos
  have hφ := hP.phi_pos
  have hf : ∀ x u, |f x u| ≤ P.φ / n := fun x u =>
    (hp.small x u).trans (by gcongr; exact corr_le hP (hk.trans hP.m_lt).le)
  have hg : ∀ x u, |dens Y σ k x u / (1 - Y x u k * dens Y σ k x u) * f x u| ≤ 2 / P.s * (P.φ / n) := by
    intro x u
    have h1 := use_le_half (σ := σ) hP hY hk x u
    have h2 := dens_nonneg (σ := σ) hP hY hk.le x u
    have h3 := dens_le (σ := σ) hP hY hk.le x u
    have h4 : 0 ≤ dens Y σ k x u / (1 - Y x u k * dens Y σ k x u) := div_nonneg h2 (by linarith)
    have h5 : dens Y σ k x u / (1 - Y x u k * dens Y σ k x u) ≤ 2 / P.s := by
      calc _ ≤ 1 / P.s / (1 / 2) := by gcongr; linarith
        _ = _ := by ring
    rw [abs_mul, abs_of_nonneg h4]
    exact mul_le_mul h5 (hf x u) (abs_nonneg _) (by positivity)
  have h1 : -(P.φ / n * (∑ x, ∑ u, |l x u k|) + 2 / P.s * (P.φ / n) * ∑ x, ∑ u, |coef l Y P.m (k + 1) x u|) ≤
      ∑ x, ∑ u, (l x u k * f x u - coef l Y P.m (k + 1) x u *
        (dens Y σ k x u / (1 - Y x u k * dens Y σ k x u) * f x u)) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
    have h2 : |l x u k * f x u| ≤ P.φ / n * |l x u k| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hf x u) (abs_nonneg _)
    have h3 : |coef l Y P.m (k + 1) x u * (dens Y σ k x u / (1 - Y x u k * dens Y σ k x u) * f x u)| ≤
        2 / P.s * (P.φ / n) * |coef l Y P.m (k + 1) x u| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hg x u) (abs_nonneg _)
    have h4 := (abs_le.1 h2).1
    have h5 := (abs_le.1 h3).2
    linarith
  have h2 := sum_abs_coef_le hP hY hc (k + 1)
  have h3 : 2 / P.s * (P.φ / n) * ∑ x, ∑ u, |coef l Y P.m (k + 1) x u| ≤ 2 / P.s * (P.φ / n) * (2 * mass l Y) := by
    gcongr
  have h4 : P.φ / n * (∑ x, ∑ u, |l x u k| + 4 / P.s * mass l Y) =
      P.φ / n * (∑ x, ∑ u, |l x u k|) + 2 / P.s * (P.φ / n) * (2 * mass l Y) := by ring
  rw [h4]
  linarith

theorem valueRange : ValueRange := by
  intro n P hP Y hY l hc σ k hk
  have hn : (0 : ℝ) < n := by exact_mod_cast hP.n_pos
  have hs := hP.s_pos
  have ha := hP.a_pos
  have hM := mass_nonneg' (l := l) hP hY
  -- the part already built
  have h1 : ∑ j ∈ range k, ∑ x, l x (σ j x) j ≤ n / P.a * mass l Y := by
    calc ∑ j ∈ range k, ∑ x, l x (σ j x) j ≤ ∑ j ∈ range k, ∑ x, ∑ u, |l x u j| := by
          refine sum_le_sum fun j _ => sum_le_sum fun x _ => (le_abs_self _).trans ?_
          exact single_le_sum (f := fun u => |l x u j|) (fun u _ => abs_nonneg _) (mem_univ (σ j x))
      _ ≤ ∑ j ∈ range n, ∑ x, ∑ u, |l x u j| :=
          sum_le_sum_of_subset_of_nonneg (range_mono (hk.trans hP.m_lt.le)) fun j _ _ => by positivity
      _ = ∑ x, ∑ u, ∑ j ∈ range n, |l x u j| := by
          rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
      _ ≤ ∑ x, ∑ u, ∑ j ∈ range n, n / P.a * (|l x u j| * Y x u j) := by
          refine sum_le_sum fun x _ => sum_le_sum fun u _ => sum_le_sum fun j hj => ?_
          have := hY.lower x u j (mem_range.1 hj)
          have h2 : 1 ≤ n / P.a * Y x u j := by
            calc (1 : ℝ) = n / P.a * (P.a / n) := by field_simp
              _ ≤ _ := by gcongr
          calc |l x u j| = |l x u j| * 1 := (mul_one _).symm
            _ ≤ |l x u j| * (n / P.a * Y x u j) := by gcongr
            _ = _ := by ring
      _ = _ := by simp only [mass, mul_sum]
  -- the part still to come, at any time
  have h2 : ∀ (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ), k ≤ P.m → ∀ B : ℝ, (∀ x u, dens Y σ k x u ≤ B) →
      |∑ x, ∑ u, coef l Y P.m k x u * dens Y σ k x u| ≤ B * (2 * mass l Y) := by
    intro σ k hk B hB
    have hB0 : 0 ≤ B := by
      have i : Fin n := ⟨0, hP.n_pos⟩
      exact (dens_nonneg hP hY hk i i).trans (hB i i)
    calc _ ≤ ∑ x, ∑ u, |coef l Y P.m k x u| * B := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
          rw [abs_mul, abs_of_nonneg (dens_nonneg hP hY hk x u)]
          exact mul_le_mul_of_nonneg_left (hB x u) (abs_nonneg _)
      _ = B * ∑ x, ∑ u, |coef l Y P.m k x u| := by simp only [mul_sum, mul_comm]
      _ ≤ _ := by gcongr; exact sum_abs_coef_le hP hY hc k
  have h3 := (abs_le.1 (h2 σ k hk (1 / P.s) fun x u => dens_le hP hY hk x u)).2
  have h4 := (abs_le.1 (h2 σ 0 (Nat.zero_le _) 1 fun x u => by
    have : tail Y 0 x u = 1 := by rw [← hY.cell x u, tail, range_eq_Ico]
    simp [dens, Free, this])).1
  have h5 := mul_le_mul_of_nonneg_right hP.n_large hM
  simp only [value, range_zero, sum_empty, zero_add]
  have e1 : 2 * n / P.a * mass l Y = n / P.a * mass l Y + n / P.a * mass l Y := by ring
  have e2 : (2 / P.s + 2) * mass l Y = 1 / P.s * (2 * mass l Y) + 1 * (2 * mass l Y) := by ring
  rw [e1]; rw [e2] at h5
  linarith

/-! ## Completion -/

/-- Birkhoff: the uniform law on the free cells is a mixture of permutations. -/
theorem exists_free_law (hk : k < n) (h : Compatible σ k) : ∃ p : Equiv.Perm (Fin n) → ℝ,
    (∀ τ, 0 ≤ p τ) ∧ ∑ τ, p τ = 1 ∧ (∀ τ, p τ ≠ 0 → ∀ x, Free σ k x (τ x)) ∧
      ∀ x u, ∑ τ with τ x = u, p τ = if Free σ k x u then 1 / ((n : ℝ) - k) else 0 := by
  classical
  have hq : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  let B : Matrix (Fin n) (Fin n) ℝ := fun x u => if Free σ k x u then 1 / ((n : ℝ) - k) else 0
  have hB : B ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun x u => ?_, fun x => ?_, fun u => ?_⟩
    · simp only [B]; split_ifs <;> positivity
    · simp only [B]
      rw [← sum_filter, sum_const, card_free_row h, nsmul_eq_mul, Nat.cast_sub hk.le]; field_simp
    · simp only [B]
      rw [← sum_filter, sum_const, card_free_col h, nsmul_eq_mul, Nat.cast_sub hk.le]; field_simp
  obtain ⟨p, hp0, hp1, hp⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hB
  have hm : ∀ x u, ∑ τ with τ x = u, p τ = B x u := by
    intro x u
    have h1 := congrFun (congrFun hp x) u
    rw [Matrix.sum_apply] at h1
    rw [← h1, sum_filter]
    refine sum_congr rfl fun τ _ => ?_
    simp [Matrix.smul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  refine ⟨p, hp0, hp1, fun τ hτ x => ?_, hm⟩
  by_contra hf
  have h1 := hm x (τ x)
  simp only [B, if_neg hf] at h1
  exact hτ ((sum_eq_zero_iff_of_nonneg fun τ _ => hp0 τ).1 h1 τ (by simp))

/-- Mean value of the last symbols, when the free cells of time `k` are shared equally between them. -/
noncomputable def rest (l : Fin n → Fin n → ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  ∑ j ∈ Ico k n, ∑ x, ∑ u, (if Free σ k x u then l x u j else 0) / ((n : ℝ) - k)

/-- One more symbol, without loss. -/
theorem rest_step (l : Fin n → Fin n → ℕ → ℝ) (hk : k < n) (h : Compatible σ k) :
    ∃ τ : Equiv.Perm (Fin n), (∀ x, Free σ k x (τ x)) ∧
      rest l σ k ≤ ∑ x, l x (τ x) k + rest l (Function.update σ k τ) (k + 1) := by
  classical
  obtain ⟨p, hp0, hp1, hpf, hpm⟩ := exists_free_law hk h
  have hq : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hk
    linarith
  have hmean : ∀ (x : Fin n) (F : Fin n → ℝ),
      ∑ τ, p τ * F (τ x) = ∑ u, (if Free σ k x u then 1 / ((n : ℝ) - k) else 0) * F u := by
    intro x F
    simp_rw [← hpm, sum_filter, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    simp [ite_mul]
  -- the cells of the symbol `k`
  have h1 : ∑ τ, p τ * ∑ x, l x (τ x) k = ∑ x, ∑ u, (if Free σ k x u then l x u k else 0) / ((n : ℝ) - k) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [hmean x fun u => l x u k]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  -- the cells left to the other symbols
  have h2 : ∑ τ, p τ * rest l (Function.update σ k τ) (k + 1) =
      ∑ j ∈ Ico (k + 1) n, ∑ x, ∑ u, (if Free σ k x u then l x u j else 0) / ((n : ℝ) - k) := by
    simp only [rest, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    have hj := mem_Ico.1 hj
    have hq' : (0 : ℝ) < (n : ℝ) - (k + 1 : ℕ) := by
      have : ((k + 1 : ℕ) : ℝ) < n := by exact_mod_cast lt_of_le_of_lt hj.1 hj.2
      linarith
    simp only [free_succ_update]
    by_cases hf : Free σ k x u
    · simp only [hf, true_and, if_true]
      have h3 := hmean x fun v => (if v ≠ u then l x u j else 0) / ((n : ℝ) - (k + 1 : ℕ))
      rw [h3]
      have h4 : ∀ v, (if Free σ k x v then 1 / ((n : ℝ) - k) else 0) *
          ((if v ≠ u then l x u j else 0) / ((n : ℝ) - (k + 1 : ℕ))) =
          (if Free σ k x v then 1 else 0) * (1 / ((n : ℝ) - k) * (l x u j / ((n : ℝ) - (k + 1 : ℕ)))) -
            if v = u then 1 / ((n : ℝ) - k) * (l x u j / ((n : ℝ) - (k + 1 : ℕ))) else 0 := by
        intro v
        by_cases hv : v = u
        · subst hv; simp [hf]
        · simp only [ne_eq, hv, not_false_eq_true, if_true, if_false, sub_zero]
          split_ifs <;> ring
      simp only [h4, sum_sub_distrib, ← sum_mul, sum_ite_eq', mem_univ, if_true]
      rw [sum_boole, card_free_row h, Nat.cast_sub hk.le]
      have h5 : (n : ℝ) - (k + 1 : ℕ) = ((n : ℝ) - k) - 1 := by push_cast; ring
      rw [h5] at hq' ⊢
      field_simp
    · simp [hf]
  have h3 : rest l σ k ≤ ∑ τ, p τ * (∑ x, l x (τ x) k + rest l (Function.update σ k τ) (k + 1)) := by
    simp only [mul_add, sum_add_distrib]
    rw [h1, h2, rest, sum_eq_sum_Ico_succ_bot hk]
  obtain ⟨τ, hτ, hle⟩ := exists_of_weighted hp0 hp1 h3
  exact ⟨τ, hpf τ hτ, hle⟩

theorem completion : Completion := by
  intro n m hm σ hσ l
  have key : ∀ d, m + d ≤ n → ∃ σ' : ℕ → Equiv.Perm (Fin n), (∀ j < m, σ' j = σ j) ∧ Compatible σ' (m + d) ∧
      rest l σ m ≤ ∑ j ∈ Ico m (m + d), ∑ x, l x (σ' j x) j + rest l σ' (m + d) := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨σ, fun _ _ => rfl, hσ, by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨σ', h1, h2, h3⟩ := ih (by omega)
      obtain ⟨τ, hτ, h4⟩ := rest_step l (by omega : m + d < n) h2
      refine ⟨Function.update σ' (m + d) τ, fun j hj => ?_, h2.update hτ, ?_⟩
      · rw [Function.update_of_ne (by omega), h1 j hj]
      · rw [← add_assoc, sum_Ico_succ_top (by omega), Function.update_self]
        have h5 : ∑ j ∈ Ico m (m + d), ∑ x, l x (Function.update σ' (m + d) τ j x) j =
            ∑ j ∈ Ico m (m + d), ∑ x, l x (σ' j x) j := by
          refine sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (mem_Ico.1 hj).2.ne]
        rw [h5]; linarith
  obtain ⟨σ', h1, h2, h3⟩ := key (n - m) (by omega)
  rw [Nat.add_sub_cancel' hm.le] at h2 h3
  refine ⟨σ', h1, h2, ?_⟩
  have h4 : rest l σ' n = 0 := by simp [rest]
  rw [h4, add_zero] at h3
  exact h3

end Marginals.Full
