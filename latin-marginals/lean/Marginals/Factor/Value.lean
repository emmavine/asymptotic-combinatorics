module

public import Marginals.Factor.Common

@[expose] public section

/-!
# Modified weights; value of a linear form along the construction; degrees at the end

Sections 3, 6 and 7 of `PROOF_ONE_FACTORIZATIONS.md`.
-/

namespace Marginals.Factor
open Finset Marginals.Full

variable {h : ℕ} {S : Setup} {a₀ ω₀ : ℝ} {l Y : Vtx h → Vtx h → ℕ → ℝ} {σ : ℕ → Equiv.Perm (Vtx h)} {k : ℕ}

/-! ## The modified weights -/

/-- The targets at a vertex add up to `q`. -/
theorem sum_tgt (H : S.Valid h a₀ ω₀) (x : Vtx h) : ∑ u ∈ univ.erase x, S.tgt x u = S.q := by
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast H.h_pos
  have h1 : ∑ u, S.tgt x u = h * S.γ + h * S.β := by
    unfold Setup.tgt target
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    rcases x with ⟨i, b⟩
    cases b <;> simp <;> ring
  have h2 : S.tgt x x = S.γ := by simp [Setup.tgt, target]
  have h3 := add_sum_erase univ (fun u => S.tgt x u) (mem_univ x)
  rw [h1, h2] at h3
  linarith [H.beta_eq]

theorem shiftedWeight : ShiftedWeight := by
  intro h S a₀ ω₀ H Y hY hlast
  have hn := H.n_pos
  have hm : (0 : ℝ) < S.m := by exact_mod_cast H.m_pos
  have hb : (0 : ℝ) < S.b := by exact_mod_cast H.b_pos
  have hml := H.m_lt
  have hbm : 0 < 3 / ((S.b : ℝ) * S.m) := by positivity
  have hP := H.pars.a_pos
  have ha₀ : 0 < a₀ := by
    have h1 := H.low
    have h2 : 0 < S.P.a / (2 * h : ℕ) := by positivity
    have h3 : 0 < a₀ / (2 * h : ℕ) := by linarith
    by_contra hc
    exact absurd h3 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hn.le))
  have hY0 : ∀ x u, ∀ j < 2 * h - 1, 0 ≤ Y x u j := fun x u j hj => by
    by_cases hx : x = u
    · subst hx; rw [hY.diag]
    · exact (by positivity : 0 ≤ a₀ / (2 * h : ℕ)).trans (hY.lower x u hx j hj)
  have hA0 : ∀ x u, 0 ≤ ∑ i ∈ Ico S.m (2 * h - 1), Y x u i := fun x u =>
    sum_nonneg fun j hj => hY0 x u j (mem_Ico.1 hj).2
  have e3 : 3 / ((S.b : ℝ) * S.m) = 3 / S.b / S.m := by field_simp
  -- size of the modification
  have hup : ∀ x u, (∑ i ∈ Ico S.m (2 * h - 1), Y x u i - S.tgt x u) / S.m ≤ 3 / (S.b * S.m) := fun x u => by
    rw [e3]; gcongr; linarith [hlast x u, H.tgt_pos x u]
  have hlo : ∀ x u, -(3 / (S.b * S.m)) ≤ (∑ i ∈ Ico S.m (2 * h - 1), Y x u i - S.tgt x u) / S.m := fun x u => by
    rw [e3, ← neg_div]; gcongr; linarith [hA0 x u, H.tgt_le x u, H.beta_le]
  refine ⟨fun x u j => ?_, fun x j => ?_, fun x u hx j hj => ?_, fun x u j hj => ?_, fun x u hx => ?_, fun x j hj => ?_⟩
  · have ht : S.tgt x u = S.tgt u x := by simp only [Setup.tgt, target, eq_comm (a := x.2)]
    unfold shifted
    simp only [hY.symm x u, ht, eq_comm (a := x)]
  · simp [shifted]
  · rw [shifted, if_neg hx]
    linarith [hY.lower x u hx j (by omega), hlo x u, H.low]
  · unfold shifted
    split_ifs
    · exact H.pars.omega_nonneg
    · linarith [hY.upper x u j (by omega), hup x u, H.up]
  · simp only [shifted, if_neg hx]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm.ne', ← hY.cell x u hx,
      ← sum_range_add_sum_Ico _ hml.le]
    ring
  · have h1 : ∑ u, shifted Y S.m S.tgt x u j =
        ∑ u ∈ univ.erase x, (Y x u j + (∑ i ∈ Ico S.m (2 * h - 1), Y x u i - S.tgt x u) / S.m) := by
      rw [← add_sum_erase _ _ (mem_univ x)]
      simp only [shifted, if_true, zero_add]
      exact sum_congr rfl fun u hu => if_neg (ne_of_mem_erase hu).symm
    have h2 : ∀ j < 2 * h - 1, ∑ u ∈ univ.erase x, Y x u j = 1 := fun j hj => by
      have := add_sum_erase univ (fun u => Y x u j) (mem_univ x)
      rw [hY.diag, zero_add] at this
      rw [this]; exact hY.row x j hj
    have h3 : ∑ u ∈ univ.erase x, ∑ i ∈ Ico S.m (2 * h - 1), Y x u i = S.q := by
      rw [sum_comm, sum_congr rfl fun i hi => h2 i (mem_Ico.1 hi).2, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      congr 1
      have := H.total; omega
    rw [h1, sum_add_distrib, h2 j (by omega), ← sum_div, sum_sub_distrib, h3, sum_tgt H, sub_self, zero_div, add_zero]

/-! ## The value -/

theorem mass_nonneg (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) : 0 ≤ mass l Y S.m :=
  sum_nonneg fun x _ => sum_nonneg fun u _ => sum_nonneg fun j hj =>
    mul_nonneg (abs_nonneg _) (weight_nonneg H hY (mem_range.1 hj) x u)

theorem sum_abs_coef_le (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) {M : ℝ} (hM : mass l Y S.m ≤ M)
    (hc : lastCost S l ≤ M) (k : ℕ) : ∑ x, ∑ u, |coef S l Y k x u| ≤ 2 * M := by
  have h1 : ∑ x, ∑ u, |coef S l Y k x u| ≤ ∑ x, ∑ u, (∑ j ∈ range S.m, |l x u j| * Y x u j +
      (∑ j ∈ Ico S.m (2 * h - 1), |l x u j|) * S.tgt x u / S.q) := by
    refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
    have h2 : |∑ j ∈ Ico k S.m, l x u j * Y x u j| ≤ ∑ j ∈ range S.m, |l x u j| * Y x u j := by
      calc _ ≤ ∑ j ∈ Ico k S.m, |l x u j * Y x u j| := abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Ico k S.m, |l x u j| * Y x u j := by
            refine sum_congr rfl fun j hj => ?_
            rw [abs_mul, abs_of_nonneg (weight_nonneg H hY (mem_Ico.1 hj).2 x u)]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (mem_Ico.1 hj).2) fun j hj _ =>
            mul_nonneg (abs_nonneg _) (weight_nonneg H hY (mem_range.1 hj) x u)
    have h3 : 0 ≤ (∑ j ∈ Ico S.m (2 * h - 1), |l x u j|) * S.tgt x u / S.q := by
      have := H.tgt_pos x u
      positivity
    unfold coef
    calc _ ≤ |∑ j ∈ Ico k S.m, l x u j * Y x u j| +
          |(∑ j ∈ Ico S.m (2 * h - 1), |l x u j|) * S.tgt x u / S.q| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg h3]; gcongr
  have h2 : ∑ x, ∑ u, (∑ j ∈ range S.m, |l x u j| * Y x u j +
      (∑ j ∈ Ico S.m (2 * h - 1), |l x u j|) * S.tgt x u / S.q) = mass l Y S.m + lastCost S l := by
    simp only [mass, lastCost, sum_add_distrib]
  linarith

theorem coef_succ (hk : k < S.m) (x u : Vtx h) : coef S l Y k x u = l x u k * Y x u k + coef S l Y (k + 1) x u := by
  unfold coef
  rw [sum_eq_sum_Ico_succ_bot hk]; ring

/-- Exact mean of the value after one draw. -/
theorem mean_value (H : S.Valid h a₀ ω₀) (hY : Weight S.P.a S.P.ω S.m S.tgt Y) (hk : k < S.m) {δ : ℝ}
    {f : Vtx h → Vtx h → ℝ} {p : Equiv.Perm (Vtx h) → ℝ} (hp : IsDraw S Y σ k δ f p) :
    ∑ τ, p τ * value S l Y (Function.update σ k τ) (k + 1) = value S l Y σ k +
      ∑ x, ∑ u, (l x u k * f x u - coef S l Y (k + 1) x u *
        (dens Y S.tgt S.m σ k x u / (1 - Y x u k * dens Y S.tgt S.m σ k x u) * f x u)) := by
  have h1 : ∀ x, ∑ τ, p τ * l x (τ x) k = ∑ u, (Y x u k * dens Y S.tgt S.m σ k x u + f x u) * l x u k :=
    fun x => hp.mean x fun u => l x u k
  have h2 : ∀ x u, ∑ τ, p τ * dens Y S.tgt S.m (Function.update σ k τ) (k + 1) x u =
      dens Y S.tgt S.m σ k x u - dens Y S.tgt S.m σ k x u / (1 - Y x u k * dens Y S.tgt S.m σ k x u) * f x u := by
    intro x u
    set D := dens Y S.tgt S.m σ k with hD
    have h3 := hp.mean x fun v => if v = u then 0 else D x u / (1 - Y x u k * D x u)
    have h4 : (0 : ℝ) < 1 - Y x u k * D x u := by have := use_le_half (σ := σ) H hY hk x u; linarith
    have h5 : ∑ v, (Y x v k * D x v + f x v) = 1 := by
      have h := hp.mean x fun _ => 1
      simp only [mul_one] at h
      rw [← h, hp.total]
    calc _ = ∑ τ, p τ * (if τ x = u then 0 else D x u / (1 - Y x u k * D x u)) :=
          sum_congr rfl fun τ _ => by rw [dens_update H hY hk]
      _ = _ := h3
      _ = (∑ v, (Y x v k * D x v + f x v)) * (D x u / (1 - Y x u k * D x u)) -
          (Y x u k * D x u + f x u) * (D x u / (1 - Y x u k * D x u)) := by
          rw [sum_mul, eq_sub_iff_add_eq, ← sum_erase_add _ _ (mem_univ u), ← sum_erase_add univ
            (fun v => (Y x v k * D x v + f x v) * (D x u / (1 - Y x u k * D x u))) (mem_univ u),
            if_pos rfl, mul_zero, add_zero]
          congr 1
          exact sum_congr rfl fun v hv => by rw [if_neg (ne_of_mem_erase hv)]
      _ = _ := by
          rw [h5]
          have h6 : (1 - Y x u k * D x u) * (D x u / (1 - Y x u k * D x u)) = D x u := mul_div_cancel₀ _ h4.ne'
          linear_combination h6
  have h3 : ∀ τ : Equiv.Perm (Vtx h), value S l Y (Function.update σ k τ) (k + 1) =
      ∑ j ∈ range k, ∑ x, l x (σ j x) j + (∑ x, l x (τ x) k +
        ∑ x, ∑ u, coef S l Y (k + 1) x u * dens Y S.tgt S.m (Function.update σ k τ) (k + 1) x u) := by
    intro τ
    rw [value, sum_range_succ, Function.update_self, add_assoc]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_range.1 hj).ne]
  simp only [h3, mul_add, sum_add_distrib, ← sum_mul, hp.total, one_mul]
  have e1 : ∑ τ, p τ * ∑ x, l x (τ x) k = ∑ x, ∑ u, (Y x u k * dens Y S.tgt S.m σ k x u + f x u) * l x u k := by
    simp only [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun x _ => h1 x
  have e2 : ∑ τ, p τ * ∑ x, ∑ u, coef S l Y (k + 1) x u * dens Y S.tgt S.m (Function.update σ k τ) (k + 1) x u =
      ∑ x, ∑ u, coef S l Y (k + 1) x u *
        (dens Y S.tgt S.m σ k x u - dens Y S.tgt S.m σ k x u / (1 - Y x u k * dens Y S.tgt S.m σ k x u) * f x u) := by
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
  intro h S a₀ ω₀ H Y hY l M hM hc σ k hk _ f p hp
  rw [mean_value H hY hk hp]
  have hn := H.n_pos
  have hs := H.pars.s_pos
  have hφ := H.pars.phi_pos
  have hkn : k ≤ 2 * h := by have := H.m_lt; omega
  have hf : ∀ x u, |f x u| ≤ S.P.φ / (2 * h : ℕ) := fun x u =>
    (hp.small x u).trans (by gcongr; exact corr_le H.pars hkn)
  have hg : ∀ x u, |dens Y S.tgt S.m σ k x u / (1 - Y x u k * dens Y S.tgt S.m σ k x u) * f x u| ≤
      2 / S.P.s * (S.P.φ / (2 * h : ℕ)) := by
    intro x u
    have h1 := use_le_half (σ := σ) H hY hk x u
    have h2 := dens_nonneg (σ := σ) (k := k) H hY x u
    have h3 := dens_le (σ := σ) (k := k) H hY x u
    have h4 : 0 ≤ dens Y S.tgt S.m σ k x u / (1 - Y x u k * dens Y S.tgt S.m σ k x u) := div_nonneg h2 (by linarith)
    have h5 : dens Y S.tgt S.m σ k x u / (1 - Y x u k * dens Y S.tgt S.m σ k x u) ≤ 2 / S.P.s := by
      calc _ ≤ 1 / S.P.s / (1 / 2) := by gcongr; linarith
        _ = _ := by ring
    rw [abs_mul, abs_of_nonneg h4]
    exact mul_le_mul h5 (hf x u) (abs_nonneg _) (by positivity)
  have h1 : -(S.P.φ / (2 * h : ℕ) * (∑ x, ∑ u, |l x u k|) +
        2 / S.P.s * (S.P.φ / (2 * h : ℕ)) * ∑ x, ∑ u, |coef S l Y (k + 1) x u|) ≤
      ∑ x, ∑ u, (l x u k * f x u - coef S l Y (k + 1) x u *
        (dens Y S.tgt S.m σ k x u / (1 - Y x u k * dens Y S.tgt S.m σ k x u) * f x u)) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
    have h2 : |l x u k * f x u| ≤ S.P.φ / (2 * h : ℕ) * |l x u k| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hf x u) (abs_nonneg _)
    have h3 : |coef S l Y (k + 1) x u * (dens Y S.tgt S.m σ k x u / (1 - Y x u k * dens Y S.tgt S.m σ k x u) * f x u)| ≤
        2 / S.P.s * (S.P.φ / (2 * h : ℕ)) * |coef S l Y (k + 1) x u| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hg x u) (abs_nonneg _)
    have h4 := (abs_le.1 h2).1
    have h5 := (abs_le.1 h3).2
    linarith
  have h2 := sum_abs_coef_le H hY hM hc (k + 1)
  have h3 : 2 / S.P.s * (S.P.φ / (2 * h : ℕ)) * ∑ x, ∑ u, |coef S l Y (k + 1) x u| ≤
      2 / S.P.s * (S.P.φ / (2 * h : ℕ)) * (2 * M) := by gcongr
  have h4 : S.P.φ / (2 * h : ℕ) * (∑ x, ∑ u, |l x u k| + 4 / S.P.s * M) =
      S.P.φ / (2 * h : ℕ) * (∑ x, ∑ u, |l x u k|) + 2 / S.P.s * (S.P.φ / (2 * h : ℕ)) * (2 * M) := by ring
  rw [h4]
  linarith

theorem valueRange : ValueRange := by
  intro h S a₀ ω₀ H Y hY l M hl hM hc σ k hk
  have hn := H.n_pos
  have hs := H.pars.s_pos
  have ha := H.pars.a_pos
  have hM0 : 0 ≤ M := (mass_nonneg H hY).trans hM
  -- the part already built
  have h1 : ∑ j ∈ range k, ∑ x, l x (σ j x) j ≤ (2 * h : ℕ) / S.P.a * M := by
    calc ∑ j ∈ range k, ∑ x, l x (σ j x) j ≤ ∑ j ∈ range k, ∑ x, ∑ u, |l x u j| := by
          refine sum_le_sum fun j _ => sum_le_sum fun x _ => (le_abs_self _).trans ?_
          exact single_le_sum (f := fun u => |l x u j|) (fun u _ => abs_nonneg _) (mem_univ (σ j x))
      _ ≤ ∑ j ∈ range S.m, ∑ x, ∑ u, |l x u j| :=
          sum_le_sum_of_subset_of_nonneg (range_mono hk) fun j _ _ => by positivity
      _ = ∑ x, ∑ u, ∑ j ∈ range S.m, |l x u j| := by
          rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
      _ ≤ ∑ x, ∑ u, ∑ j ∈ range S.m, (2 * h : ℕ) / S.P.a * (|l x u j| * Y x u j) := by
          refine sum_le_sum fun x _ => sum_le_sum fun u _ => sum_le_sum fun j hj => ?_
          by_cases hx : x = u
          · subst hx; simp [hl]
          have h3 := hY.lower x u hx j (mem_range.1 hj)
          have h2 : 1 ≤ (2 * h : ℕ) / S.P.a * Y x u j := by
            calc (1 : ℝ) = (2 * h : ℕ) / S.P.a * (S.P.a / (2 * h : ℕ)) := by field_simp
              _ ≤ _ := by gcongr
          calc |l x u j| = |l x u j| * 1 := (mul_one _).symm
            _ ≤ |l x u j| * ((2 * h : ℕ) / S.P.a * Y x u j) := by gcongr
            _ = _ := by ring
      _ = (2 * h : ℕ) / S.P.a * mass l Y S.m := by simp only [mass, mul_sum]
      _ ≤ _ := by gcongr
  -- the part still to come, at any time
  have h2 : ∀ (σ : ℕ → Equiv.Perm (Vtx h)) (k : ℕ) (B : ℝ), 0 ≤ B → (∀ x u, dens Y S.tgt S.m σ k x u ≤ B) →
      |∑ x, ∑ u, coef S l Y k x u * dens Y S.tgt S.m σ k x u| ≤ B * (2 * M) := by
    intro σ k B hB0 hB
    calc _ ≤ ∑ x, ∑ u, |coef S l Y k x u| * B := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
          rw [abs_mul, abs_of_nonneg (dens_nonneg H hY x u)]
          exact mul_le_mul_of_nonneg_left (hB x u) (abs_nonneg _)
      _ = B * ∑ x, ∑ u, |coef S l Y k x u| := by simp only [mul_sum, mul_comm]
      _ ≤ _ := by gcongr; exact sum_abs_coef_le H hY hM hc k
  have h3 := (abs_le.1 (h2 σ k (1 / S.P.s) (by positivity) fun x u => dens_le H hY x u)).2
  have h4 := (abs_le.1 (h2 σ 0 1 zero_le_one fun x u => by
    unfold dens
    split_ifs with hf
    · have : tail Y S.tgt S.m 0 x u = 1 := by
        have := hY.cell x u hf.1
        rw [tail, ← range_eq_Ico, this]; ring
      rw [this]; norm_num
    · exact zero_le_one)).1
  have h5 := mul_le_mul_of_nonneg_right H.pars.n_large hM0
  simp only [value, range_zero, sum_empty, zero_add]
  have e1 : 2 * ((2 * h : ℕ) : ℝ) / S.P.a * M = (2 * h : ℕ) / S.P.a * M + (2 * h : ℕ) / S.P.a * M := by ring
  have e2 : (2 / S.P.s + 2) * M = 1 / S.P.s * (2 * M) + 1 * (2 * M) := by ring
  rw [e1]; rw [e2] at h5
  linarith

/-! ## Degrees at the end -/

theorem endDegrees : EndDegrees := by
  intro h S a₀ ω₀ H Y hY σ hg
  have hh : (0 : ℝ) < h := by exact_mod_cast H.h_pos
  have hγ := H.gamma_pos
  have hβ := H.beta_pos
  have hdens : ∀ x u, Free σ S.m x u → dens Y S.tgt S.m σ S.m x u = 1 / S.tgt x u := fun x u hf => by
    rw [dens, if_pos hf, tail, Ico_self, sum_empty, add_zero]
  have hdens0 : ∀ x u, ¬ Free σ S.m x u → dens Y S.tgt S.m σ S.m x u = 0 := fun x u hf => by rw [dens, if_neg hf]
  constructor
  · intro x
    have h1 := hg.side x
    have h2 := env_le_half H.pars (k := S.m) (by have := H.m_lt; omega)
    have h3 : lineSum Y S.tgt S.m σ S.m (sideWeight x) x =
        ((univ.filter fun u : Vtx h => u.2 = x.2 ∧ Free σ S.m x u).card : ℝ) * (1 / h * (1 / S.γ)) := by
      unfold lineSum
      rw [card_filter, Nat.cast_sum, sum_mul]
      refine sum_congr rfl fun u _ => ?_
      by_cases hs : u.2 = x.2
      · by_cases hf : Free σ S.m x u
        · have ht : S.tgt x u = S.γ := by simp [Setup.tgt, target, hs]
          simp [sideWeight, hs, hf, hdens x u hf, ht]
        · simp [hf, hdens0 x u hf]
      · simp [sideWeight, hs]
    rw [h3] at h1
    have h4 : ((univ.filter fun u : Vtx h => u.2 = x.2 ∧ Free σ S.m x u).card : ℝ) * (1 / h * (1 / S.γ)) ≤ 3 / 2 := by linarith
    have e : (1 : ℝ) / h * (1 / S.γ) = 1 / (S.γ * h) := by field_simp
    rw [e, mul_one_div, div_le_iff₀ (by positivity)] at h4
    have h5 := H.delta_ge
    have h6 : ((univ.filter fun u : Vtx h => u.2 = x.2 ∧ Free σ S.m x u).card : ℝ) ≤ S.Δ := by linarith
    exact_mod_cast h6
  · intro x x' hx hx' hne
    have h1 := hg.codeg true x x' hne
    have h2 : coDeg Y S.tgt S.m σ S.m true x x' =
        ((univ.filter fun u : Vtx h => u.2 = true ∧ Free σ S.m x u ∧ Free σ S.m x' u).card : ℝ) * (1 / S.β * (1 / S.β)) := by
      unfold coDeg
      rw [sum_filter, card_filter, Nat.cast_sum, sum_mul]
      refine sum_congr rfl fun u _ => ?_
      by_cases hs : u.2 = true
      · have ht : ∀ y : Vtx h, y.2 = false → S.tgt y u = S.β := fun y hy => by simp [Setup.tgt, target, hs, hy]
        by_cases hf : Free σ S.m x u
        · by_cases hf' : Free σ S.m x' u
          · simp [hs, hf, hf', hdens x u hf, hdens x' u hf', ht x hx, ht x' hx']
          · simp [hf', hdens0 x' u hf']
        · simp [hf, hdens0 x u hf]
      · simp [hs]
    rw [h2] at h1
    have e : 1 / S.β * (1 / S.β) = 1 / S.β ^ 2 := by field_simp
    rw [e, mul_one_div, le_div_iff₀ (by positivity)] at h1
    have h3 := H.kappa_le
    have h4 : (S.κ : ℝ) ≤ ((univ.filter fun u : Vtx h => u.2 = true ∧ Free σ S.m x u ∧ Free σ S.m x' u).card : ℝ) := by
      linarith
    exact_mod_cast h4

end Marginals.Factor
