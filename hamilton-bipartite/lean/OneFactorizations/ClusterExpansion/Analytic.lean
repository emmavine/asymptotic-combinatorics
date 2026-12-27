module

public import OneFactorizations.ClusterExpansion.Identity

@[expose] public section

/-!
# The holomorphic logarithm of `E_{zB}[∏ (1 + ξ_a)]`
-/

namespace OneFactorizations.ClusterExpansion

open Finset Matrix OneFactorizations.Common
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {δ ρ : ℝ}

/-! ## Coefficient bounds -/

lemma sqrt_fac_succ (m : ℕ) :
    Real.sqrt (m + 1).factorial = Real.sqrt (m + 1) * Real.sqrt m.factorial := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast; rfl

lemma sqrt_fac_pos (m : ℕ) : 0 < Real.sqrt m.factorial :=
  Real.sqrt_pos.2 (by exact_mod_cast m.factorial_pos)

lemma norm_nat_add_two (m : ℕ) : ‖(m : ℂ) + 2‖ = (m : ℝ) + 2 := by
  have : (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_natCast]; push_cast; ring

lemma hs_bound (m : ℕ) : ‖hs m‖ ≤ 2 ^ m / Real.sqrt m.factorial := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [hs]
    | 1, _ => simp [hs]
    | m + 2, ih =>
      have h0 := ih m (by omega)
      have h1 := ih (m + 1) (by omega)
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      set a := Real.sqrt (m + 1) with ha
      set b := Real.sqrt (m + 2) with hb
      set c := Real.sqrt m.factorial with hc
      have hc0 : 0 < c := sqrt_fac_pos m
      have e1' : Real.sqrt (m + 1).factorial = a * c := sqrt_fac_succ m
      have e2 : Real.sqrt (m + 2).factorial = b * (a * c) := by
        rw [sqrt_fac_succ (m + 1), e1', hb]
        congr 2
        push_cast; ring
      have ha1 : 1 ≤ a := Real.one_le_sqrt.2 (le_add_of_nonneg_left (Nat.cast_nonneg _))
      have ha2 : a * a = m + 1 := Real.mul_self_sqrt (by positivity)
      have hb2 : b * b = m + 2 := Real.mul_self_sqrt hm.le
      have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
      have hb0 : 0 < b := by linarith
      rw [hs, norm_div, norm_nat_add_two, e2, div_le_div_iff₀ hm (by positivity)]
      rw [e1'] at h1
      have h2 : ‖hs m - hs (m + 1)‖ ≤ 2 ^ m / c + 2 ^ (m + 1) / (a * c) :=
        (norm_sub_le _ _).trans (add_le_add h0 h1)
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
      have e3 : (2 ^ m / c + 2 ^ (m + 1) / (a * c)) * (b * (a * c)) = 2 ^ m * (b * (a + 2)) := by
        have : a ≠ 0 := by positivity
        field_simp
        ring
      have e4 : (2 : ℝ) ^ (m + 2) * (m + 2) = 2 ^ m * (b * (4 * b)) := by
        rw [← hb2]; ring
      rw [e3, e4]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hb0.le) (by positivity)
      linarith

lemma gs_bound (m : ℕ) : ‖gs m‖ ≤ 1 / Real.sqrt m.factorial := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [gs]
    | 1, _ => simp [gs]
    | m + 2, ih =>
      have h0 := ih m (by omega)
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have e2 : Real.sqrt (m + 2).factorial ≤ (m + 2) * Real.sqrt m.factorial := by
        have h : ((m + 2).factorial : ℝ) ≤ (m + 2) ^ 2 * m.factorial := by
          have h' : (m + 2).factorial ≤ (m + 2) ^ 2 * m.factorial := by
            rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc, sq]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          exact_mod_cast h'
        refine (Real.sqrt_le_sqrt h).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm.le]
      rw [gs, norm_div, norm_neg, norm_nat_add_two, div_le_div_iff₀ hm (sqrt_fac_pos _), one_mul]
      refine (mul_le_mul h0 e2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
      have := (sqrt_fac_pos m).ne'
      field_simp

lemma en_bound (m : ℕ) : ‖en m‖ ≤ 1 / Real.sqrt m.factorial := by
  rw [en, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  refine one_div_le_one_div_of_le (sqrt_fac_pos _) ?_
  have h : (1 : ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact le_self_pow₀ h two_ne_zero

lemma adm2_of_bound {f : ℕ → ℂ} (h : ∀ m, ‖f m‖ ≤ 1 / Real.sqrt m.factorial) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : 2 * r < 1) : Adm2 r f := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (mul_nonneg (norm_nonneg _)
    (beta_nonneg h0 _)) (by positivity)) (fun m => ?_)
    (summable_geometric_of_lt_one (mul_nonneg zero_le_two h0) h1)
  have := (sqrt_fac_pos m).ne'
  unfold beta
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h m)
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg h0 _))) (by positivity)).trans_eq ?_
  rw [mul_pow]; field_simp

lemma adm2_one (r : ℝ) : Adm2 r one :=
  summable_of_ne_finset_zero (s := range 2) fun m hm => by
    rw [Finset.mem_range] at hm
    simp [one, show ¬m ≤ 1 by omega]

lemma bs_bound (hρ : 0 ≤ ρ) (m : ℕ) :
    ‖bs m‖ * beta ρ m * 2 ^ m ≤ if m < 2 then 0 else (8 * ρ) ^ m := by
  unfold bs
  split_ifs with h
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hk := sqrt_fac_pos k
  have e : Real.sqrt (k + 2).factorial ≤ 2 ^ (k + 2) * Real.sqrt k.factorial := by
    rw [sqrt_fac_succ (k + 1), sqrt_fac_succ k, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hk.le
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity)]
    have h1 : ((k : ℝ) + 2) ≤ 2 ^ (k + 2) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k + 2)).le
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h4 : (2 : ℝ) ^ k ≤ 2 ^ (k + 2) := pow_le_pow_right₀ one_le_two (by omega)
  unfold beta
  have h5 : ‖hs k‖ * Real.sqrt (k + 2).factorial ≤ 2 ^ (k + 2) * 2 ^ (k + 2) := by
    refine (mul_le_mul (hs_bound k) e (Real.sqrt_nonneg _) (by positivity)).trans ?_
    have e5 : 2 ^ k / Real.sqrt k.factorial * (2 ^ (k + 2) * Real.sqrt k.factorial) =
        2 ^ k * 2 ^ (k + 2) := by
      field_simp
    rw [e5]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have e8 : (8 * ρ) ^ (k + 2) = 2 ^ (k + 2) * 2 ^ (k + 2) * ρ ^ (k + 2) * 2 ^ (k + 2) := by
    rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow, mul_pow]; ring
  rw [e8, ← mul_assoc ‖hs k‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (pow_nonneg hρ _))
    (by positivity)

lemma bs_bound' (hρ : 0 ≤ ρ) (m : ℕ) : ‖bs m‖ * beta ρ m * 2 ^ m ≤ (8 * ρ) ^ m := by
  refine (bs_bound hρ m).trans ?_
  split_ifs
  exacts [pow_nonneg (by positivity) _, le_rfl]

lemma bs_nonneg (hρ : 0 ≤ ρ) (m : ℕ) : 0 ≤ ‖bs m‖ * beta ρ m * 2 ^ m :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hρ _)) (by positivity)

lemma bs_summable (hρ : 0 ≤ ρ) (h : 8 * ρ ≤ 1 / 2) :
    Summable fun m => ‖bs m‖ * beta ρ m * 2 ^ m :=
  Summable.of_nonneg_of_le (bs_nonneg hρ) (bs_bound' hρ)
    (summable_geometric_of_lt_one (by positivity) (by linarith))

lemma bs_tsum (hρ : 0 ≤ ρ) (h : 8 * ρ ≤ 1 / 2) :
    ∑' m, ‖bs m‖ * beta ρ m * 2 ^ m ≤ 128 * ρ ^ 2 := by
  have hs := bs_summable hρ h
  have h8 : (0 : ℝ) ≤ 8 * ρ := by positivity
  have hg := summable_geometric_of_lt_one h8 (by linarith)
  rw [← hs.sum_add_tsum_nat_add 2]
  have h0 : ∑ m ∈ range 2, ‖bs m‖ * beta ρ m * 2 ^ m = 0 := by
    simp [sum_range_succ, bs]
  rw [h0, zero_add]
  refine (((summable_nat_add_iff 2).2 hs).tsum_le_tsum (fun m => bs_bound' hρ (m + 2))
    ((summable_nat_add_iff 2).2 hg)).trans ?_
  have e : (fun m => (8 * ρ) ^ (m + 2)) = fun m => (8 * ρ) ^ 2 * (8 * ρ) ^ m := by
    funext m; rw [pow_add, mul_comm]
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one h8 (by linarith)]
  have h2 : (1 - 8 * ρ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  ring

lemma us_le (hρ : 0 ≤ ρ) (m : ℕ) :
    ‖us (m + 1)‖ * beta ρ (m + 1) * 2 ^ (m + 1) ≤ 2 * ρ * (‖bs m‖ * beta ρ m * 2 ^ m) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : ‖us (m + 1)‖ = ‖bs m‖ / (m + 1) := by
    have : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [us, norm_div, this, Complex.norm_natCast]; push_cast; ring
  have h2 : Real.sqrt (m + 1) ≤ m + 1 := by
    rw [Real.sqrt_le_left hm.le]
    exact le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) two_ne_zero
  have h3 : Real.sqrt (m + 1) / (m + 1) ≤ 1 := (div_le_one hm).2 h2
  have e : ‖us (m + 1)‖ * beta ρ (m + 1) * 2 ^ (m + 1) =
      (Real.sqrt (m + 1) / (m + 1)) * (2 * ρ * (‖bs m‖ * beta ρ m * 2 ^ m)) := by
    rw [h1, beta_succ, pow_succ]; ring
  rw [e]
  exact mul_le_of_le_one_left (mul_nonneg (by positivity) (bs_nonneg hρ m)) h3

lemma adm_der_bs (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16) : Adm ρ (der bs) := by
  have hr : ‖(4 * ρ : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; linarith
  have hs : Summable fun m : ℕ => ρ⁻¹ * (((m : ℝ) + 1) * (4 * ρ) ^ (m + 1)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 1 * (4 * ρ) ^ n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
    refine (h.congr fun m => ?_).mul_left ρ⁻¹
    rw [pow_one, Nat.cast_add, Nat.cast_one]
  have key : ∀ m, ‖der bs m‖ * beta ρ m ≤ ρ⁻¹ * (((m : ℝ) + 1) * (4 * ρ) ^ (m + 1)) := by
    intro m
    have h1 : ‖der bs m‖ = ((m : ℝ) + 1) * ‖bs (m + 1)‖ := by
      have e : (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) := by rw [Nat.cast_add, Nat.cast_one]
      change ‖((m : ℂ) + 1) * bs (m + 1)‖ = _
      rw [norm_mul, e, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have h2 : ρ * beta ρ m ≤ beta ρ (m + 1) := by
      rw [beta_succ]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hρ0.le
        (Real.one_le_sqrt.2 (le_add_of_nonneg_left (Nat.cast_nonneg _)))) (beta_nonneg hρ0.le _)
    have h3 : ‖bs (m + 1)‖ * beta ρ (m + 1) ≤ (4 * ρ) ^ (m + 1) := by
      have h4 := bs_bound' hρ0.le (m + 1)
      have e : (8 * ρ) ^ (m + 1) = (4 * ρ) ^ (m + 1) * 2 ^ (m + 1) := by
        rw [← mul_pow]; congr 1; ring
      rw [e] at h4
      exact le_of_mul_le_mul_right h4 (pow_pos two_pos _)
    have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    rw [h1, le_inv_mul_iff₀ hρ0]
    calc ρ * (((m : ℝ) + 1) * ‖bs (m + 1)‖ * beta ρ m)
        = ((m : ℝ) + 1) * (‖bs (m + 1)‖ * (ρ * beta ρ m)) := by ring
      _ ≤ ((m : ℝ) + 1) * (‖bs (m + 1)‖ * beta ρ (m + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) hm
      _ ≤ ((m : ℝ) + 1) * (4 * ρ) ^ (m + 1) := mul_le_mul_of_nonneg_left h3 hm
  exact Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (beta_nonneg hρ0.le _))
    key hs

/-- The data of the cluster estimate for `u = (1 + w) exp(-w + w²/2)`. -/
def mkSetup (Γ : Fin N → Fin N → ℂ) (hsym : ∀ a b, Γ a b = Γ b a) (δ ρ L : ℝ) (hbd : Bd Γ δ)
    (hδ : 0 < δ) (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hrow : ∀ c, ∑ d, ‖Γ c d‖ ≤ L) (hL : 256 * L * ρ ≤ 1) : Setup N where
  Γ := Γ
  u := us
  δ := δ
  ρ := ρ
  L := L
  B := 128 * ρ ^ 2
  θ := 256 * ρ ^ 3
  symm := hsym
  bd := hbd
  δ_pos := hδ
  ρ_ge := hρ
  ρ_pos := hρ0
  row := hrow
  u_zero := rfl
  u_sum := by
    have h8 : 8 * ρ ≤ 1 / 2 := by linarith
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun m => ?_)
      (us_le hρ0.le) ((bs_summable hρ0.le h8).mul_left _))
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hρ0.le _)) (by positivity)
  b_sum := by
    have h : Summable fun m => ‖bs m‖ * beta ρ m * 2 ^ m :=
      bs_summable hρ0.le (by linarith)
    rwa [← der_us] at h
  b_adm := by
    have h := adm_der_bs hρ0 (by linarith)
    rwa [← der_us] at h
  u_small := by
    have h8 : 8 * ρ ≤ 1 / 2 := by linarith
    set g : ℕ → ℝ := fun m => ‖us m - (Pi.single 0 1 : ℕ → ℂ) m‖ * beta ρ m * 2 ^ m with hg
    have h1 : ∀ m, g (m + 1) = ‖us (m + 1)‖ * beta ρ (m + 1) * 2 ^ (m + 1) := fun m => by
      simp only [hg]
      rw [Pi.single_eq_of_ne (Nat.succ_ne_zero m), sub_zero]
    have hnn : ∀ m, 0 ≤ g m := fun m =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hρ0.le _)) (by positivity)
    have hle : ∀ m, g (m + 1) ≤ 2 * ρ * (‖bs m‖ * beta ρ m * 2 ^ m) := fun m =>
      (h1 m).trans_le (us_le hρ0.le m)
    have hb := (bs_summable hρ0.le h8).mul_left (2 * ρ)
    have hs1 : Summable fun m => g (m + 1) :=
      Summable.of_nonneg_of_le (fun m => hnn _) hle hb
    have hs : Summable g := (summable_nat_add_iff 1).1 hs1
    change ∑' m, g m ≤ _
    have g0 : g 0 = 0 := by simp [hg, us]
    rw [hs.tsum_eq_zero_add, g0, zero_add]
    refine (hs1.tsum_le_tsum hle hb).trans ?_
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (bs_tsum hρ0.le h8) (by positivity)).trans_eq ?_
    ring
  θ_le := by
    have := pow_le_pow_left₀ hρ0.le hρ1 3
    norm_num at this
    linarith
  b_small := by
    have h : ∑' m, ‖bs m‖ * beta ρ m * 2 ^ m ≤ 128 * ρ ^ 2 := bs_tsum hρ0.le (by linarith)
    rwa [← der_us] at h
  LB := by
    have := mul_le_mul_of_nonneg_right hL hρ0.le
    nlinarith

/-! ## Matrices -/

lemma norm_mulVec_le (M : Matrix (Fin N) (Fin N) ℂ) (t : Fin N → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ t) a‖ ^ 2) ≤ ‖M‖ * Real.sqrt (∑ a, ‖t a‖ ^ 2) := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 t)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  exact h

lemma bd_of_norm (M : Matrix (Fin N) (Fin N) ℂ) {δ : ℝ} (hM : ‖M‖ ≤ δ) : Bd M δ := by
  intro t
  have e : ∑ a, ∑ b, M a b * (t a * t b) = ∑ a, t a * (M *ᵥ t) a := by
    refine sum_congr rfl fun a _ => ?_
    simp only [mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun b _ => by ring
  have hS : 0 ≤ ∑ a, ‖t a‖ ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_mulVec_le M t) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_left_comm, Real.mul_self_sqrt hS]
  exact mul_le_mul_of_nonneg_right hM hS

lemma row_le_norm (M : Matrix (Fin N) (Fin N) ℂ) (a : Fin N) :
    ∑ b, ‖M a b‖ ≤ Real.sqrt N * ‖M‖ := by
  set s := ∑ b, ‖M a b‖ ^ 2 with hs
  have hs0 : 0 ≤ s := sum_nonneg fun b _ => sq_nonneg _
  have key : Real.sqrt s ≤ ‖M‖ := by
    set t : Fin N → ℂ := fun b => (starRingEnd ℂ) (M a b) with ht
    have h1 : (M *ᵥ t) a = (s : ℂ) := by
      simp only [mulVec, dotProduct, ht, Complex.mul_conj', hs]
      push_cast; rfl
    have h2 : ∑ b, ‖t b‖ ^ 2 = s := by
      simp only [ht, RCLike.norm_conj, hs]
    have h3 : s ≤ ‖M‖ * Real.sqrt s := by
      have h4 : s ≤ Real.sqrt (∑ x, ‖(M *ᵥ t) x‖ ^ 2) := by
        refine (Real.le_sqrt hs0 (sum_nonneg fun x _ => sq_nonneg _)).2 ?_
        refine le_trans (le_of_eq ?_) (single_le_sum (fun x _ => sq_nonneg ‖(M *ᵥ t) x‖)
          (mem_univ a))
        rw [h1, Complex.norm_real, Real.norm_of_nonneg hs0]
      have h5 := norm_mulVec_le M t
      rw [h2] at h5
      exact h4.trans h5
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0, Real.sqrt_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h0)
      rwa [Real.mul_self_sqrt hs0]
  have h6 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin N => (1 : ℝ)) fun b => ‖M a b‖
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h6
  exact h6.trans (mul_le_mul_of_nonneg_left key (Real.sqrt_nonneg _))

lemma row_mul (X Y : Matrix (Fin N) (Fin N) ℂ) {x y : ℝ} (hy : 0 ≤ y)
    (hX : ∀ a, ∑ b, ‖X a b‖ ≤ x) (hY : ∀ a, ∑ b, ‖Y a b‖ ≤ y) (a : Fin N) :
    ∑ b, ‖(X * Y) a b‖ ≤ x * y := by
  have h : ∑ b, ‖(X * Y) a b‖ ≤ ∑ c, ‖X a c‖ * ∑ b, ‖Y c b‖ := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun b _ => ?_
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun c _ => norm_mul _ _)
  refine h.trans ?_
  refine (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hY c) (norm_nonneg _)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hX a) hy

lemma row_pow (X Y : Matrix (Fin N) (Fin N) ℂ) {x : ℝ} (hx : 0 ≤ x)
    (hX : ∀ a, ∑ b, ‖X a b‖ ≤ x) (hY : ∀ a, ∑ b, ‖Y a b‖ ≤ x) (i : ℕ) :
    ∀ a, ∑ b, ‖(X ^ i * Y) a b‖ ≤ x ^ (i + 1) := by
  induction i with
  | zero => simpa using hY
  | succ i ih =>
    intro a
    rw [pow_succ', mul_assoc, pow_succ' x]
    exact row_mul X _ (pow_nonneg hx _) hX ih a

/-- The geometric expansion of `Γ = Ω - Ω Γ`. -/
lemma expand (Ω Γ : Matrix (Fin N) (Fin N) ℂ) (h : Γ = Ω + (-Ω) * Γ) (K : ℕ) :
    Γ = ∑ i ∈ range K, (-Ω) ^ i * Ω + (-Ω) ^ K * Γ := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : (-Ω) ^ K * Γ = (-Ω) ^ K * Ω + (-Ω) ^ (K + 1) * Γ := by
      conv_lhs => rw [h]
      rw [mul_add, pow_succ, mul_assoc]
    rw [sum_range_succ, add_assoc, ← e]
    exact ih

/-! ## Holomorphy -/

lemma haf_diff (W : ℂ → Fin N → Fin N → ℂ) (hW : ∀ z a b, W z a b = W z b a) {U : Set ℂ}
    (hd : ∀ a b, DifferentiableOn ℂ (fun z => W z a b) U) (n : Fin N → ℕ) :
    DifferentiableOn ℂ (fun z => haf (W z) n) U := by
  induction n using exv_induction with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | h0
    · simp only [haf_zero]; exact differentiableOn_const _
    · obtain ⟨c, m, rfl, _⟩ := exists_add_e1 h0
      simp only [haf_wick _ (hW _)]
      refine DifferentiableOn.fun_sum fun d _ => ?_
      by_cases h : m d = 0
      · simp [h]
      · exact ((hd c d).mul_const _).mul (ih _ (sz_sub_lt h))

lemma series_diff (W : ℂ → Fin N → Fin N → ℂ) (hW : ∀ z a b, W z a b = W z b a) {U : Set ℂ}
    (hU : IsOpen U) (hd : ∀ a b, DifferentiableOn ℂ (fun z => W z a b) U) (hδ : 0 < δ)
    (hbd : ∀ z ∈ U, Bd (W z) δ) (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (φ : Fin N → ℕ → ℂ)
    (hφ : ∀ a, Adm ρ (φ a)) :
    DifferentiableOn ℂ (fun z => E (W z) φ) U :=
  Complex.differentiableOn_tsum_of_summable_norm
    (summable_weights ((Real.sqrt_nonneg _).trans hρ) hφ)
    (fun n => (haf_diff W hW hd n).const_mul _) hU
    (fun n z hz => norm_term_le hδ (hbd z hz) hρ φ n)

/-! ## The determinant factor -/

lemma haf_smul (B : Fin N → Fin N → ℂ) (z : ℂ) (p : Fin N → ℕ) :
    haf (fun a b => z * B a b) p = z ^ (sz p / 2) * haf B p := by
  have h : Qf (fun a b => z * B a b) = MvPolynomial.C z * Qf B := by
    unfold Qf
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_div_assoc, map_mul]
    ring
  unfold haf
  split_ifs
  · rw [h, mul_pow, ← map_pow, MvPolynomial.coeff_C_mul]
    ring
  · rw [mul_zero]

/-- `E_Ω[ξ^n exp(-|ξ|²/2)] = D · E_Γ[ξ^n]`. -/
lemma mom_gauss {W Γ : Fin N → Fin N → ℂ} (hsym : ∀ a b, W a b = W b a)
    (hsymΓ : ∀ a b, Γ a b = Γ b a) (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (hρ0 : 0 < ρ) (hg : Adm2 ρ gs)
    (hg' : Adm2 (2 * ρ) gs)
    (hsolve : ∀ y v : Fin N → ℂ, (∀ c, y c = ∑ d, W c d * (v d - y d)) →
      ∀ c, y c = ∑ d, Γ c d * v d) (n : Fin N → ℕ) :
    mom W gs n = mom W gs 0 * haf Γ n := by
  induction n using exv_induction with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | h0
    · rw [haf_zero, mul_one]
    · obtain ⟨c, m, rfl, _⟩ := exists_add_e1 h0
      have h1 := hsolve (fun c => mom W gs (m + e1 c)) (fun d => m d * mom W gs (m - e1 d))
        (fun c => mom_rec hsym hδ hW hρ hρ0 hg hg' m c) c
      rw [h1, haf_wick Γ hsymΓ, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      by_cases h : m d = 0
      · simp [h]
      · rw [ih _ (sz_sub_lt h)]; ring

end

end OneFactorizations.ClusterExpansion
