module

public import DenseHost.Blocks.OneSeries
public import DenseHost.Blocks.OneDet

@[expose] public section

/-!
# `StepOne`, part 4: changing the covariance, `E_{(z/k)R} ∏(1+ξ)^k = E_{zR} e^{-|ξ|²/2} · E_Γ ∏ u_k(ξ)`
-/

namespace DenseHost.Blocks

open Finset Matrix OneFactorizations OneFactorizations.Common PowerSeries
open OneFactorizations.ClusterExpansion
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N k : ℕ}

/-- `‖f m‖ ≤ B^m / √(m!)`. -/
def Good (B : ℝ) (f : ℕ → ℂ) : Prop := ∀ m, ‖f m‖ ≤ B ^ m / Real.sqrt m.factorial

lemma sqrt_fac_pos' (m : ℕ) : 0 < Real.sqrt m.factorial :=
  Real.sqrt_pos.2 (by exact_mod_cast m.factorial_pos)

lemma good_conv {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {f w : ℕ → ℂ} (hf : Good B f) (hw : Good C w) :
    Good (B + C) (conv f w) := by
  intro m
  have key : ∀ i ∈ range (m + 1), ‖f i * w (m - i)‖ ≤
      B ^ i * C ^ (m - i) * m.choose i / Real.sqrt m.factorial := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [norm_mul]
    refine (mul_le_mul (hf i) (hw (m - i)) (norm_nonneg _)
      (div_nonneg (pow_nonneg hB _) (Real.sqrt_nonneg _))).trans ?_
    have h1 : (1 : ℝ) ≤ m.choose i := by exact_mod_cast Nat.choose_pos him
    have h2 : (m.factorial : ℝ) = m.choose i * i.factorial * (m - i).factorial := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial him).symm
    have h3 : Real.sqrt m.factorial ≤
        m.choose i * (Real.sqrt i.factorial * Real.sqrt (m - i).factorial) := by
      rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Real.sqrt_le_left (by positivity)]
      exact le_self_pow₀ h1 two_ne_zero
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (sqrt_fac_pos' _) (sqrt_fac_pos' _)) (sqrt_fac_pos' _)]
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (pow_nonneg hB _) (pow_nonneg hC _))).trans_eq ?_
    ring
  unfold conv
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * w j), add_pow, sum_div]
  exact (norm_sum_le _ _).trans (sum_le_sum key)

lemma good_one : Good 0 (coeff · (1 : PowerSeries ℂ)) := by
  intro m
  rcases m with _ | m <;> simp [coeff_one]

lemma good_pow {B : ℝ} (hB : 0 ≤ B) {f : ℕ → ℂ} (hf : Good B f) (j : ℕ) :
    Good (j * B) (fun m => coeff m (PowerSeries.mk f ^ j)) := by
  induction j with
  | zero => simpa using good_one
  | succ j ih =>
    have h := good_conv (mul_nonneg (Nat.cast_nonneg j) hB) hB ih hf
    have e : (fun m => coeff m (PowerSeries.mk f ^ (j + 1))) = conv (fun m => coeff m (PowerSeries.mk f ^ j)) f := by
      funext m
      have : PowerSeries.mk (fun m => coeff m (PowerSeries.mk f ^ j)) = PowerSeries.mk f ^ j := PowerSeries.ext fun n => coeff_mk _ _
      rw [pow_succ, ← this, ← mk_conv, coeff_mk, this]
    rw [e, Nat.cast_succ, add_one_mul]
    exact h

lemma adm2_of_good {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (h : 2 * B * r < 1) {f : ℕ → ℂ} (hf : Good B f) :
    Adm2 r f := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hr _))
    (by positivity)) (fun m => ?_) (summable_geometric_of_lt_one (r := 2 * B * r) (by positivity) h)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf m) (beta_nonneg hr _))
    (by positivity)).trans_eq ?_
  unfold beta
  rw [mul_pow, mul_pow]
  field_simp [(sqrt_fac_pos' m).ne']

lemma good_en : Good 1 en := fun m => by
  rw [one_pow]; exact en_bound m

lemma good_gs : Good 1 gs := fun m => by
  rw [one_pow]; exact gs_bound m

lemma good_us : Good 3 us := by
  -- `us = (1 + w) e^{-w} e^{w²/2}`
  set gI : ℕ → ℂ := fun m => Complex.I ^ m * gs m with hgI
  have h1 : Good 1 ClusterExpansion.one := by
    intro m
    rw [one_pow]
    unfold ClusterExpansion.one
    split_ifs with h
    · interval_cases m <;> simp
    · rw [norm_zero]; positivity
  have h2 : Good 1 gI := fun m => by
    rw [hgI, one_pow]
    simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact gs_bound m
  have hmul : PowerSeries.mk gI * PowerSeries.mk gs = 1 := by
    have key : ∀ m, coeff m (d⁄dX (PowerSeries.mk gI * PowerSeries.mk gs)) = 0 := by
      have dgI : d⁄dX (PowerSeries.mk gI) = X * PowerSeries.mk gI := by
        ext m
        rw [PowerSeries.coeff_derivative, coeff_mk]
        rcases m with _ | m
        · simp [hgI, gs]
        · rw [coeff_succ_X_mul, coeff_mk, hgI]
          have := gs_succ m
          have hI : Complex.I ^ (m + 1 + 1) = -Complex.I ^ m := by
            rw [pow_succ, pow_succ, mul_assoc, Complex.I_mul_I, mul_neg_one]
          simp only [hI]
          push_cast
          linear_combination (-Complex.I ^ m) * this
      intro m
      rw [Derivation.leibniz, dmk_gs, dgI]
      simp only [smul_eq_mul]
      have : PowerSeries.mk gI * -(X * PowerSeries.mk gs) + PowerSeries.mk gs * (X * PowerSeries.mk gI) = 0 := by ring
      rw [this, map_zero]
    ext m
    rcases m with _ | m
    · simp [hgI, gs, coeff_mul]
    · have := key m
      rw [PowerSeries.coeff_derivative] at this
      have h0 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
      rw [coeff_one, if_neg m.succ_ne_zero]
      exact (mul_eq_zero.1 this).resolve_right h0
  have e : us = conv (conv ClusterExpansion.one en) gI := by
    have : PowerSeries.mk us = PowerSeries.mk (conv (conv ClusterExpansion.one en) gI) := by
      rw [mk_conv, mk_conv, ← mk_conv ClusterExpansion.one en, ← conv_us_gs, mk_conv, mul_assoc, mul_comm (PowerSeries.mk gs), hmul,
        mul_one]
    funext m
    simpa using congrArg (coeff m) this
  rw [e, show (3 : ℝ) = 1 + 1 + 1 by norm_num]
  exact good_conv (by norm_num) zero_le_one (good_conv zero_le_one zero_le_one h1 good_en) h2

/-- The weight left after the change of covariance. -/
def uk (k m : ℕ) : ℂ := coeff m (PowerSeries.mk us ^ k)

/-- Coefficients of `exp(-k w²/2)`. -/
def gk (s : ℂ) (m : ℕ) : ℂ := s ^ m * gs m

lemma mk_gs_pow (k : ℕ) (s : ℂ) (hs : s ^ 2 = k) : PowerSeries.mk gs ^ k = PowerSeries.mk (gk s) := by
  have d1 : ∀ m, coeff m (d⁄dX (PowerSeries.mk gs ^ k)) = -(k : ℂ) * coeff m (X * PowerSeries.mk gs ^ k) := by
    intro m
    have h : d⁄dX (PowerSeries.mk gs ^ k) = -(C (k : ℂ) * (X * PowerSeries.mk gs ^ k)) := by
      rw [PowerSeries.derivative_pow, dmk_gs]
      rcases k with _ | j
      · simp
      · rw [Nat.add_sub_cancel, map_natCast, pow_succ]; ring
    rw [h, map_neg, coeff_C_mul, neg_mul]
  have rec1 : ∀ m : ℕ, ((m : ℂ) + 1) * coeff (m + 1) (PowerSeries.mk gs ^ k) = -(k : ℂ) * coeff m (X * PowerSeries.mk gs ^ k) := by
    intro m
    rw [← d1, PowerSeries.coeff_derivative, mul_comm]
  have rec2 : ∀ m : ℕ, ((m : ℂ) + 2) * gk s (m + 2) = -(k : ℂ) * gk s m := by
    intro m
    unfold gk
    rw [pow_add, hs]
    linear_combination (s ^ m * (k : ℂ)) * gs_succ m
  ext m
  rw [coeff_mk]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [gk, gs, coeff_zero_eq_constantCoeff]
    | 1 =>
      have h := rec1 0
      rw [coeff_zero_X_mul, mul_zero, Nat.cast_zero, zero_add, one_mul] at h
      rw [h]; simp [gk, gs]
    | m + 2 =>
      have h := rec1 (m + 1)
      rw [coeff_succ_X_mul, ih m (by omega)] at h
      have h0 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
      refine mul_left_cancel₀ h0 ?_
      rw [rec2]
      rw [← h]
      push_cast
      ring

lemma ck_eq (k : ℕ) : ck k = fun m => coeff m (PowerSeries.mk ClusterExpansion.one ^ k) := by
  have h : PowerSeries.mk ClusterExpansion.one = 1 + X := by
    ext m
    rw [coeff_mk, map_add, coeff_one, coeff_X]
    unfold ClusterExpansion.one
    rcases m with _ | _ | m <;> simp
  funext m
  have e : ((1 + X) ^ k : PowerSeries ℂ) = (((1 + Polynomial.X) ^ k : Polynomial ℂ) : PowerSeries ℂ) := by simp
  rw [h, e, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, ck]

/-- The split of the weight `(1+w)^k e^{-kw}`. -/
lemma conv_uk_gk (k : ℕ) (s : ℂ) (hs : s ^ 2 = k) :
    PowerSeries.mk (conv (uk k) (gk s)) = PowerSeries.mk ClusterExpansion.one ^ k * PowerSeries.mk en ^ k := by
  have hu : PowerSeries.mk (uk k) = PowerSeries.mk us ^ k := PowerSeries.ext fun n => by rw [coeff_mk, uk]
  rw [mk_conv, hu, ← mk_gs_pow k s hs, ← mul_pow, ← mul_pow, ← mk_conv, conv_us_gs, mk_conv]

variable {r δ : ℝ} {W : Fin N → Fin N → ℂ}

/-- The weight `e^{-w}` is invisible when the rows of the covariance vanish. -/
lemma E_conv_en (hsym : ∀ a b, W a b = W b a) (hrow : ∀ d, ∑ c, W c d = 0) (hδ : 0 < δ) (hW : Bd W δ)
    (hr : Real.sqrt (Real.exp 1 * δ) ≤ r) (hr0 : 0 ≤ r) {B : ℝ} (hB : 0 ≤ B) (h : 2 * (B + 1) * r < 1)
    {f : ℕ → ℂ} (hf : Good B f) : E W (fun _ => conv f en) = E W (fun _ => f) := by
  have hf2 : Adm2 r f := adm2_of_good hB hr0 (by nlinarith) hf
  have hen : Adm2 r en := adm2_of_good zero_le_one hr0 (by nlinarith) good_en
  rw [E_conv hδ hW hr f en hf2 hen]
  exact tsum_congr fun n => by rw [mom_en hsym hrow hδ hW hr hen]

lemma E_en_pow (hsym : ∀ a b, W a b = W b a) (hrow : ∀ d, ∑ c, W c d = 0) (hδ : 0 < δ) (hW : Bd W δ)
    (hr : Real.sqrt (Real.exp 1 * δ) ≤ r) (hr0 : 0 ≤ r) {B : ℝ} (hB : 0 ≤ B) {f : ℕ → ℂ} (hf : Good B f)
    (j : ℕ) (h : 2 * (B + j) * r < 1) :
    E W (fun _ m => coeff m (PowerSeries.mk f * PowerSeries.mk en ^ j)) = E W (fun _ => f) := by
  induction j with
  | zero =>
    have : (fun m => coeff m (PowerSeries.mk f * PowerSeries.mk en ^ 0)) = f := funext fun m => by simp
    rw [this]
  | succ j ih =>
    have hj : 2 * (B + j) * r < 1 := lt_of_le_of_lt (by push_cast; nlinarith) h
    have e : (fun m => coeff m (PowerSeries.mk f * PowerSeries.mk en ^ (j + 1))) =
        conv (fun m => coeff m (PowerSeries.mk f * PowerSeries.mk en ^ j)) en := by
      funext m
      have : PowerSeries.mk (fun m => coeff m (PowerSeries.mk f * PowerSeries.mk en ^ j)) = PowerSeries.mk f * PowerSeries.mk en ^ j :=
        PowerSeries.ext fun n => coeff_mk _ _
      rw [pow_succ, ← mul_assoc, ← this, ← mk_conv, coeff_mk, this]
    have hg : Good (B + j) (fun m => coeff m (PowerSeries.mk f * PowerSeries.mk en ^ j)) := by
      have h1 := good_conv hB (mul_nonneg (Nat.cast_nonneg j) zero_le_one) hf (good_pow zero_le_one good_en j)
      rw [mul_one] at h1
      have e2 : (fun m => coeff m (PowerSeries.mk f * PowerSeries.mk en ^ j)) = conv f (fun m => coeff m (PowerSeries.mk en ^ j)) := by
        funext m
        have : PowerSeries.mk (fun m => coeff m (PowerSeries.mk en ^ j)) = PowerSeries.mk en ^ j := PowerSeries.ext fun n => coeff_mk _ _
        rw [← this, ← mk_conv, coeff_mk, this]
      rw [e2]; exact h1
    rw [e, E_conv_en hsym hrow hδ hW hr hr0 (add_nonneg hB (Nat.cast_nonneg _))
      (lt_of_le_of_lt (by push_cast; nlinarith) h) hg, ih hj]

/-- Change of covariance for the weight `u_k g_k`. `W` is the covariance and `Γ = (1 + kW)⁻¹ W`. -/
lemma E_weight {Γ : Fin N → Fin N → ℂ} (hk : 1 ≤ k) (hsym : ∀ a b, W a b = W b a)
    (hsymΓ : ∀ a b, Γ a b = Γ b a) (hrow : ∀ d, ∑ c, W c d = 0)
    (hδ : 0 < δ) (hW : Bd W δ) (hWk : Bd (fun a b => (k : ℂ) * W a b) δ)
    (hr : Real.sqrt (Real.exp 1 * δ) ≤ r) (hr0 : 0 < r) (hsmall : 16 * k * r < 1)
    (hsolve : ∀ y v : Fin N → ℂ, (∀ c, y c = ∑ d, (k : ℂ) * W c d * (v d - y d)) →
      ∀ c, y c = ∑ d, (k : ℂ) * Γ c d * v d) :
    E W (fun _ => ck k) =
      ClusterExpansion.mom (fun a b => (k : ℂ) * W a b) gs 0 * E Γ (fun _ => uk k) := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set s : ℂ := (Real.sqrt k : ℂ) with hsd
  have hs2 : s ^ 2 = (k : ℂ) := by
    rw [hsd, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hs2
    exact (by exact_mod_cast (by omega : k ≠ 0) : (k : ℂ) ≠ 0) hs2.symm
  have gck : Good k (ck k) := by
    have h := good_pow zero_le_one (f := ClusterExpansion.one) (fun m => by
      rw [one_pow]; unfold ClusterExpansion.one
      split_ifs with h
      · interval_cases m <;> simp
      · rw [norm_zero]; positivity) k
    rw [mul_one, ← ck_eq] at h
    exact h
  have guk : Good (k * 3) (uk k) := good_pow (by norm_num) good_us k
  have ggk : Good k (gk s) := by
    intro m
    unfold gk
    rw [norm_mul, norm_pow, hsd, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt k ≤ k := by
      rw [Real.sqrt_le_left (by positivity)]; exact le_self_pow₀ k1 two_ne_zero
    refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 m) (gs_bound m) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have huk : Adm2 r (uk k) := adm2_of_good (by positivity) hr0.le (by nlinarith) guk
  have hgk : Adm2 r (gk s) := adm2_of_good (by positivity) hr0.le (by nlinarith) ggk
  have hg : Adm2 r gs := adm2_of_good zero_le_one hr0.le (by nlinarith) good_gs
  have hg' : Adm2 (2 * r) gs := adm2_of_good zero_le_one (by positivity) (by nlinarith) good_gs
  -- remove `e^{-kw}`
  have h1 : E W (fun _ => conv (uk k) (gk s)) = E W (fun _ => ck k) := by
    have e : conv (uk k) (gk s) = fun m => coeff m (PowerSeries.mk (ck k) * PowerSeries.mk en ^ k) := by
      have hc : PowerSeries.mk (ck k) = PowerSeries.mk ClusterExpansion.one ^ k := by
        rw [ck_eq]; exact PowerSeries.ext fun n => coeff_mk _ _
      funext m
      rw [hc, ← conv_uk_gk k s hs2, coeff_mk]
    rw [e]
    exact E_en_pow hsym hrow hδ hW hr hr0.le (Nat.cast_nonneg _) gck k (by nlinarith)
  rw [← h1, E_conv hδ hW hr _ _ huk hgk]
  unfold E
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  -- the moments with the weight `exp(-k w²/2)`
  have hterm : ∀ p : Fin N → ℕ, (∏ a, gs (p a)) * haf (fun a b => (k : ℂ) * W a b) (n + p) =
      s ^ sz n * ((∏ a, gk s (p a)) * haf W (n + p)) := by
    intro p
    have hp : ∏ a, gk s (p a) = s ^ sz p * ∏ a, gs (p a) := by
      unfold gk sz
      rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    by_cases h0 : ∏ a, gs (p a) = 0
    · rw [hp, h0]; ring
    have hpa : ∀ a, p a % 2 = 0 := by
      intro a
      have : gs (p a) ≠ 0 := fun h => h0 (prod_eq_zero (mem_univ a) h)
      have odd : ∀ m, gs (2 * m + 1) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, gs, ih, neg_zero, zero_div]
      by_contra h
      apply this
      rw [show p a = 2 * (p a / 2) + 1 by omega]
      exact odd _
    have hsp : sz p % 2 = 0 := by
      unfold sz
      rw [sum_nat_mod, sum_eq_zero fun a _ => hpa a]
      rfl
    rw [hp, haf_smul, sz_add]
    by_cases hn : (sz n + sz p) % 2 = 0
    · have hsn : sz n % 2 = 0 := by omega
      have e1 : (sz n + sz p) / 2 = sz n / 2 + sz p / 2 := by omega
      have e2 : ∀ m, m % 2 = 0 → s ^ m = (k : ℂ) ^ (m / 2) := fun m hm => by
        rw [← hs2, ← pow_mul]; congr 1; omega
      rw [e1, pow_add, e2 _ hsn, e2 _ hsp]
      ring
    · rw [haf_odd W (p := n + p) (by rw [sz_add]; exact hn)]
      ring
  have hm : ClusterExpansion.mom (fun a b => (k : ℂ) * W a b) gs n =
      s ^ sz n * ClusterExpansion.mom W (gk s) n := by
    unfold ClusterExpansion.mom
    rw [← tsum_mul_left]
    exact tsum_congr hterm
  have hΓk : ∀ a b, (k : ℂ) * Γ a b = (k : ℂ) * Γ b a := fun a b => by rw [hsymΓ]
  have hmg := mom_gauss (W := fun a b => (k : ℂ) * W a b) (Γ := fun a b => (k : ℂ) * Γ a b)
    (fun a b => by rw [hsym]) hΓk hδ hWk hr hr0 hg hg' hsolve n
  rw [hm, haf_smul] at hmg
  have key : s ^ sz n * ClusterExpansion.mom W (gk s) n =
      s ^ sz n * (ClusterExpansion.mom (fun a b => (k : ℂ) * W a b) gs 0 * haf Γ n) := by
    rw [hmg]
    by_cases hn : sz n % 2 = 0
    · have : s ^ sz n = (k : ℂ) ^ (sz n / 2) := by
        rw [← hs2, ← pow_mul]; congr 1; omega
      rw [this]; ring
    · rw [haf_odd Γ hn]; ring
  rw [mul_left_cancel₀ (pow_ne_zero _ hs0) key]
  ring

end

end DenseHost.Blocks
