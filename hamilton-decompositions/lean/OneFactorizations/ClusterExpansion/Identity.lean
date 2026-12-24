module

public import OneFactorizations.ClusterExpansion.Cluster

@[expose] public section

/-!
# The all-matchings polynomial as `D · Ξ([N])`
-/

namespace OneFactorizations.ClusterExpansion

open Finset Equiv PowerSeries OneFactorizations.Common
open scoped Classical

noncomputable section

variable {N : ℕ} {δ ρ : ℝ}

/-! ## Coefficient sequences -/

/-- Coefficients of `exp(-w + w²/2)`. -/
def hs : ℕ → ℂ
  | 0 => 1
  | 1 => -1
  | m + 2 => (hs m - hs (m + 1)) / (m + 2)

/-- Coefficients of `exp(-w²/2)`. -/
def gs : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | m + 2 => -gs m / (m + 2)

/-- Coefficients of `exp(-w)`. -/
def en (m : ℕ) : ℂ := (-1) ^ m / m.factorial

/-- Coefficients of `1 + w`. -/
def one (m : ℕ) : ℂ := if m ≤ 1 then 1 else 0

/-- Coefficients of `w² exp(-w + w²/2)`. -/
def bs (m : ℕ) : ℂ := if m < 2 then 0 else hs (m - 2)

/-- Coefficients of `(1 + w) exp(-w + w²/2)`. -/
def us : ℕ → ℂ
  | 0 => 1
  | m + 1 => bs m / (m + 1)

lemma der_us : der us = bs := by
  funext m
  have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  simp only [der, us]
  field_simp

/-- Cauchy product. -/
def conv (f w : ℕ → ℂ) (m : ℕ) : ℂ := ∑ x ∈ antidiagonal m, f x.1 * w x.2

lemma mk_conv (f w : ℕ → ℂ) : PowerSeries.mk (conv f w) = mk f * mk w := by
  ext m
  rw [coeff_mk, coeff_mul]
  simp [conv]

lemma dmk_hs : d⁄dX (PowerSeries.mk hs) = (X - 1) * PowerSeries.mk hs := by
  ext m
  rw [coeff_derivative, sub_mul, one_mul, map_sub, coeff_mk, coeff_mk]
  rcases m with _ | m
  · simp [hs]
  · rw [coeff_succ_X_mul, coeff_mk, hs]
    have : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
    have e : ((m + 1 : ℕ) : ℂ) + 1 = (m : ℂ) + 2 := by push_cast; ring
    rw [e, div_mul_cancel₀ _ this]

lemma dmk_gs : d⁄dX (PowerSeries.mk gs) = -(X * PowerSeries.mk gs) := by
  ext m
  rw [coeff_derivative, map_neg, coeff_mk]
  rcases m with _ | m
  · simp [gs]
  · rw [coeff_succ_X_mul, coeff_mk, gs]
    have : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
    have e : ((m + 1 : ℕ) : ℂ) + 1 = (m : ℂ) + 2 := by push_cast; ring
    rw [e, div_mul_cancel₀ _ this]

lemma hs_mul_gs : PowerSeries.mk hs * PowerSeries.mk gs = PowerSeries.mk en := by
  set y := PowerSeries.mk hs * PowerSeries.mk gs with hy
  have hd : d⁄dX y = -y := by
    rw [hy, Derivation.leibniz, dmk_hs, dmk_gs, smul_eq_mul, smul_eq_mul]
    ring
  ext m
  rw [coeff_mk]
  induction m with
  | zero => simp [hy, en, hs, gs]
  | succ m ih =>
    have h := congrArg (coeff m) hd
    rw [coeff_derivative, map_neg, ih] at h
    have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
    have h2 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [← eq_div_iff h1] at h
    rw [h, en, en, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp

lemma mk_us : PowerSeries.mk us = (1 + X) * PowerSeries.mk hs := by
  refine derivative.ext ?_ ?_
  · have e : d⁄dX ((1 + X) * PowerSeries.mk hs) = X ^ 2 * PowerSeries.mk hs := by
      rw [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, derivative_X, dmk_hs,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    ext m
    rw [coeff_derivative, coeff_mk, coeff_X_pow_mul']
    have h := congrFun der_us m
    rw [der] at h
    rw [mul_comm, h, bs]
    by_cases hm : m < 2
    · rw [if_pos hm, if_neg (by omega)]
    · rw [if_neg hm, if_pos (by omega), coeff_mk]
  · simp [← coeff_zero_eq_constantCoeff_apply, coeff_mul, us, hs]

lemma mk_one : PowerSeries.mk one = 1 + X := by
  ext m
  rw [coeff_mk, map_add, coeff_one, coeff_X, one]
  rcases m with _ | _ | m <;> simp

lemma conv_us_gs : conv us gs = conv one en := by
  have h : PowerSeries.mk (conv us gs) = PowerSeries.mk (conv one en) := by
    rw [mk_conv, mk_conv, mk_us, mk_one, mul_assoc, hs_mul_gs]
  funext m
  simpa using congrArg (coeff m) h

/-- Summation along the finite fibres of a map. -/
lemma tsum_fibres {α β : Type*} (g : α → β) (F : α → ℂ) (hs : Summable F) (A : β → Finset α)
    (hA : ∀ b x, x ∈ A b ↔ g x = b) : ∑' x, F x = ∑' b, ∑ x ∈ A b, F x := by
  refine (hs.hasSum.tsum_fiberwise g).tsum_eq.symm.trans (tsum_congr fun b => ?_)
  have e : g ⁻¹' {b} = (A b : Set α) := by
    ext x; simp [hA]
  rw [tsum_congr_set_coe F e, Finset.tsum_subtype']

/-! ## Moments weighted by a power series -/

/-- `E_W[ξ^n ∏ w(ξ_a)]`. -/
def mom (W : Fin N → Fin N → ℂ) (w : ℕ → ℂ) (n : Fin N → ℕ) : ℂ :=
  ∑' p : Fin N → ℕ, (∏ a, w (p a)) * haf W (n + p)

lemma beta_add {ρ : ℝ} (hρ : 0 ≤ ρ) (i j : ℕ) :
    beta ρ (i + j) ≤ (beta ρ i * 2 ^ i) * (beta ρ j * 2 ^ j) := by
  have h : (i + j).factorial ≤ 2 ^ (i + j) * (i.factorial * j.factorial) := by
    have h1 := Nat.add_choose_mul_factorial_mul_factorial i j
    calc (i + j).factorial = (i + j).choose j * (i.factorial * j.factorial) := by
          rw [← h1, mul_assoc]
      _ ≤ 2 ^ (i + j) * (i.factorial * j.factorial) :=
          Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
  have h2 : Real.sqrt (i + j).factorial ≤
      2 ^ (i + j) * (Real.sqrt i.factorial * Real.sqrt j.factorial) := by
    have h3 : ((i + j).factorial : ℝ) ≤ 2 ^ (i + j) * (i.factorial * j.factorial) := by
      exact_mod_cast h
    refine (Real.sqrt_le_sqrt h3).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h4 : (1 : ℝ) ≤ 2 ^ (i + j) := one_le_pow₀ one_le_two
    rw [Real.sqrt_le_left (by positivity)]
    exact le_self_pow₀ h4 two_ne_zero
  unfold beta
  refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ _)).trans_eq ?_
  rw [pow_add, pow_add]
  ring

/-- Convergence at twice the weight. -/
def Adm2 (ρ : ℝ) (f : ℕ → ℂ) : Prop := Summable fun m => ‖f m‖ * beta ρ m * 2 ^ m

lemma summable_weights2 (hρ : 0 ≤ ρ) {f : Fin N → ℕ → ℂ} (hf : ∀ a, Adm2 ρ (f a)) :
    Summable fun n : Fin N → ℕ => ∏ a, ‖f a (n a)‖ * beta ρ (n a) * 2 ^ n a :=
  summable_pi_prod (fun a m => ‖f a m‖ * beta ρ m * 2 ^ m)
    (fun _ _ => mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hρ _)) (by positivity)) hf

lemma summable_pair {W : Fin N → Fin N → ℂ} (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) {f w : Fin N → ℕ → ℂ} (hf : ∀ a, Adm2 ρ (f a))
    (hw : ∀ a, Adm2 ρ (w a)) :
    Summable fun x : (Fin N → ℕ) × (Fin N → ℕ) =>
      (∏ a, f a (x.1 a)) * ((∏ a, w a (x.2 a)) * haf W (x.1 + x.2)) := by
  have hρ0 : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hρ
  have hnn : ∀ g : Fin N → ℕ → ℂ, ∀ n : Fin N → ℕ,
      0 ≤ ∏ a, ‖g a (n a)‖ * beta ρ (n a) * 2 ^ n a := fun g n => prod_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (beta_nonneg hρ0 _)) (by positivity)
  refine Summable.of_norm_bounded
    (Summable.mul_of_nonneg (summable_weights2 hρ0 hf) (summable_weights2 hρ0 hw)
      (hnn f) (hnn w)) fun x => ?_
  have h1 : ‖haf W (x.1 + x.2)‖ ≤
      ∏ a, (beta ρ (x.1 a) * 2 ^ x.1 a) * (beta ρ (x.2 a) * 2 ^ x.2 a) :=
    (haf_bound hδ hW hρ _).trans
      (prod_le_prod₀ (fun a _ => beta_nonneg hρ0 _) fun a _ => beta_add hρ0 _ _)
  rw [norm_mul, norm_mul, norm_prod, norm_prod]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
    (prod_nonneg fun a _ => norm_nonneg _)) (prod_nonneg fun a _ => norm_nonneg _)).trans_eq ?_
  simp only [prod_mul_distrib]
  ring

/-- The Cauchy product inside `E`. -/
lemma E_conv {W : Fin N → Fin N → ℂ} (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (f w : ℕ → ℂ) (hf : Adm2 ρ f) (hw : Adm2 ρ w) :
    E W (fun _ => conv f w) = ∑' n : Fin N → ℕ, (∏ a, f (n a)) * mom W w n := by
  set F : (Fin N → ℕ) × (Fin N → ℕ) → ℂ :=
    fun x => (∏ a, f (x.1 a)) * ((∏ a, w (x.2 a)) * haf W (x.1 + x.2)) with hF
  have hs : Summable F := summable_pair hδ hW hρ (f := fun _ => f) (w := fun _ => w)
    (fun _ => hf) (fun _ => hw)
  have h1 : ∑' x, F x = ∑' n : Fin N → ℕ, (∏ a, f (n a)) * mom W w n := by
    rw [hs.tsum_prod]
    refine tsum_congr fun n => ?_
    unfold mom
    rw [← tsum_mul_left]
  set A : (Fin N → ℕ) → Finset ((Fin N → ℕ) × (Fin N → ℕ)) := fun m =>
    (Fintype.piFinset fun a => antidiagonal (m a)).image fun g => (fun a => (g a).1, fun a => (g a).2)
    with hA
  have hmem : ∀ (m : Fin N → ℕ) x, x ∈ A m ↔ x.1 + x.2 = m := by
    intro m x
    simp only [hA, Finset.mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      funext a
      exact mem_antidiagonal.1 (Fintype.mem_piFinset.1 hg a)
    · intro h
      refine ⟨fun a => (x.1 a, x.2 a), Fintype.mem_piFinset.2 fun a => ?_, rfl⟩
      exact mem_antidiagonal.2 (congrFun h a)
  rw [← h1, tsum_fibres (fun x => x.1 + x.2) F hs A hmem]
  refine tsum_congr fun m => ?_
  simp only [hA]
  rw [sum_image]
  swap
  · intro g _ g' _ h
    funext a
    exact Prod.ext (congrFun (congrArg Prod.fst h) a) (congrFun (congrArg Prod.snd h) a)
  unfold conv
  rw [prod_univ_sum, sum_mul]
  refine sum_congr rfl fun g hg => ?_
  have h3 : (fun a => (g a).1) + (fun a => (g a).2) = m := by
    funext a
    exact mem_antidiagonal.1 (Fintype.mem_piFinset.1 hg a)
  simp only [hF, h3, prod_mul_distrib]
  ring

/-! ## The weight `exp(-w)` does not change the moments -/

lemma en_succ (m : ℕ) : (m + 1 : ℂ) * en (m + 1) = -en m := by
  have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have h2 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [en, en, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma prod_shift (w : ℕ → ℂ) (q : Fin N → ℕ) (c : Fin N) :
    ∏ a, w ((q + e1 c) a) = w (q c + 1) * ∏ a ∈ univ.erase c, w (q a) := by
  rw [← mul_prod_erase _ _ (mem_univ c)]
  congr 1
  · simp [e1]
  · exact prod_congr rfl fun a ha => by simp [e1, Pi.single_eq_of_ne (ne_of_mem_erase ha)]

lemma sum_en_haf {W : Fin N → Fin N → ℂ} (hsym : ∀ a b, W a b = W b a)
    (hrow : ∀ d, ∑ c, W c d = 0) (n : Fin N → ℕ) (j : ℕ) :
    ∑ p ∈ piAntidiag (univ : Finset (Fin N)) (j + 1), (∏ a, en (p a)) * haf W (n + p) = 0 := by
  have hmem : ∀ (p : Fin N → ℕ) (k : ℕ), p ∈ piAntidiag (univ : Finset (Fin N)) k ↔ sz p = k := by
    intro p k
    simp [mem_piAntidiag, sz]
  have h : ∀ c : Fin N, ∑ p ∈ piAntidiag univ (j + 1), (p c : ℂ) * ((∏ a, en (p a)) * haf W (n + p))
      = -∑ q ∈ piAntidiag univ j, (∏ a, en (q a)) * haf W (n + q + e1 c) := by
    intro c
    rw [← sum_neg_distrib]
    symm
    refine sum_bij_ne_zero (fun q _ _ => q + e1 c) (fun q hq _ => ?_)
      (fun _ _ _ _ _ _ h => add_right_cancel h) (fun p hp hp0 => ?_) (fun q _ _ => ?_)
    · rw [hmem] at hq ⊢
      rw [sz_add, sz_e1, hq]
    · have hpc : p c ≠ 0 := by
        intro h0
        simp [h0] at hp0
      have e := sub_add_e1 hpc
      have hq : p - e1 c ∈ piAntidiag univ j := by
        rw [hmem] at hp ⊢
        have := sz_sub_e1 hpc
        omega
      have key : -((∏ a, en ((p - e1 c) a)) * haf W (n + (p - e1 c) + e1 c)) =
          (p c : ℂ) * ((∏ a, en (p a)) * haf W (n + p)) := by
        conv_rhs => rw [← e]
        rw [prod_shift en, ← add_assoc, ← mul_prod_erase _ (fun a => en ((p - e1 c) a)) (mem_univ c)]
        have h1 : (((p - e1 c + e1 c) c : ℕ) : ℂ) = ((p - e1 c) c : ℂ) + 1 := by simp [e1]
        have h2 := en_succ ((p - e1 c) c)
        rw [h1]
        linear_combination (-(∏ a ∈ univ.erase c, en ((p - e1 c) a)) *
          haf W (n + (p - e1 c) + e1 c)) * h2
      exact ⟨p - e1 c, hq, by rw [key]; exact hp0, e⟩
    · have h1 : (((q + e1 c) c : ℕ) : ℂ) = (q c : ℂ) + 1 := by simp [e1]
      have h2 := en_succ (q c)
      rw [prod_shift en, ← add_assoc, ← mul_prod_erase _ (fun a => en (q a)) (mem_univ c), h1]
      linear_combination (-(∏ a ∈ univ.erase c, en (q a)) * haf W (n + q + e1 c)) * h2
  have htot : ((j + 1 : ℕ) : ℂ) * ∑ p ∈ piAntidiag univ (j + 1), (∏ a, en (p a)) * haf W (n + p)
      = 0 := by
    have h1 : ((j + 1 : ℕ) : ℂ) * ∑ p ∈ piAntidiag univ (j + 1), (∏ a, en (p a)) * haf W (n + p)
        = ∑ c : Fin N, ∑ p ∈ piAntidiag univ (j + 1),
          (p c : ℂ) * ((∏ a, en (p a)) * haf W (n + p)) := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [← sum_mul, ← Nat.cast_sum]
      congr 2
      exact ((hmem _ _).1 hp).symm
    have h2 : ∀ q : Fin N → ℕ, ∑ c, haf W (n + q + e1 c) = 0 := by
      intro q
      simp only [haf_wick W hsym]
      rw [sum_comm]
      refine sum_eq_zero fun d _ => ?_
      rw [← sum_mul, ← sum_mul, hrow, zero_mul, zero_mul]
    rw [h1]
    simp only [h]
    rw [sum_neg_distrib, sum_comm, neg_eq_zero]
    exact sum_eq_zero fun q _ => by rw [← mul_sum, h2, mul_zero]
  exact (mul_eq_zero.1 htot).resolve_left (Nat.cast_ne_zero.2 j.succ_ne_zero)

lemma summable_mom {W : Fin N → Fin N → ℂ} (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (w : ℕ → ℂ) (hw : Adm2 ρ w) (n : Fin N → ℕ) :
    Summable fun p : Fin N → ℕ => (∏ a, w (p a)) * haf W (n + p) := by
  have hs : Adm2 ρ (Pi.single 0 1) := summable_of_ne_finset_zero (s := {0}) fun m hm => by
    rw [Finset.mem_singleton] at hm
    simp [Pi.single_eq_of_ne hm]
  have h := summable_pair hδ hW hρ (f := fun a => Pi.single (n a) 1) (w := fun _ => w)
    (fun a => summable_of_ne_finset_zero (s := {n a}) fun m hm => by
      rw [Finset.mem_singleton] at hm
      simp [Pi.single_eq_of_ne hm]) (fun _ => hw)
  have hinj : Function.Injective fun p : Fin N → ℕ => (n, p) := fun _ _ h => congrArg Prod.snd h
  refine (h.comp_injective hinj).congr fun p => ?_
  simp

lemma mom_en {W : Fin N → Fin N → ℂ} (hsym : ∀ a b, W a b = W b a)
    (hrow : ∀ d, ∑ c, W c d = 0) (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (hen : Adm2 ρ en) (n : Fin N → ℕ) :
    mom W en n = haf W n := by
  set F : (Fin N → ℕ) → ℂ := fun p => (∏ a, en (p a)) * haf W (n + p) with hF
  have hs : Summable F := summable_mom hδ hW hρ en hen n
  unfold mom
  change ∑' p, F p = _
  have hmem : ∀ (k : ℕ) (p : Fin N → ℕ),
      p ∈ piAntidiag (univ : Finset (Fin N)) k ↔ sz p = k := by
    intro k p
    simp [mem_piAntidiag, sz]
  rw [tsum_fibres (sz (N := N)) F hs (fun k => piAntidiag univ k) hmem]
  rw [tsum_eq_single 0]
  · rw [piAntidiag_zero, sum_singleton, hF]
    simp [en]
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact sum_en_haf hsym hrow n j

/-! ## The weight `exp(-w²/2)` changes the covariance -/

lemma gs_succ (m : ℕ) : ((m : ℂ) + 2) * gs (m + 2) = -gs m := by
  have h1 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
  rw [gs, mul_div_cancel₀ _ h1]

/-- `E_W[∂_d (ξ^n) ...]` after one more integration by parts. -/
lemma sum_gs_shift (W : Fin N → Fin N → ℂ) (n : Fin N → ℕ) (d : Fin N) :
    ∑' p : Fin N → ℕ, (∏ a, gs (p a)) * p d * haf W (n + p - e1 d) =
      -mom W gs (n + e1 d) := by
  unfold mom
  rw [← tsum_neg]
  set g : (Fin N → ℕ) → Fin N → ℕ := fun r => r + e1 d + e1 d with hg
  have hinj : Function.Injective g := shift_inj d d
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun r => ?_
    have h1 : (∏ a, gs (g r a)) * (g r d : ℂ) = -∏ a, gs (r a) := by
      have e : ∏ a, gs (g r a) = gs (r d + 2) * ∏ a ∈ univ.erase d, gs (r a) := by
        rw [← mul_prod_erase _ _ (mem_univ d)]
        congr 1
        · simp [hg, e1]
        · exact prod_congr rfl fun a ha => by
            simp [hg, e1, Pi.single_eq_of_ne (ne_of_mem_erase ha)]
      have e2 : (g r d : ℂ) = (r d : ℂ) + 2 := by
        simp [hg, e1]; ring
      rw [e, e2, ← mul_prod_erase _ (fun a => gs (r a)) (mem_univ d)]
      linear_combination (∏ a ∈ univ.erase d, gs (r a)) * gs_succ (r d)
    have h2 : n + g r - e1 d = n + e1 d + r := by
      funext a
      simp only [hg, Pi.sub_apply, Pi.add_apply]
      omega
    rw [h1, h2, neg_mul]
  · intro p hp
    rw [Function.mem_support] at hp
    have h0 : p d ≠ 0 := by
      intro h; simp [h] at hp
    have h1 : p d ≠ 1 := by
      intro h
      apply hp
      rw [prod_eq_zero (mem_univ d) (by rw [h]; rfl), zero_mul, zero_mul]
    refine ⟨p - e1 d - e1 d, ?_⟩
    have h2 : (p - e1 d) d ≠ 0 := by
      simp [e1]; omega
    change p - e1 d - e1 d + e1 d + e1 d = p
    rw [sub_add_e1 h2, sub_add_e1 h0]

lemma mom_rec {W : Fin N → Fin N → ℂ} (hsym : ∀ a b, W a b = W b a) (hδ : 0 < δ) (hW : Bd W δ)
    (hρ : Real.sqrt (Real.exp 1 * δ) ≤ ρ) (hρ0 : 0 < ρ) (hg : Adm2 ρ gs)
    (hg' : Adm2 (2 * ρ) gs) (n : Fin N → ℕ) (c : Fin N) :
    mom W gs (n + e1 c) =
      ∑ d, W c d * (n d * mom W gs (n - e1 d) - mom W gs (n + e1 d)) := by
  have hA : ∀ d, (Summable fun p : Fin N → ℕ => (∏ a, gs (p a)) * n d * haf W (n + p - e1 d)) ∧
      ∑' p : Fin N → ℕ, (∏ a, gs (p a)) * n d * haf W (n + p - e1 d) =
        n d * mom W gs (n - e1 d) := by
    intro d
    by_cases hd : n d = 0
    · simp [hd, summable_zero]
    have e : (fun p : Fin N → ℕ => (∏ a, gs (p a)) * n d * haf W (n + p - e1 d)) =
        fun p => (n d : ℂ) * ((∏ a, gs (p a)) * haf W (n - e1 d + p)) := by
      funext p
      have h : n + p - e1 d = n - e1 d + p := by
        conv_lhs => rw [← sub_add_e1 hd]
        funext a
        simp only [Pi.sub_apply, Pi.add_apply]
        omega
      rw [h]; ring
    rw [e]
    exact ⟨(summable_mom hδ hW hρ gs hg _).mul_left _, tsum_mul_left⟩
  have hB : ∀ d, Summable fun p : Fin N → ℕ => (∏ a, gs (p a)) * p d * haf W (n + p - e1 d) := by
    intro d
    refine Summable.of_norm_bounded ((summable_weights2 (mul_nonneg zero_le_two hρ0.le)
      (f := fun _ : Fin N => gs) fun _ => hg').mul_left
      ((∏ a, beta ρ (n a) * 2 ^ n a) / ρ)) fun p => ?_
    have hbn : ∀ m, 0 ≤ beta ρ m := beta_nonneg hρ0.le
    have h2ρ : ∀ m, beta (2 * ρ) m = beta ρ m * 2 ^ m := fun m => by
      unfold beta; rw [mul_pow]; ring
    have hR : 0 ≤ (∏ a, beta ρ (n a) * 2 ^ n a) / ρ :=
      div_nonneg (prod_nonneg fun a _ => mul_nonneg (hbn _) (by positivity)) hρ0.le
    by_cases hd : p d = 0
    · simp only [hd, Nat.cast_zero, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg hR (prod_nonneg fun a _ => mul_nonneg (mul_nonneg (norm_nonneg _)
        (beta_nonneg (mul_nonneg zero_le_two hρ0.le) _)) (by positivity))
    set m := n + p - e1 d with hm
    have hm1 : m + e1 d = n + p := by
      refine funext fun a => ?_
      by_cases ha : a = d
      · subst ha; simp [hm, e1]; omega
      · simp [hm, e1, Pi.single_eq_of_ne ha]
    have h3 : ρ * ∏ a, beta ρ (m a) ≤ ∏ a, beta ρ ((n + p) a) := by
      rw [← hm1, ← mul_prod_erase _ _ (mem_univ d), ← mul_prod_erase (univ : Finset (Fin N))
        (fun a => beta ρ ((m + e1 d) a)) (mem_univ d), ← mul_assoc]
      have e : ∏ a ∈ univ.erase d, beta ρ ((m + e1 d) a) = ∏ a ∈ univ.erase d, beta ρ (m a) :=
        prod_congr rfl fun a ha => by simp [e1, Pi.single_eq_of_ne (ne_of_mem_erase ha)]
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun a _ => hbn _)
      have e2 : (m + e1 d) d = m d + 1 := by simp [e1]
      rw [e2, beta_succ]
      refine mul_le_mul_of_nonneg_right ?_ (hbn _)
      exact le_mul_of_one_le_left hρ0.le
        (Real.one_le_sqrt.2 (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    have h4 : ∏ a, beta ρ ((n + p) a) ≤
        (∏ a, beta ρ (n a) * 2 ^ n a) * ∏ a, beta ρ (p a) * 2 ^ p a := by
      rw [← prod_mul_distrib]
      exact prod_le_prod₀ (fun a _ => hbn _) fun a _ => beta_add hρ0.le _ _
    have h5 : (p d : ℝ) ≤ ∏ a, (2 : ℝ) ^ p a := by
      have h6 : (p d : ℝ) ≤ 2 ^ p d := by exact_mod_cast (Nat.lt_two_pow_self).le
      refine h6.trans ?_
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ one_le_two
        (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ d))
    have h7 : ‖haf W m‖ ≤
        (∏ a, beta ρ (n a) * 2 ^ n a) / ρ * ∏ a, beta ρ (p a) * 2 ^ p a := by
      refine (haf_bound hδ hW hρ m).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ0, mul_comm]
      exact h3.trans h4
    have h8 : ∏ a, ‖gs (p a)‖ * beta (2 * ρ) (p a) * 2 ^ p a =
        (∏ a, ‖gs (p a)‖) * (∏ a, beta ρ (p a) * 2 ^ p a) * ∏ a, (2 : ℝ) ^ p a := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun a _ => by rw [h2ρ]
    rw [norm_mul, norm_mul, norm_prod, Complex.norm_natCast, h8]
    have h9 : 0 ≤ ∏ a, ‖gs (p a)‖ := prod_nonneg fun a _ => norm_nonneg _
    have h10 : 0 ≤ ∏ a, beta ρ (p a) * 2 ^ p a :=
      prod_nonneg fun a _ => mul_nonneg (hbn _) (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 h9) h7 (norm_nonneg _)
      (mul_nonneg h9 (prod_nonneg fun a _ => by positivity))).trans_eq ?_
    ring
  have h1 : mom W gs (n + e1 c) = ∑' p : Fin N → ℕ, ∑ d, W c d *
      ((∏ a, gs (p a)) * n d * haf W (n + p - e1 d) +
        (∏ a, gs (p a)) * p d * haf W (n + p - e1 d)) := by
    refine tsum_congr fun p => ?_
    rw [add_right_comm, haf_wick W hsym, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [Pi.add_apply, Nat.cast_add]
    ring
  rw [h1, Summable.tsum_finsetSum fun d _ => ((hA d).1.add (hB d)).mul_left _]
  refine sum_congr rfl fun d _ => ?_
  rw [tsum_mul_left, (hA d).1.tsum_add (hB d), (hA d).2, sum_gs_shift, sub_eq_add_neg]

end

end OneFactorizations.ClusterExpansion
