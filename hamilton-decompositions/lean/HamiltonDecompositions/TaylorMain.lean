module

public import HamiltonDecompositions.TaylorStat

/-!
# `taylorForm : TaylorForm`

Up to the factor `(2N)^{-|S|}`, the moments attached to a kernel are `2^(number of paths) N^k (N-k-1)! / (N-1)!` on the
families contained in a Hamilton cycle, and zero on the others: a set function with small cumulants (`weight_exists`).
The machinery of the cumulants is the one of the project `twoFactorizations`.
-/

@[expose] public section

namespace HamiltonDecompositions.Taylor

open Finset Filter Asymptotics
open OneFactorizations (regs Ymat)
open OneFactorizations.Cumulants
open OneFactorizations.Cumulants.SF
open TwoFactorizations (pdens tendsto_bsize)
open TwoFactorizations.TFC
open TwoFactorizations.Taylor (Dis Ok ok_comp dgr ends ends_comp Deg Kl deg_ends dgr_filter logP kl_logP exp_logP ok_mono chi_le_one
  exists_bad tendsto_odd ord_cum_weight ord_inv kl_const deg_card ind rk)
open HamiltonDecompositions.Forest
open scoped Classical

noncomputable section

variable {i : ℕ} {γ β : Type*} {y : Fin i × Fin 2 → γ} {lab : Fin i → β}

theorem okH_mono {S T : Finset (Fin i)} (h : OkH y S) (hT : T ⊆ S) : OkH y T :=
  ⟨ok_mono h.1 hT, fun U hU hne => h.2 U (hU.trans hT) hne⟩

theorem exists_badH (hlab : ∀ a b, y a = y b → lab a.1 = lab b.1) {S : Finset (Fin i)} (h : ¬OkH y S) :
    ∃ Y ⊆ S, ¬OkH y Y ∧ chi lab Y ≤ 1 := by
  by_cases hok : Ok y S
  swap
  · obtain ⟨Y, h1, h2, h3⟩ := exists_bad hlab hok
    exact ⟨Y, h1, fun h' => h2 h'.1, h3⟩
  · obtain ⟨T, hTS, hT, hall⟩ : ∃ T ⊆ S, T.Nonempty ∧ ∀ a : Fin i × Fin 2, a.1 ∈ T → dgr y T a = 2 := by
      by_contra hc
      apply h
      refine ⟨hok, fun T hTS hT => ?_⟩
      by_contra hc'
      push Not at hc'
      exact hc ⟨T, hTS, hT, hc'⟩
    obtain ⟨e, he⟩ := hT
    refine ⟨T.filter fun e' => lab e' = lab e, (filter_subset _ _).trans hTS, fun h' => ?_,
      chi_le_one (b := lab e) fun a ha => (mem_filter.1 ha).2⟩
    obtain ⟨a, ha, h2⟩ := h'.2 _ (Subset.refl _) ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    exact h2 (by rw [dgr_filter hlab T ha2, hall a ha1])

/-- **The moments of a kernel have small cumulants.** -/
theorem weight_exists (hy : ∀ e, y (e, 0) ≠ y (e, 1)) (hlab : ∀ a b, y a = y b → lab a.1 = lab b.1) :
    ∃ f : ℕ → SF (Fin i), (∀ S : Finset (Fin i), S.Nonempty → Ord (chi lab S - 1) fun N => cum (f N) S) ∧
      (∀ᶠ N in atTop, f N ∅ = 1) ∧
      ∀ᶠ N : ℕ in atTop, ∀ φ : γ ↪ Fin N, Mw (φ ∘ y) = scale ((2 * (N : ℝ))⁻¹) (f N) := by
  set a1 : Finset (Fin i) → ℝ := fun S => (1 / 2) * ((ends 1 y S).card : ℝ) with ha1
  set a2 : Finset (Fin i) → ℝ := fun S => (1 / 2) * ((ends 2 y S).card : ℝ) with ha2
  have d1 : Deg lab 1 a1 := (deg_ends hlab 1).const_mul _
  have d2 : Deg lab 1 a2 := (deg_ends hlab 2).const_mul _
  -- the factor `N / (N - k)`
  set F : ℕ → Finset (Fin i) → ℝ := fun N S => 1 + -1 * ((N : ℝ)⁻¹ * (S.card : ℝ)) with hF
  have hFK : Kl lab 0 F := (kl_const 1).add ((kl_const (-1)).mul0 ((deg_card (lab := lab)).kl (δ := 0) ord_inv))
  have hFlog := (hFK.log (Eventually.of_forall fun N => by simp [hF])).2
  set v : ℕ → Finset (Fin i) → ℝ := fun N S =>
    Real.log 2 * (a1 S + a2 S) + logP N S + -1 * Real.log (F N S) with hv
  have hvK : Kl lab 1 v := by
    have h1 : Kl lab 1 fun (_ : ℕ) S => Real.log 2 * (a1 S + a2 S) :=
      (d1.add d2).kl (δ := 1) (g := fun _ => Real.log 2) (ord_const _)
    exact (h1.add kl_logP).add (((kl_const (-1)).mul0 hFlog).mono zero_le_one)
  set u : ℕ → Finset (Fin i) → ℝ := fun N S => Real.exp (v N S) with hu
  have hupos : ∀ᶠ N in atTop, ∀ S, 0 < u N S := Eventually.of_forall fun N S => Real.exp_pos _
  have hulog : Kl lab 1 fun N S => Real.log (u N S) :=
    hvK.congr (Eventually.of_forall fun N S => Real.log_exp _)
  have hu0 : ∀ᶠ N in atTop, u N ∅ = 1 := Eventually.of_forall fun N => by
    simp [hu, hv, ha1, ha2, ends, logP, ind, hF]
  set f : ℕ → SF (Fin i) := fun N S => if ∃ Y ⊆ S, ¬OkH y Y ∧ chi lab Y ≤ 1 then 0 else u N S with hf
  have hok0 : OkH y ∅ := ⟨⟨fun e he => absurd he (notMem_empty e), fun a ha => absurd ha (notMem_empty _)⟩,
    fun T hT hne => absurd (subset_empty.1 hT) hne.ne_empty⟩
  have hbad : ∀ S, (∃ Y ⊆ S, ¬OkH y Y ∧ chi lab Y ≤ 1) ↔ ¬OkH y S := by
    intro S
    constructor
    · rintro ⟨Y, hY, h, _⟩ h'
      exact h (okH_mono h' hY)
    · exact exists_badH hlab
  refine ⟨f, fun S hS => ?_, ?_, ?_⟩
  · exact ord_cum_weight (bad := fun Y => ¬OkH y Y ∧ chi lab Y ≤ 1) hulog hupos hu0 (fun Y h => h.2)
      (fun h => h.1 hok0) (Eventually.of_forall fun N S => by simp only [hf]) S hS
  · filter_upwards [hu0] with N h
    simp only [hf]
    rw [if_neg (by rw [hbad]; exact not_not.2 hok0), h]
  · filter_upwards [eventually_ge_atTop (i + 3)] with N hN φ
    have hx : ∀ e, (φ ∘ y) (e, 0) ≠ (φ ∘ y) (e, 1) := fun e h => hy e (φ.injective h)
    refine SF.ext fun S => ?_
    show Mw (φ ∘ y) S = ((2 * (N : ℝ))⁻¹) ^ S.card * (if ∃ Y ⊆ S, ¬OkH y Y ∧ chi lab Y ≤ 1 then 0 else u N S)
    have hSi : S.card ≤ i := (card_le_univ _).trans_eq (Fintype.card_fin i)
    by_cases hS : OkH y S
    swap
    · rw [if_pos ((hbad S).2 hS), mul_zero]
      unfold Mw
      split_ifs with hd
      · rw [count_not_okH (by omega) hx hd (by rwa [okH_comp φ.injective]), Nat.cast_zero, mul_zero]
      · rfl
    rw [if_neg (by rw [hbad]; exact not_not.2 hS)]
    have hS' : OkH (φ ∘ y) S := (okH_comp φ.injective y S).2 hS
    obtain ⟨p, q, hp, hq, hc⟩ := count_okH (by omega) (by omega) hx hS'
    rw [ends_comp φ.injective] at hp hq
    have e1 : a1 S = p := by simp only [ha1]; rw [hp]; push_cast; ring
    have e2 : a2 S = q := by simp only [ha2]; rw [hq]; push_cast; ring
    have e3 : Real.exp (Real.log 2 * (a1 S + a2 S)) = 2 ^ (p + q) := by
      rw [e1, e2, mul_comm, ← Nat.cast_add, Real.exp_nat_mul, Real.exp_log two_pos]
    obtain ⟨r, hr⟩ : ∃ r, N = r + 1 + S.card := ⟨N - 1 - S.card, by omega⟩
    have hNR : (N : ℝ) = r + 1 + S.card := by rw [hr]; push_cast; ring
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have e4 : F N S = (r + 1) / N := by
      simp only [hF]
      field_simp
      rw [hNR]; ring
    have hFpos : 0 < F N S := by rw [e4]; positivity
    unfold Mw
    rw [if_pos hS'.1.1]
    simp only [hu, hv]
    rw [Real.exp_add, Real.exp_add, e3, exp_logP (by omega) S (by omega), neg_one_mul, Real.exp_neg, Real.exp_log hFpos, e4]
    rw [show N - S.card - 1 = r by omega] at hc
    have hm := hamCount N (by omega)
    set Q := ((hams N).filter fun F => ∀ e ∈ S, F.Adj ((φ ∘ y) (e, 0)) ((φ ∘ y) (e, 1))).card with hQ
    have hc' : (Q : ℝ) = 2 ^ (p + q) * r.factorial / 2 := by
      have : (2 : ℝ) * Q = 2 ^ (p + q) * r.factorial := by exact_mod_cast hc
      linarith
    have hm' : ((hams N).card : ℝ) = (N - 1).factorial / 2 := by
      have : (2 : ℝ) * (hams N).card = (N - 1).factorial := by exact_mod_cast hm
      linarith
    have hf1 : (N.factorial : ℝ) = N * (N - 1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : N ≠ 0)).symm
    have hf2 : ((N - S.card).factorial : ℝ) = (r + 1) * r.factorial := by
      rw [show N - S.card = r + 1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [hc', hm', hf1, hf2]
    have t1 : ((N - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (N - 1).factorial_ne_zero
    have t2 : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    have t3 : ((r : ℝ) + 1) ≠ 0 := by positivity
    rw [inv_pow, mul_pow]
    field_simp

/-! ## The theorems -/

/-- **Section 4, point 1**: the form of the Taylor coefficients, proved. -/
theorem taylorForm : TaylorForm := by
  intro i hi
  have huniv : (univ : Finset (Fin i)).Nonempty := ⟨⟨0, hi⟩, mem_univ _⟩
  have hw : ∀ R : Setoid (Fin i × Fin 2), ∃ f : ℕ → SF (Fin i), (∀ e, qm R (e, 0) ≠ qm R (e, 1)) →
      Ord (chiG (HG R univ) - 1) (fun N => cum (f N) univ) ∧ (∀ᶠ N in atTop, f N ∅ = 1) ∧
      ∀ᶠ N : ℕ in atTop, ∀ φ : Fin (cl R) ↪ Fin N, Mw (φ ∘ qm R) = scale ((2 * (N : ℝ))⁻¹) (f N) := by
    intro R
    by_cases hR : ∀ e, qm R (e, 0) ≠ qm R (e, 1)
    · obtain ⟨f, h1, h2, h3⟩ := weight_exists (lab := OneFactorizations.Cumulants.lab R) hR fun a b h => by
        rw [← lab_eq hR a, ← lab_eq hR b, h]
      refine ⟨f, fun _ => ⟨?_, h2, h3⟩⟩
      have h := h1 univ huniv
      rwa [chi_lab hR] at h
    · exact ⟨fun _ => 0, fun h => absurd h hR⟩
  choose f hf using hw
  refine ⟨fun R n => ((2 * ((2 * n + 1 : ℕ) : ℝ))⁻¹) ^ i * cum (f R (2 * n + 1)) univ / i.factorial, fun R hR => ?_, ?_⟩
  · obtain ⟨C, hC0, hC⟩ := (hf R hR).1.exists_nonneg
    refine ⟨C, hC0, ?_⟩
    have hχ1 : 1 ≤ chiG (HG R univ) := by
      have : Nonempty (HG R univ).ConnectedComponent := ⟨OneFactorizations.Cumulants.lab R ⟨0, hi⟩⟩
      exact Nat.card_pos
    set χ := chiG (HG R univ) with hχ
    filter_upwards [tendsto_odd.eventually hC.bound] with n hn
    set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
    have hN0 : 0 < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n + 1)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2 * N)⁻¹) ^ i)]
    set X := |cum (f R (2 * n + 1)) univ| with hX
    have hX0 : 0 ≤ X := abs_nonneg _
    have h3 : ((2 * N)⁻¹) ^ i * N ^ i ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ (by positivity) ?_
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    have h4 : X * N ^ χ ≤ C * N := by
      have h5 := mul_le_mul_of_nonneg_right hn (pow_nonneg hN0.le χ)
      refine h5.trans_eq ?_
      have e : N ^ χ = N ^ (χ - 1) * N := by rw [← pow_succ, Nat.sub_add_cancel hχ1]
      rw [e, inv_pow]
      have : N ^ (χ - 1) ≠ 0 := pow_ne_zero _ hN0.ne'
      field_simp
    calc ((2 * N)⁻¹) ^ i * X / i.factorial * N ^ (i + χ)
        ≤ ((2 * N)⁻¹) ^ i * X * N ^ (i + χ) := by
          refine mul_le_mul_of_nonneg_right (div_le_self (by positivity) ?_) (by positivity)
          exact_mod_cast Nat.factorial_pos i
      _ = (((2 * N)⁻¹) ^ i * N ^ i) * (X * N ^ χ) := by rw [pow_add]; ring
      _ ≤ 1 * (C * N) := mul_le_mul h3 h4 (by positivity) zero_le_one
      _ = C * N := one_mul _
  · have hall : ∀ᶠ N : ℕ in atTop, ∀ R : Setoid (Fin i × Fin 2), (∀ e, qm R (e, 0) ≠ qm R (e, 1)) →
        f R N ∅ = 1 ∧ ∀ φ : Fin (cl R) ↪ Fin N, Mw (φ ∘ qm R) = scale ((2 * (N : ℝ))⁻¹) (f R N) := by
      rw [eventually_all]
      intro R
      by_cases hR : ∀ e, qm R (e, 0) ≠ qm R (e, 1)
      · filter_upwards [(hf R hR).2.1, (hf R hR).2.2] with N h1 h2 _
        exact ⟨h1, h2⟩
      · exact Eventually.of_forall fun N h => absurd h hR
    filter_upwards [tendsto_odd.eventually hall, eventually_ge_atTop 1] with n hn hn1 j _ _ G _
    have hcard : (hams (2 * n + 1)).card ≠ 0 := (card_pos.2 (hams_nonempty (by omega))).ne'
    rw [taylor_eq2 hcard G (pdens n j) 0 hi, sum_maps_eq, sum_div]
    refine sum_congr rfl fun R _ => ?_
    split_ifs with hR
    swap
    · rw [div_eq_zero_iff]
      left
      refine sum_eq_zero fun φ _ => ?_
      push Not at hR
      obtain ⟨e, he⟩ := hR
      rw [prod_eq_zero (mem_univ e), zero_mul]
      simp [Ymat, he]
    obtain ⟨h1, h2⟩ := hn R hR
    have h3 : ∀ φ : Fin (cl R) ↪ Fin (2 * n + 1), cum (Mw (φ ∘ qm R)) univ =
        ((2 * ((2 * n + 1 : ℕ) : ℝ))⁻¹) ^ i * cum (f R (2 * n + 1)) univ := by
      intro φ
      rw [h2 φ, cum_scale h1 _ huniv, card_univ, Fintype.card_fin]
    simp only [h3, Function.comp_apply]
    rw [← sum_mul]
    ring

end

end HamiltonDecompositions.Taylor
