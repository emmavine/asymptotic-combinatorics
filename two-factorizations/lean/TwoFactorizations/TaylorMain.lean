module

public import TwoFactorizations.TaylorClass
public import TwoFactorizations.TaylorSlow
public import TwoFactorizations.TaylorStat
public import TwoFactorizations.TemplatesReduction

/-!
# The form of the Taylor coefficients of `log W_G`, and the step `Templates`

`weight_exists`: up to the factor `(2N)^{-|S|}`, the moments attached to a kernel are a set function with small
cumulants. Hence `taylorForm : TaylorForm` and `templates : Templates`.
-/

@[expose] public section

namespace TwoFactorizations.Taylor

open Finset Filter Asymptotics
open OneFactorizations (regs Ymat)
open OneFactorizations.Cumulants
open OneFactorizations.Cumulants.SF
open TwoFactorizations.TFC
open scoped Classical

noncomputable section

variable {i : ℕ} {γ β : Type*} {y : Fin i × Fin 2 → γ} {lab : Fin i → β}

/-! ## The statistics have degree one -/

/-- The indicator of an edge. -/
def ind (e : Fin i) (S : Finset (Fin i)) : ℝ := if e ∈ S then 1 else 0

lemma deg_ind (e : Fin i) : Deg lab 1 (ind e) := by
  refine deg_local (lab e) fun S => ?_
  unfold ind
  simp only [mem_filter, and_true]

lemma dgr_filter (hlab : ∀ a b, y a = y b → lab a.1 = lab b.1) (S : Finset (Fin i)) {b : β} {c : Fin i × Fin 2}
    (hc : lab c.1 = b) : dgr y (S.filter fun e => lab e = b) c = dgr y S c := by
  unfold dgr
  refine congrArg card (filter_congr fun d _ => ?_)
  rw [mem_filter]
  constructor
  · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨h, (hlab d c h').trans hc⟩, h'⟩

lemma deg_ends (hlab : ∀ a b, y a = y b → lab a.1 = lab b.1) (m : ℕ) :
    Deg lab 1 fun S => ((ends m y S).card : ℝ) := by
  have h : Deg lab 1 fun S => ∑ a : Fin i × Fin 2,
      if a.1 ∈ S ∧ dgr y S a = 1 ∧ dgr y S (oth a) = m then (1 : ℝ) else 0 := by
    refine Deg.sum fun a _ => deg_local (lab a.1) fun S => ?_
    have h1 := dgr_filter hlab S (c := a) rfl
    have h2 := dgr_filter hlab S (c := oth a) (b := lab a.1) rfl
    simp only [h1, h2, mem_filter, and_true]
  have e : ∀ S, ((ends m y S).card : ℝ) = ∑ a : Fin i × Fin 2,
      if a.1 ∈ S ∧ dgr y S a = 1 ∧ dgr y S (oth a) = m then (1 : ℝ) else 0 := fun S => by
    rw [sum_boole]; rfl
  simp only [e]
  exact h

lemma deg_card : Deg lab 1 fun S : Finset (Fin i) => (S.card : ℝ) := by
  have h : Deg lab 1 fun S : Finset (Fin i) => ∑ e, ind e S := Deg.sum fun e _ => deg_ind e
  have e : ∀ S : Finset (Fin i), (S.card : ℝ) = ∑ e, ind e S := fun S => by
    unfold ind; rw [sum_boole]; simp
  simp only [e]
  exact h

/-- The rank of `e` in `S`. -/
def rk (e : Fin i) (S : Finset (Fin i)) : ℝ := ((S.filter fun e' => e' < e).card : ℝ)

lemma deg_rk (e : Fin i) : Deg lab 1 (rk e) := by
  have h : Deg lab 1 fun S : Finset (Fin i) => ∑ e' ∈ univ.filter (fun e' => e' < e), ind e' S :=
    Deg.sum fun e' _ => deg_ind e'
  have he : ∀ S : Finset (Fin i), rk e S = ∑ e' ∈ univ.filter (fun e' => e' < e), ind e' S := fun S => by
    unfold ind rk
    rw [sum_boole, filter_filter]
    refine congrArg _ (congrArg card (ext fun a => ?_))
    simp [and_comm]
  have : rk e = fun S : Finset (Fin i) => ∑ e' ∈ univ.filter (fun e' => e' < e), ind e' S := funext he
  rw [this]
  exact h

/-! ## The prefactor `N^k (N-k)! / N!` -/

/-- Its logarithm. -/
def logP (N : ℕ) (S : Finset (Fin i)) : ℝ := ∑ e, ind e S * (-1 * Real.log (1 + -1 * ((N : ℝ)⁻¹ * rk e S)))

lemma kl_logP : Kl lab 1 (logP (i := i)) := by
  have h : Kl lab 1 fun N S => ∑ e, ind e S * (-1 * Real.log (1 + -1 * ((N : ℝ)⁻¹ * rk (i := i) e S))) := by
    refine Kl.sum fun e _ => ?_
    have h1 : Kl lab 0 fun N S => 1 + -1 * ((N : ℝ)⁻¹ * rk (i := i) e S) :=
      (kl_const 1).add ((kl_const (-1)).mul0 ((deg_rk e).kl (δ := 0) ord_inv))
    have h2 := (h1.log (Eventually.of_forall fun N => by simp [rk])).2
    have h3 : Kl lab 1 fun (_ : ℕ) S => ind (i := i) e S := by
      have := (deg_ind (lab := lab) e).kl (δ := 1) (g := fun _ => 1) (ord_const 1)
      simpa using this
    have h4 := h3.mul ((kl_const (-1)).mul0 h2)
    rwa [Nat.add_zero] at h4
  exact h

lemma exp_logP {N : ℕ} (hN : 0 < N) (S : Finset (Fin i)) (hS : S.card ≤ N) :
    Real.exp (logP N S) = (N : ℝ) ^ S.card * ((N - S.card).factorial : ℝ) / N.factorial := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e0 : ∀ S : Finset (Fin i), logP N S = ∑ e ∈ S, -1 * Real.log (1 + -1 * ((N : ℝ)⁻¹ * rk e S)) := by
    intro S
    unfold logP ind
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  induction S using Finset.induction_on_max with
  | empty =>
    have : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    simp [e0, this]
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h => lt_irrefl _ (hm m h)
    rw [card_insert_of_notMem hmS] at hS ⊢
    have h1 : logP N (insert m S) = logP N S + -1 * Real.log (1 + -1 * ((N : ℝ)⁻¹ * S.card)) := by
      rw [e0, e0, sum_insert hmS, add_comm]
      have r1 : rk m (insert m S) = S.card := by
        unfold rk
        rw [filter_insert, if_neg (lt_irrefl m), filter_true_of_mem hm]
      have r2 : ∀ e ∈ S, rk e (insert m S) = rk e S := by
        intro e he
        unfold rk
        rw [filter_insert, if_neg (not_lt.2 (hm e he).le)]
      rw [r1, sum_congr rfl fun e he => by rw [r2 e he]]
    obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 + S.card := ⟨N - 1 - S.card, by omega⟩
    set N := r + 1 + S.card with hNd
    have h2 : (1 : ℝ) + -1 * ((N : ℝ)⁻¹ * S.card) = (r + 1) / N := by
      have : (N : ℝ) = r + 1 + S.card := by rw [hNd]; push_cast; ring
      field_simp
      rw [this]; ring
    have h3 : (0 : ℝ) < (r + 1) / N := by positivity
    rw [h1, Real.exp_add, ih (by omega), h2, neg_one_mul, Real.exp_neg, Real.exp_log h3,
      show N - S.card = r + 1 by omega, show N - (S.card + 1) = r by omega, Nat.factorial_succ, pow_succ]
    have : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    push_cast
    field_simp

/-! ## Forbidden sets -/

lemma ok_mono {S T : Finset (Fin i)} (h : Ok y S) (hT : T ⊆ S) : Ok y T := by
  refine ⟨fun e he e' he' => h.1 e (hT he) e' (hT he'), fun a ha => le_trans ?_ (h.2 a (hT ha))⟩
  refine card_le_card fun b hb => ?_
  obtain ⟨h1, h2⟩ := (mem_filter.1 hb).2
  exact mem_filter.2 ⟨mem_univ _, hT h1, h2⟩

lemma chi_le_one {S : Finset (Fin i)} {b : β} (h : ∀ e ∈ S, lab e = b) : chi lab S ≤ 1 := by
  have : S.image lab ⊆ {b} := fun x hx => by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    rw [mem_singleton]; exact h e he
  exact (card_le_card this).trans_eq (card_singleton b)

lemma exists_bad (hlab : ∀ a b, y a = y b → lab a.1 = lab b.1) {S : Finset (Fin i)} (h : ¬Ok y S) :
    ∃ Y ⊆ S, ¬Ok y Y ∧ chi lab Y ≤ 1 := by
  by_cases hd : Dis y S
  · obtain ⟨a, ha, h2⟩ : ∃ a : Fin i × Fin 2, a.1 ∈ S ∧ 2 < dgr y S a := by
      by_contra hc; push Not at hc; exact h ⟨hd, hc⟩
    refine ⟨S.filter fun e => lab e = lab a.1, filter_subset _ _, fun h' => ?_,
      chi_le_one (b := lab a.1) fun e he => (mem_filter.1 he).2⟩
    have := h'.2 a (mem_filter.2 ⟨ha, rfl⟩)
    rw [dgr_filter hlab S rfl] at this
    omega
  · unfold Dis at hd
    push Not at hd
    obtain ⟨e, he, e', he', h1, h2⟩ := hd
    refine ⟨{e, e'}, ?_, fun h' => h2 (h'.1 e (by simp) e' (by simp) h1), chi_le_one (b := lab e) fun a ha => ?_⟩
    · intro a ha
      rw [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    · rw [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · rfl
      · rcases Sym2.eq_iff.1 h1 with ⟨h3, _⟩ | ⟨h3, _⟩
        · exact (hlab _ _ h3).symm
        · exact (hlab _ _ h3).symm

lemma card_regs (N : ℕ) : (regs N 2).card = tc N := by
  rw [regs_eq_Tg]
  exact card_Tg N _ (by rw [card_univ, Fintype.card_fin])

/-! ## The weight -/

/-- **The moments of a kernel have small cumulants.** -/
theorem weight_exists (hy : ∀ e, y (e, 0) ≠ y (e, 1)) (hlab : ∀ a b, y a = y b → lab a.1 = lab b.1) :
    ∃ f : ℕ → SF (Fin i), (∀ S : Finset (Fin i), S.Nonempty → Ord (chi lab S - 1) fun N => cum (f N) S) ∧
      (∀ᶠ N in atTop, f N ∅ = 1) ∧
      ∀ᶠ N : ℕ in atTop, ∀ φ : γ ↪ Fin N, Mw (φ ∘ y) = scale ((2 * (N : ℝ))⁻¹) (f N) := by
  obtain ⟨D, hD, hDe⟩ := expand_Hn
  set K := 2 * i with hK
  set a1 : Finset (Fin i) → ℝ := fun S => (1 / 2) * ((ends 1 y S).card : ℝ) with ha1
  set a2 : Finset (Fin i) → ℝ := fun S => (1 / 2) * ((ends 2 y S).card : ℝ) with ha2
  have d1 : Deg lab 1 a1 := (deg_ends hlab 1).const_mul _
  have d2 : Deg lab 1 a2 := (deg_ends hlab 2).const_mul _
  set Hs : ℕ → Finset (Fin i) → ℝ := fun N S => ∑ m₂ ∈ range (K + 1), ∑ m₁ ∈ range (K + 1), ∑ m₀ ∈ range (K + 1),
    D m₂ m₁ m₀ N * (ch (a2 S) m₂ * ch (a1 S) m₁ * ch (S.card : ℝ) m₀) with hHs
  have hHK : Kl lab 0 Hs := by
    refine Kl.sum fun m₂ _ => Kl.sum fun m₁ _ => Kl.sum fun m₀ _ => ?_
    exact (((d2.ch m₂).mul (d1.ch m₁)).mul (deg_card.ch m₀)).kl (δ := 0) (hD m₂ m₁ m₀)
  -- the value on the good sets
  have hval : ∀ N S p q, (ends 1 y S).card = 2 * p → (ends 2 y S).card = 2 * q → Hs N S = Hn N p q S.card := by
    intro N S p q hp hq
    have e1 : a1 S = p := by simp only [ha1]; rw [hp]; push_cast; ring
    have e2 : a2 S = q := by simp only [ha2]; rw [hq]; push_cast; ring
    have b0 : ∀ m, (ends m y S).card ≤ 2 * i := fun m =>
      (card_le_univ _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])
    have b1 := b0 1
    have b2 := b0 2
    have b3 : S.card ≤ i := (card_le_univ _).trans_eq (Fintype.card_fin i)
    rw [hDe N K p q S.card (by omega) (by omega) (by omega)]
    simp only [hHs, e1, e2, ch_nat]
  have hH0 : ∀ᶠ N in atTop, Hs N ∅ = 1 := by
    filter_upwards [Hn_zero 0, eventually_ge_atTop 3] with N h1 hN
    have h2 : ∀ m, (ends m y ∅).card = 2 * 0 := fun m => by simp [ends]
    rw [hval N ∅ 0 0 (h2 1) (h2 2), card_empty, ← h1]
    unfold Ub
    rw [Nat.sub_zero, div_self (bb_pos hN).ne']
  obtain ⟨hHpos, hHlog⟩ := hHK.log hH0
  set u : ℕ → Finset (Fin i) → ℝ := fun N S =>
    Real.exp (Real.log 2 * (a1 S + a2 S)) * Real.exp (logP N S) * Hs N S with hu
  have hupos : ∀ᶠ N in atTop, ∀ S, 0 < u N S := by
    filter_upwards [hHpos] with N h S
    exact mul_pos (by positivity) (h S)
  have hulog : Kl lab 1 fun N S => Real.log (u N S) := by
    have h1 : Kl lab 1 fun (_ : ℕ) S => Real.log 2 * (a1 S + a2 S) :=
      (d1.add d2).kl (δ := 1) (g := fun _ => Real.log 2) (ord_const _)
    refine ((h1.add kl_logP).add (hHlog.mono zero_le_one)).congr ?_
    filter_upwards [hHpos] with N h S
    simp only [hu]
    rw [Real.log_mul (by positivity) (h S).ne', Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
  have hu0 : ∀ᶠ N in atTop, u N ∅ = 1 := by
    filter_upwards [hH0] with N h
    simp only [hu]
    rw [h]
    simp [ha1, ha2, ends, logP, ind]
  set f : ℕ → SF (Fin i) := fun N S => if ∃ Y ⊆ S, ¬Ok y Y ∧ chi lab Y ≤ 1 then 0 else u N S with hf
  have hok0 : Ok y ∅ := ⟨fun e he => absurd he (notMem_empty e), fun a ha => absurd ha (notMem_empty _)⟩
  have hbad : ∀ S, (∃ Y ⊆ S, ¬Ok y Y ∧ chi lab Y ≤ 1) ↔ ¬Ok y S := by
    intro S
    constructor
    · rintro ⟨Y, hY, h, _⟩ h'
      exact h (ok_mono h' hY)
    · exact exists_bad hlab
  refine ⟨f, fun S hS => ?_, ?_, ?_⟩
  · exact ord_cum_weight (bad := fun Y => ¬Ok y Y ∧ chi lab Y ≤ 1) hulog hupos hu0 (fun Y h => h.2)
      (fun h => h.1 hok0) (Eventually.of_forall fun N S => by simp only [hf]) S hS
  · filter_upwards [hu0] with N h
    simp only [hf]
    rw [if_neg (by rw [hbad]; exact not_not.2 hok0), h]
  · filter_upwards [eventually_ge_atTop (i + 3)] with N hN φ
    have hx : ∀ e, (φ ∘ y) (e, 0) ≠ (φ ∘ y) (e, 1) := fun e h => hy e (φ.injective h)
    refine SF.ext fun S => ?_
    show Mw (φ ∘ y) S = ((2 * (N : ℝ))⁻¹) ^ S.card * (if ∃ Y ⊆ S, ¬Ok y Y ∧ chi lab Y ≤ 1 then 0 else u N S)
    by_cases hS : Ok y S
    swap
    · rw [if_pos ((hbad S).2 hS), mul_zero]
      unfold Mw
      split_ifs with hd
      · rw [count_not_ok hx hd (by rwa [ok_comp φ.injective]), Nat.cast_zero, mul_zero]
      · rfl
    rw [if_neg (by rw [hbad]; exact not_not.2 hS)]
    have hS' : Ok (φ ∘ y) S := (ok_comp φ.injective y S).2 hS
    obtain ⟨p, q, hp, hq, hc⟩ := count_ok hx hS'
    rw [ends_comp φ.injective] at hp hq
    have hSi : S.card ≤ i := (card_le_univ _).trans_eq (Fintype.card_fin i)
    have e1 : a1 S = p := by simp only [ha1]; rw [hp]; push_cast; ring
    have e2 : a2 S = q := by simp only [ha2]; rw [hq]; push_cast; ring
    have e3 : Real.exp (Real.log 2 * (a1 S + a2 S)) = 2 ^ (p + q) := by
      rw [e1, e2, mul_comm, ← Nat.cast_add, Real.exp_nat_mul, Real.exp_log two_pos]
    unfold Mw
    rw [if_pos hS'.1, hc, card_regs]
    simp only [hu]
    rw [e3, exp_logP (by omega) S (by omega), hval N S p q hp hq]
    unfold Hn
    have t0 := (tc_pos (by omega : 3 ≤ N)).ne'
    have t1 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    have t2 : ((N - S.card).factorial : ℝ) ≠ 0 := by exact_mod_cast (N - S.card).factorial_ne_zero
    have t3 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [inv_pow, mul_pow]
    field_simp

/-! ## The theorems -/

lemma tendsto_odd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id

/-- **The form of the Taylor coefficients of `log W_G`.** -/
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
    have hcard : (regs (2 * n + 1) 2).card ≠ 0 := by
      rw [card_regs]
      have := tc_pos (by omega : 3 ≤ 2 * n + 1)
      intro h; rw [h] at this; simp at this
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

/-- **The step `Templates`.** -/
theorem templates : Templates := templates_of_coeffs taylorForm

end

end TwoFactorizations.Taylor
