module

public import DesignCount.Fourier

@[expose] public section

/-!
# The inverse of `Aᵀ A` in the sup norm

For a set `T` of `i ≤ t` points let `s_T u` be the sum of `u` over the `t`-sets above `T`. These
sums satisfy an exact triangular system (`star_gram`). Solving it from `i = 0` to `i = t`
shows that `u` is at most a constant times `n^(t-q)` times the largest entry of `Aᵀ A u`, with a
constant which depends on `t, q` only (`inverse_bound`).
-/

namespace DesignCount

open Finset

noncomputable section

variable {n t q : ℕ}

/-- The sum over the `t`-sets above `T`. -/
def starSum (T : Finset (Fin n)) (u : Blocks t n → ℂ) : ℂ := ∑ a, if T ⊆ a.1 then u a else 0

/-- The product `Aᵀ A u`. -/
def gramApply (q : ℕ) (u : Blocks t n → ℂ) (a : Blocks t n) : ℂ :=
  ∑ B : Blocks q n, if a.1 ⊆ B.1 then lineSum u B else 0

theorem card_subtype_filter {k : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ((univ : Finset (Blocks k n)).filter fun B => P B.1).card =
      ((univ.powersetCard k).filter P).card := by
  refine card_bij (fun B _ => B.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro B hB
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, B.2⟩, (mem_filter.mp hB).2⟩
  · intro B hB
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hB
    exact ⟨⟨B, (mem_powersetCard.mp h₁).2⟩, mem_filter.mpr ⟨mem_univ _, h₂⟩, rfl⟩

/-- The exact triangular system. -/
theorem star_gram (htq : t < q) (hn : 2 * q ≤ n) (T : Finset (Fin n)) (hT : T.card ≤ t)
    (u : Blocks t n → ℂ) :
    starSum T (gramApply q u) = ((q - T.card).choose (t - T.card) : ℂ) *
      ∑ R ∈ T.powerset, ((n - t - T.card).choose (n - q - R.card) : ℂ) * starSum R u := by
  have h₁ : starSum T (gramApply q u) = ∑ B : Blocks q n, if T ⊆ B.1 then
      ((q - T.card).choose (t - T.card) : ℂ) * lineSum u B else 0 := by
    have : starSum T (gramApply q u) = ∑ B : Blocks q n, ∑ a : Blocks t n,
        if T ⊆ a.1 ∧ a.1 ⊆ B.1 then lineSum u B else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : T ⊆ a.1 <;> simp [h, gramApply]
    rw [this]
    refine sum_congr rfl fun B _ => ?_
    rw [← sum_filter, sum_const, card_subtype_filter (fun a => T ⊆ a ∧ a ⊆ B.1), nsmul_eq_mul]
    have he : (univ.powersetCard t).filter (fun a => T ⊆ a ∧ a ⊆ B.1) =
        (B.1.powersetCard t).filter (T ⊆ ·) := by
      ext a; simp [mem_powersetCard]; tauto
    rw [he]
    split_ifs with h
    · rw [card_between h hT, B.2]
    · rw [card_eq_zero.mpr, Nat.cast_zero, zero_mul]
      exact filter_eq_empty_iff.mpr fun a ha hTa => h (hTa.trans (mem_powersetCard.mp ha).1)
  have h₂ : (∑ B : Blocks q n, if T ⊆ B.1 then
      ((q - T.card).choose (t - T.card) : ℂ) * lineSum u B else 0) =
      ((q - T.card).choose (t - T.card) : ℂ) * ∑ a : Blocks t n, u a *
        (((univ.powersetCard q).filter (a.1 ∪ T ⊆ ·)).card : ℂ) := by
    rw [mul_sum]
    simp only [lineSum, mul_sum, ← sum_filter]
    rw [sum_filter]
    have : ∀ B : Blocks q n, (if T ⊆ B.1 then ∑ a ∈ univ.filter (fun a : Blocks t n =>
        a.1 ⊆ B.1), ((q - T.card).choose (t - T.card) : ℂ) * u a else 0) =
        ∑ a : Blocks t n, if a.1 ∪ T ⊆ B.1 then
          ((q - T.card).choose (t - T.card) : ℂ) * u a else 0 := fun B => by
      by_cases h : T ⊆ B.1 <;> simp [h, union_subset_iff, sum_filter]
    rw [sum_congr rfl fun B _ => this B, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter, sum_const, card_subtype_filter (fun B => a.1 ∪ T ⊆ B), nsmul_eq_mul]
    ring
  rw [h₁, h₂]
  congr 1
  simp only [starSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [above_expand a.2 hT htq hn, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun R _ => ?_
  split_ifs <;> simp [mul_comm]

theorem starSum_self (a : Blocks t n) (u : Blocks t n → ℂ) : starSum a.1 u = u a := by
  rw [starSum, sum_eq_single a]
  · simp
  · intro b _ hb
    refine if_neg fun h => hb (Subtype.ext ?_)
    exact (eq_of_subset_of_card_le h (by rw [a.2, b.2])).symm
  · simp

/-- Sizes of the coefficients. -/
theorem coeff_upper {i r : ℕ} (hr : r ≤ i) (hi : i ≤ t) (htq : t < q) (hn : 4 * q ≤ n) :
    (n - t - i).choose (n - q - r) * n ^ (i - r) ≤ n ^ (q - t) := by
  by_cases h : i - r ≤ q - t
  · have hs : (n - t - i).choose (n - q - r) = (n - t - i).choose (q - t - (i - r)) := by
      rw [← Nat.choose_symm (by omega)]
      congr 1
      omega
    rw [hs]
    calc _ ≤ n ^ (q - t - (i - r)) * n ^ (i - r) :=
          Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans
            (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by rw [← pow_add]; congr 1; omega
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    exact Nat.zero_le _

theorem coeff_lower {i : ℕ} (hi : i ≤ t) (htq : t < q) (hn : 4 * q ≤ n) :
    (n : ℝ) ^ (q - t) ≤ 2 ^ (q - t) * (q - t).factorial *
      ((n - t - i).choose (n - q - i) : ℝ) := by
  have hs : (n - t - i).choose (n - q - i) = (n - t - i).choose (q - t) := by
    rw [← Nat.choose_symm (by omega)]
    congr 1
    omega
  rw [hs]
  have h := Nat.pow_le_choose (α := ℝ) (q - t) (n - t - i)
  rw [div_le_iff₀ (by positivity)] at h
  have h₂ : (n : ℝ) ≤ 2 * ((n - t - i + 1 - (q - t) : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - t - i + 1 - (q - t)) := by omega
    exact_mod_cast this
  calc (n : ℝ) ^ (q - t) ≤ (2 * ((n - t - i + 1 - (q - t) : ℕ) : ℝ)) ^ (q - t) := by gcongr
    _ = 2 ^ (q - t) * ((n - t - i + 1 - (q - t) : ℕ) : ℝ) ^ (q - t) := mul_pow _ _ _
    _ ≤ 2 ^ (q - t) * (((n - t - i).choose (q - t) : ℝ) * (q - t).factorial) := by gcongr
    _ = _ := by ring

theorem starSum_bound {T : Finset (Fin n)} (hT : T.card ≤ t) {f : Blocks t n → ℂ} {F : ℝ}
    (hF : 0 ≤ F) (hf : ∀ a, ‖f a‖ ≤ F) : ‖starSum T f‖ ≤ (n : ℝ) ^ (t - T.card) * F := by
  rw [starSum, ← sum_filter]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => hf a).trans ?_)
  rw [sum_const, card_subtype_filter (T ⊆ ·), card_between (subset_univ T) hT, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hF
  have h : (univ : Finset (Fin n)).card = n := by simp
  rw [h]
  have := (Nat.choose_le_pow (n - T.card) (t - T.card)).trans
    (Nat.pow_le_pow_left (Nat.sub_le n T.card) _)
  exact_mod_cast this

/-- The constant of the inverse. -/
def inverseConst (t q i : ℕ) : ℝ :=
  (2 ^ (q - t) * (q - t).factorial * (1 + 2 ^ t)) ^ (i + 1)

theorem star_bound (htq : t < q) (hn : 4 * q ≤ n) (hn0 : 0 < n) {u : Blocks t n → ℂ} {F : ℝ}
    (hF : 0 ≤ F) (hu : ∀ a, ‖gramApply q u a‖ ≤ F) (i : ℕ) :
    ∀ T : Finset (Fin n), T.card = i → i ≤ t →
      ‖starSum T u‖ * (n : ℝ) ^ (q - t) ≤ inverseConst t q i * ((n : ℝ) ^ (t - i) * F) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro T hTi hi
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    set A : ℝ := 2 ^ (q - t) * (q - t).factorial with hA
    have hA1 : 1 ≤ A := by
      have h₁ : (1 : ℝ) ≤ 2 ^ (q - t) := one_le_pow₀ (by norm_num)
      have h₂ : (1 : ℝ) ≤ (q - t).factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
      nlinarith
    set D : ℝ := A * (1 + 2 ^ t) with hD
    have h2t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    have hD1 : 1 ≤ D := by nlinarith
    have hK : ∀ j, inverseConst t q j = D ^ (j + 1) := fun j => rfl
    set X : ℝ := (n : ℝ) ^ (q - t) with hX
    have hXp : 0 < X := pow_pos hnR _
    set Y : ℝ := (n : ℝ) ^ (t - i) * F with hY
    have hYp : 0 ≤ Y := by positivity
    have hT : T.card ≤ t := hTi.trans_le hi
    have key := star_gram htq (by omega) T hT u
    rw [hTi] at key
    set c : ℝ := ((n - t - i).choose (n - q - i) : ℝ) with hc
    have hlow : X ≤ A * c := coeff_lower hi htq hn
    have hsplit : ∑ R ∈ T.powerset, ((n - t - i).choose (n - q - R.card) : ℂ) * starSum R u =
        (c : ℂ) * starSum T u + ∑ R ∈ T.ssubsets,
          ((n - t - i).choose (n - q - R.card) : ℂ) * starSum R u := by
      rw [← insert_erase (mem_powerset_self T), sum_insert (notMem_erase _ _), hTi]
      rw [hc]
      push_cast
      rfl
    have hb : (1 : ℝ) ≤ ((q - i).choose (t - i) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hleft : ‖∑ R ∈ T.powerset, ((n - t - i).choose (n - q - R.card) : ℂ) *
        starSum R u‖ ≤ Y := by
      have h₁ := starSum_bound hT hF hu
      rw [key, norm_mul, Complex.norm_natCast, hTi] at h₁
      exact (le_mul_of_one_le_left (norm_nonneg _) hb).trans h₁
    have hterm : ∀ R ∈ T.ssubsets, ‖((n - t - i).choose (n - q - R.card) : ℂ) *
        starSum R u‖ ≤ D ^ i * Y := by
      intro R hR
      have hRT := card_lt_card (mem_ssubsets.mp hR)
      rw [hTi] at hRT
      have h₁ := ih R.card hRT R rfl (by omega)
      rw [hK] at h₁
      have h₂ : ((n - t - i).choose (n - q - R.card) : ℝ) * (n : ℝ) ^ (i - R.card) ≤ X := by
        rw [hX]
        exact_mod_cast coeff_upper hRT.le hi htq hn
      have h₃ : (n : ℝ) ^ (t - R.card) = (n : ℝ) ^ (i - R.card) * (n : ℝ) ^ (t - i) := by
        rw [← pow_add]; congr 1; omega
      have h₄ : D ^ (R.card + 1) ≤ D ^ i := pow_le_pow_right₀ hD1 hRT
      rw [norm_mul, Complex.norm_natCast]
      refine le_of_mul_le_mul_right ?_ hXp
      calc ((n - t - i).choose (n - q - R.card) : ℝ) * ‖starSum R u‖ * X
          ≤ ((n - t - i).choose (n - q - R.card) : ℝ) *
              (D ^ (R.card + 1) * ((n : ℝ) ^ (t - R.card) * F)) := by
            rw [mul_assoc]; gcongr
        _ = D ^ (R.card + 1) * (((n - t - i).choose (n - q - R.card) : ℝ) *
              (n : ℝ) ^ (i - R.card)) * Y := by rw [h₃, hY]; ring
        _ ≤ D ^ i * X * Y := by gcongr
        _ = D ^ i * Y * X := by ring
    have hrest : ‖∑ R ∈ T.ssubsets, ((n - t - i).choose (n - q - R.card) : ℂ) *
        starSum R u‖ ≤ 2 ^ t * (D ^ i * Y) := by
      refine (norm_sum_le_of_le _ hterm).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h₁ : T.ssubsets.card ≤ 2 ^ t := (card_le_card (erase_subset _ _)).trans
        (by rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hT)
      exact_mod_cast h₁
    have hmain : c * ‖starSum T u‖ ≤ (1 + 2 ^ t) * (D ^ i * Y) := by
      have h₁ : ‖(c : ℂ) * starSum T u‖ ≤ Y + 2 ^ t * (D ^ i * Y) := by
        rw [eq_sub_of_add_eq hsplit.symm]
        exact (norm_sub_le _ _).trans (add_le_add hleft hrest)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h₁
      have h₂ : Y ≤ D ^ i * Y := le_mul_of_one_le_left hYp (one_le_pow₀ hD1)
      linarith
    calc ‖starSum T u‖ * X ≤ ‖starSum T u‖ * (A * c) := by gcongr
      _ = A * (c * ‖starSum T u‖) := by ring
      _ ≤ A * ((1 + 2 ^ t) * (D ^ i * Y)) := by gcongr
      _ = _ := by rw [hK, hD]; ring

/-- **The inverse is bounded in the sup norm.** -/
theorem inverse_bound (htq : t < q) (hn : 4 * q ≤ n) {u : Blocks t n → ℂ} {F : ℝ}
    (hF : 0 ≤ F) (hu : ∀ a, ‖gramApply q u a‖ ≤ F) (a : Blocks t n) :
    ‖u a‖ * (n : ℝ) ^ (q - t) ≤ inverseConst t q t * F := by
  have h := star_bound htq hn (by omega) hF hu t a.1 a.2 le_rfl
  rwa [starSum_self, Nat.sub_self, pow_zero, one_mul] at h

/-- In particular `Aᵀ A` is injective. -/
theorem gram_injective (htq : t < q) (hn : 4 * q ≤ n) {u : Blocks t n → ℂ}
    (hu : ∀ a, gramApply q u a = 0) : u = 0 := by
  funext a
  have h := inverse_bound htq hn le_rfl (fun a => by rw [hu a, norm_zero]) a
  rw [mul_zero] at h
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (q - t) := pow_pos (by exact_mod_cast (by omega : 0 < n)) _
  have h₁ : ‖u a‖ ≤ 0 := nonpos_of_mul_nonpos_left h hn0
  exact norm_le_zero_iff.mp h₁

end

end DesignCount
