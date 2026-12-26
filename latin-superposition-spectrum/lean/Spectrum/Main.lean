module

public import Spectrum.Steps

/-!
# The theorems from the steps: Theorem A and its corollaries
-/

@[expose] public section

namespace Spectrum

open Finset Filter

structure Results : Prop where
  sharp : TheoremSharp
  small : SmallExcess
  am : AsratianMirumian
  amplify : StepAmplify
  repair : Repair
  few : FewTransversals
  assembly : StepAssembly

theorem chi_of (R : Results) : TheoremChi := R.assembly (R.amplify R.am R.small) R.repair

/-! ## From factorizations to squares -/

variable {n : ℕ}

theorem exists_square {J : Fin n → Fin n → Fin n} (hJ : IsLatin J) : ∃ F, Square J F := by
  have bij : ∀ x, Function.Bijective (J x) := fun x => Finite.injective_iff_bijective.1 (hJ.1 x)
  set g : Fin n → Fin n → Fin n := fun a x => (Equiv.ofBijective (J x) (bij x)).symm a with hg
  have cell : ∀ a x, J x (g a x) = a := fun a x => (Equiv.ofBijective (J x) (bij x)).apply_symm_apply a
  have inj : ∀ a, Function.Injective (g a) := by
    intro a x x' h
    have h1 := cell a x
    have h2 := cell a x'
    rw [← h] at h2
    exact hJ.2 _ (h1.trans h2.symm)
  exact ⟨fun a => Equiv.ofBijective (g a) (Finite.injective_iff_bijective.1 (inj a)), hJ, cell⟩

/-- The factorization of the symbols of a square has each cell once. -/
theorem mult_square {J : Fin n → Fin n → Fin n} {F : Fin n → Equiv.Perm (Fin n)} (S : Square J F) (x y : Fin n) :
    mult F x y = 1 := by
  unfold mult
  rw [card_eq_one]
  refine ⟨J x y, ?_⟩
  ext c
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    rw [← h, S.cell]
  · rintro rfl
    refine ⟨mem_univ _, S.latin.1 x ?_⟩
    rw [S.cell]

/-- A factorization of all cells with excess `e` is a square with `n + e` pairs. -/
theorem value_of_mult {J : Fin n → Fin n → Fin n} (n0 : 0 < n) (G : Fin n → Equiv.Perm (Fin n))
    (h : ∀ x y, mult G x y = 1) : Value J (n + exc J G) := by
  have one : ∀ x y, ∃ c, G c x = y ∧ ∀ c', G c' x = y → c' = c := by
    intro x y
    obtain ⟨c, hc⟩ := card_eq_one.1 (h x y)
    have m : c ∈ univ.filter fun c => G c x = y := hc ▸ mem_singleton_self c
    refine ⟨c, (mem_filter.1 m).2, fun c' h' => ?_⟩
    exact mem_singleton.1 (hc ▸ mem_filter.2 ⟨mem_univ _, h'⟩)
  choose K hK uniq using one
  have KG : ∀ c x, K x (G c x) = c := fun c x => (uniq x (G c x) c rfl).symm
  refine ⟨K, ⟨fun x y y' e => ?_, fun y x x' e => ?_⟩, ?_⟩
  · rw [← hK x y, ← hK x y', e]
  · change K x y = K x' y at e
    have a := hK x y
    have b := hK x' y
    rw [← e] at b
    exact (G (K x y)).injective (a.trans b.symm)
  have pos : ∀ c, 1 ≤ nsym J (G c) := fun c => by
    have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
    exact card_pos.2 (univ_nonempty.image _)
  have sum : ∑ c, nsym J (G c) = n + exc J G := by
    have e : ∀ c, nsym J (G c) = (nsym J (G c) - 1) + 1 := fun c => by have := pos c; omega
    conv_lhs => rw [sum_congr rfl fun c _ => e c]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm]
    rfl
  rw [← sum]
  unfold pairs
  have img : (univ.image fun p : Fin n × Fin n => (J p.1 p.2, K p.1 p.2)) =
      univ.biUnion fun c => (univ.image fun x => J x (G c x)).image fun a => (a, c) := by
    ext ⟨a, c⟩
    simp only [mem_image, mem_univ, true_and, mem_biUnion, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨x, y, e1, e2⟩
      refine ⟨c, a, ⟨x, ?_⟩, rfl, rfl⟩
      rw [← e2, hK x y, e1]
    · rintro ⟨c', a', ⟨x, e⟩, rfl, rfl⟩
      exact ⟨x, G c' x, e, KG c' x⟩
  rw [img, card_biUnion]
  · refine sum_congr rfl fun c _ => ?_
    unfold nsym
    rw [card_image_of_injective]
    exact fun a b h => (Prod.mk.inj h).1
  · intro c _ c' _ ne
    refine disjoint_left.2 fun p hp hp' => ne ?_
    obtain ⟨_, -, rfl⟩ := mem_image.1 hp
    obtain ⟨_, -, e⟩ := mem_image.1 hp'
    exact (Prod.mk.inj e).2.symm

theorem value_of_realises {J : Fin n → Fin n → Fin n} {F : Fin n → Equiv.Perm (Fin n)} (S : Square J F) (n0 : 0 < n)
    {T : Finset (Fin n)} {e : ℕ} (h : Realises J F T e) : Value J (n + e) := by
  obtain ⟨G, -, m, rfl⟩ := h
  exact value_of_mult n0 G fun x y => (m x y).trans (mult_square S x y)

/-- The values `n` and `n + 6`. -/
theorem values_six (R : Results) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : Fin n → Fin n → Fin n, IsLatin J →
    Value J n ∧ Value J (n + 6) := by
  obtain ⟨n₀, h⟩ := R.amplify R.am R.small
  refine ⟨max n₀ 1, fun n hn J hJ => ?_⟩
  have n0 : 0 < n := le_trans (le_max_right _ _) hn
  obtain ⟨F, S⟩ := exists_square hJ
  obtain ⟨T, -, six, -⟩ := h n (le_trans (le_max_left _ _) hn) J F S
  refine ⟨?_, value_of_realises S n0 six⟩
  have z : exc J F = 0 := by
    refine sum_eq_zero fun c _ => ?_
    have : nsym J (F c) ≤ 1 := by
      unfold nsym
      refine card_le_one.2 fun a ha b hb => ?_
      obtain ⟨x, -, rfl⟩ := mem_image.1 ha
      obtain ⟨x', -, rfl⟩ := mem_image.1 hb
      rw [S.cell, S.cell]
    omega
  have h0 := value_of_mult (J := J) n0 F (mult_square S)
  rwa [z, Nat.add_zero] at h0

/-! ## The corollaries of Theorem A -/

/-- Theorem A with a bound of the number of partial transversals for all squares. -/
theorem general_of (R : Results) : ∃ C : ℝ, ∀ e : ℝ, Transversals e → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ J : Fin n → Fin n → Fin n, IsLatin J → ∀ r : ℕ, n + 8 ≤ r →
      (r : ℝ) ≤ (n : ℝ) ^ 2 - C * n * ((n : ℝ) ^ e + Real.sqrt (n * Real.log n)) → Value J r := by
  obtain ⟨C, n₀, h⟩ := chi_of R
  refine ⟨max C 0, fun e te => ?_⟩
  obtain ⟨n₁, t⟩ := te
  refine ⟨max n₀ n₁, fun n hn J hJ r r8 rr => ?_⟩
  refine h n (le_trans (le_max_left _ _) hn) J hJ _ (t n (le_trans (le_max_right _ _) hn) J hJ) r r8 (rr.trans ?_)
  refine sub_le_sub_left ?_ _
  have s := Real.sqrt_nonneg (n * Real.log n)
  have f : ((⌊(n : ℝ) ^ e⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ e := Nat.floor_le (by positivity)
  refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) (by linarith) (by positivity)
    (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _))

/-- `n ^ e + √(n log n)` is at most `2 n ^ e` if `e ≥ 3/5`, and the constant is absorbed by `n ^ (e' - e)`. -/
theorem absorb (C e e' : ℝ) (e0 : 3 / 5 ≤ e) (ee : e < e') : ∀ᶠ n : ℕ in atTop,
    C * n * ((n : ℝ) ^ e + Real.sqrt (n * Real.log n)) ≤ (n : ℝ) ^ (1 + e') := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have big : ∀ᶠ n : ℕ in atTop, 2 * |C| ≤ (n : ℝ) ^ (e' - e) :=
    ((tendsto_rpow_atTop (show 0 < e' - e by linarith)).comp cast).eventually_ge_atTop _
  have lg : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).def one_pos
    filter_upwards [cast.eventually h] with n hn
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul] at hn
    exact hn
  filter_upwards [big, lg, eventually_ge_atTop 1] with n h1 h2 h3
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have n0 : (0 : ℝ) < n := by linarith
  have l0 : 0 ≤ Real.log n := Real.log_nonneg n1
  have s : Real.sqrt (n * Real.log n) ≤ (n : ℝ) ^ e := by
    have a : (n : ℝ) * Real.log n ≤ (n : ℝ) ^ (6 / 5 : ℝ) := by
      have q : (n : ℝ) ^ (6 / 5 : ℝ) = n * (n : ℝ) ^ (1 / 5 : ℝ) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add n0]; norm_num
      rw [q]
      exact mul_le_mul_of_nonneg_left h2 n0.le
    refine (Real.sqrt_le_sqrt a).trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul n0.le]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  have p : 0 ≤ (n : ℝ) ^ e := by positivity
  have q : C * n * ((n : ℝ) ^ e + Real.sqrt (n * Real.log n)) ≤ |C| * n * (2 * (n : ℝ) ^ e) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) n0.le) (by linarith) ?_ (by positivity)
    have := Real.sqrt_nonneg (n * Real.log n)
    linarith
  refine q.trans ?_
  have e1 : (n : ℝ) ^ (1 + e') = n * (n : ℝ) ^ e * (n : ℝ) ^ (e' - e) := by
    have a : 1 + e' = 1 + e + (e' - e) := by ring
    rw [a, Real.rpow_add n0 (1 + e), Real.rpow_add n0 1, Real.rpow_one]
  rw [e1]
  have h := mul_le_mul_of_nonneg_left h1 (mul_nonneg n0.le p)
  have e2 : |C| * n * (2 * (n : ℝ) ^ e) = n * (n : ℝ) ^ e * (2 * |C|) := by ring
  rw [e2]
  exact h

theorem weakTransversals_of (R : Results) : WeakTransversals := by
  obtain ⟨n₀, h⟩ := R.few
  refine ⟨max n₀ 1, fun n hn J hJ => ?_⟩
  obtain ⟨col, hc⟩ := h n (le_trans (le_max_left _ _) hn) J hJ
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
  have le : n + ⌊(n : ℝ) ^ (1 - 15 / 10 ^ 7 : ℝ)⌋₊ ≤ n + ⌊(n : ℝ) ^ (1 - 1 / 10 ^ 6 : ℝ)⌋₊ :=
    Nat.add_le_add_left (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num))) _
  exact ⟨fun p => Fin.castLE le (col p), fun p q ne e => hc p q ne (Fin.castLE_injective le e)⟩

theorem weak_of (R : Results) : TheoremWeak := by
  obtain ⟨C, h⟩ := general_of R
  obtain ⟨n₀, h⟩ := h _ R.few
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (absorb C (1 - 15 / 10 ^ 7) (1 - 1 / 10 ^ 6) (by norm_num) (by norm_num))
  obtain ⟨n₂, h2⟩ := values_six R
  refine ⟨max (max n₀ n₁) n₂, fun n hn J hJ => ?_⟩
  obtain ⟨a, b⟩ := h2 n (le_trans (le_max_right _ _) hn) J hJ
  refine ⟨a, b, fun r r8 rr => h n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) J hJ r r8
    (rr.trans (sub_le_sub_left ?_ _))⟩
  have e : (2 - 1 / 10 ^ 6 : ℝ) = 1 + (1 - 1 / 10 ^ 6) := by ring
  rw [e]
  exact h1 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)

theorem strong_of (R : Results) : TheoremStrong := by
  intro kk γ γ0 γ1
  obtain ⟨C, h⟩ := general_of R
  obtain ⟨n₀, h⟩ := h _ (kk ((γ + 1 / 96) / 2) (by linarith) (by linarith))
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (absorb C (2 / 3 - (γ + 1 / 96) / 2) (2 / 3 - γ) (by linarith) (by linarith))
  refine ⟨max n₀ n₁, fun n hn J hJ r r8 rr => ?_⟩
  refine h n (le_trans (le_max_left _ _) hn) J hJ r r8 (rr.trans (sub_le_sub_left ?_ _))
  have e : (5 / 3 - γ : ℝ) = 1 + (2 / 3 - γ) := by ring
  rw [e]
  exact h1 n (le_trans (le_max_right _ _) hn)

end Spectrum
