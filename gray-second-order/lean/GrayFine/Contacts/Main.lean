module

public import GrayFine.Contacts.Events
public import GrayFine.Cycles.Asymp

/-!
# Lemma 4.1: the choice of the contacts

The parameters are those of the paper: the core subcubes have about `d^1.1 (log d)^3` vertices, and every pair of layers
receives `r` contacts of each parity in every core subcube.
-/

@[expose] public section

open Finset Filter
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open GrayFine.Cycles (ev_log ev_const ev_large ev_log_large ev_exp)
open scoped Classical

noncomputable section

namespace GrayFine.Contact

/-- The parameters: the number `k + 1` of core directions, and the number `r` of contacts. -/
structure Param (d k e r : ℕ) : Prop where
  dim : d = k + 1 + e
  low : (d : ℝ) ^ (11 / 10 : ℝ) * Real.log d ^ 3 ≤ 2 ^ (k + 1)
  high : (2 : ℝ) ^ (k + 1) ≤ d ^ 2
  core : ((k : ℝ) + 1) ≤ 3 * Real.log d
  le : (r : ℝ) * d ≤ 2 ^ (k + 1)
  lt : (2 : ℝ) ^ (k + 1) ≤ (r + 1) * d

lemma exists_param : ∀ᶠ d : ℕ in atTop, ∃ k e r, Param d k e r := by
  filter_upwards [ev_log 3 (a := 11 / 10) (b := 2) 4 (by norm_num), ev_log_large 1, eventually_ge_atTop 3,
    ev_log 1 (a := 0) (b := 1) 3 (by norm_num)] with d e1 e2 hd e3
  have hdr : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set L := Real.log d
  rw [Real.rpow_two] at e1
  rw [Real.rpow_zero, mul_one, pow_one, Real.rpow_one] at e3
  set X := (d : ℝ) ^ (11 / 10 : ℝ) * L ^ 3
  have hX : 1 ≤ X := by
    have h1 : 1 ≤ (d : ℝ) ^ (11 / 10 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
    have h2 : 1 ≤ L ^ 3 := one_le_pow₀ e2
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set c := Nat.clog 2 (⌈X⌉₊ + 1)
  have hc1 : ⌈X⌉₊ + 1 ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) _
  have hceil : 0 < ⌈X⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hc0 : 0 < c := Nat.clog_pos (by norm_num) (by omega)
  have hc2 : 2 ^ (c - 1) < ⌈X⌉₊ + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  rw [hk] at hc1 hc2
  rw [Nat.add_sub_cancel] at hc2
  have hlow : X ≤ 2 ^ (k + 1) := by
    have h1 : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast hc1
    have h2 := Nat.le_ceil X
    push_cast at h1
    linarith
  have hhigh : (2 : ℝ) ^ (k + 1) ≤ d ^ 2 := by
    have h1 : (2 : ℝ) ^ k ≤ ⌈X⌉₊ := by exact_mod_cast Nat.lt_succ_iff.mp hc2
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
    rw [pow_succ]
    linarith
  have hcore : ((k : ℝ) + 1) ≤ 3 * L := by
    have h1 := Real.log_le_log (by positivity) hhigh
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have h2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : ((k : ℝ) + 1) * (2 / 3) ≤ (k + 1) * Real.log 2 := by gcongr
    linarith
  have hkd : k + 1 ≤ d := by
    have : ((k : ℝ) + 1) ≤ d := hcore.trans e3
    exact_mod_cast this
  refine ⟨k, d - (k + 1), 2 ^ (k + 1) / d, by omega, hlow, hhigh, hcore, ?_, ?_⟩
  · exact_mod_cast Nat.div_mul_le_self (2 ^ (k + 1)) d
  · have h1 := (Nat.lt_div_mul_add (a := 2 ^ (k + 1)) (by omega : 0 < d)).le
    have h2 : 2 ^ (k + 1) ≤ (2 ^ (k + 1) / d + 1) * d := by rw [Nat.add_mul, one_mul]; exact h1
    exact_mod_cast h2

/-- The conclusion of Lemma 4.1 for given parameters. -/
def Concl (C : ℝ) (d m N : ℕ) (I : Fin N → Finset (Fin m)) (q : ℕ) : Prop :=
  (q : ℝ) ≤ 2 * 2 ^ d / d ∧
      2 * 2 ^ d / d * (1 - C * (d : ℝ) ^ (-(1 / 10) : ℝ) / Real.log d ^ 2) ≤ q ∧
    ∃ 𝒞 : Finset (Fin m → Finset (V d)), 𝒞.Nonempty ∧
      (∀ c ∈ 𝒞, (∀ i, (c i).card = q) ∧ (∀ i j, i ≠ j → Disjoint (c i) (c j)) ∧
        GoodB (allB c) ∧ ∀ a, GoodHoles (allB c) (holesOf (I a) c)) ∧
      m * q * (Real.log (d / 2) + 1 - C * (d : ℝ) ^ (-(1 / 10) : ℝ) / Real.log d ^ 2) ≤ Real.log 𝒞.card

/-- The properties of the good choices. -/
lemma good_placed : ∀ᶠ d : ℕ in atTop, ∀ k e r : ℕ, Param d k e r → ∀ m N : ℕ, ∀ I : Fin N → Finset (Fin m),
    (m : ℝ) ≤ (d : ℝ) ^ (1 / 10 : ℝ) * Real.log d ^ 5 → (∀ a, ((I a).card : ℝ) ≤ Real.log d ^ 2) →
    ∀ c : Fin m → Finset (V (k + 1 + e)), (∀ i, (c i).card = 2 ^ (e + 1) * r) → (∀ i j, i ≠ j → Disjoint (c i) (c j)) →
    (∀ v : V (k + 1 + e), ((nbrs (allB c) v).card : ℝ) ≤ k + 1 + ((d : ℝ) ^ (1003 / 10000 : ℝ) + e * (m * r / 2 ^ k))) →
    (∀ a, ∀ v : V (k + 1 + e), |∑ q ∈ pairs e, (ind (holesOf (I a) c) (bitFlip (Fin.natAdd (k + 1) q.1)
          (bitFlip (Fin.natAdd (k + 1) q.2) v)) - (I a).card * r / 2 ^ k)| ≤ (d : ℝ) ^ (58 / 100 : ℝ)) →
    (∀ a, ∀ v : V (k + 1 + e), ∑ u ∈ cell (k + 1) v, cs (k + 1) u * ind (holesOf (I a) c) u = 0) →
    GoodB (allB c) ∧ ∀ a, GoodHoles (allB c) (holesOf (I a) c) := by
  filter_upwards [eventually_ge_atTop 1, ev_log_large 1, ev_log 5 (a := -(9 / 10)) (b := -(899 / 1000)) 2 (by norm_num),
    ev_log 2 (a := -1) (b := -(999 / 1000)) 2 (by norm_num),
    ev_log 5 (a := 1 / 10) (b := 1005 / 10000) 9 (by norm_num),
    ev_const (a := 1003 / 10000) (b := 1005 / 10000) 3 (by norm_num),
    ev_log 1 (a := -(8995 / 10000)) (b := -(899 / 1000)) 6 (by norm_num),
    ev_log 2 (a := -1) (b := -(899 / 1000)) 8 (by norm_num),
    ev_const (a := 58 / 100) (b := 6 / 10) 8 (by norm_num),
    ev_log 1 (a := 1005 / 10000) (b := 6 / 10) 28 (by norm_num),
    ev_log 3 (a := 0) (b := 6 / 10) 80 (by norm_num)] with d hd eL e1 e2 e3 e4 e5 e6 e7 e8 e9
  intro k e r hp m N I hm hI c hc hdis hB hH hbal
  obtain ⟨hdim, hlow, hhigh, hcore, hle, hlt⟩ := hp
  subst hdim
  have hD0 : (0 : ℝ) < ((k + 1 + e : ℕ) : ℝ) := by exact_mod_cast hd
  have hD1 : (1 : ℝ) ≤ ((k + 1 + e : ℕ) : ℝ) := by exact_mod_cast hd
  have heD : (e : ℝ) ≤ ((k + 1 + e : ℕ) : ℝ) := by push_cast; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hkD : (k + 1 : ℕ) ≤ k + 1 + e := by omega
  have havg := fun a => third_average (holesOf (I a) c) (η := (I a).card * r / 2 ^ k) (M := ((k + 1 + e : ℕ) : ℝ) ^ (1005 / 10000 : ℝ))
    (lam := ((k + 1 + e : ℕ) : ℝ) ^ (58 / 100 : ℝ)) (by positivity)
  have hinc := fun (f : V (k + 1 + e) → ℝ) (a η : ℝ) => holeField_inc (d := k + 1 + e) hd (k + 1) (f := f) (a := a) (η := η)
  have hcube := fun (f : V (k + 1 + e) → ℝ) (a η : ℝ) => holeField_cube (d := k + 1 + e) hd (k + 1) (f := f) (a := a) (η := η)
  have hav := fun (H : Finset (V (k + 1 + e))) v => avV_ind H v
  have hV : (2 : ℝ) ^ (k + 1 + e) = 2 ^ (k + 1) * 2 ^ e := pow_add _ _ _
  have hgoalB : ((allB c).card : ℝ) ≤ 2 ^ (k + 1 + e) * ((k + 1 + e : ℕ) : ℝ) ^ (-(899 / 1000) : ℝ) →
      (∀ v, ((nbrs (allB c) v).card : ℝ) ≤ ((k + 1 + e : ℕ) : ℝ) ^ (101 / 1000 : ℝ)) → GoodB (allB c) := fun h1 h2 => ⟨h1, h2⟩
  have hgoalH := fun a => GoodHoles.mk (B := allB c) (H := holesOf (I a) c)
    (biUnion_subset_biUnion_of_subset_left c (subset_univ (I a)))
  generalize hDdef : ((k + 1 + e : ℕ) : ℝ) = D at *
  set L := Real.log D
  have hL0 : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h2k : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' _ _
  have hrk : (r : ℝ) / 2 ^ k ≤ 2 / D := by
    rw [div_le_div_iff₀ (by positivity) hD0]
    linarith
  have hrq : (2 : ℝ) ^ (e + 1) * r ≤ 2 * 2 ^ (k + 1 + e) / D := by
    rw [le_div_iff₀ hD0, hV, pow_succ]
    have : (2 : ℝ) ^ e * (r * D) ≤ 2 ^ e * 2 ^ (k + 1) := by gcongr
    linarith
  -- sizes
  have hrp (a b : ℝ) : D ^ a * D ^ b = D ^ (a + b) := (Real.rpow_add hD0 a b).symm
  have hinv : D⁻¹ = D ^ (-1 : ℝ) := (Real.rpow_neg_one D).symm
  have cB : ((allB c).card : ℝ) ≤ 2 ^ (k + 1 + e) * D ^ (-(899 / 1000) : ℝ) := by
    have h1 : (allB c).card = m * (2 ^ (e + 1) * r) := by
      rw [allB, card_biUnion fun i _ j _ h => hdis i j h, sum_congr rfl fun i _ => hc i, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [h1]
    push_cast
    calc (m : ℝ) * (2 ^ (e + 1) * r) ≤ D ^ (1 / 10 : ℝ) * L ^ 5 * (2 * 2 ^ (k + 1 + e) / D) := by gcongr
      _ = 2 ^ (k + 1 + e) * (2 * D ^ (-(9 / 10) : ℝ) * L ^ 5) := by
        have : D ^ (-(9 / 10) : ℝ) = D ^ (1 / 10 : ℝ) * D⁻¹ := by rw [hinv, hrp]; norm_num
        rw [this]
        field_simp
      _ ≤ _ := by gcongr
  have cN : ∀ v, ((nbrs (allB c) v).card : ℝ) ≤ D ^ (1005 / 10000 : ℝ) := by
    intro v
    refine (hB v).trans ?_
    have h1 : (e : ℝ) * (m * r / 2 ^ k) ≤ 2 * m := by
      calc (e : ℝ) * (m * r / 2 ^ k) = e * m * (r / 2 ^ k) := by ring
        _ ≤ D * m * (2 / D) := by gcongr
        _ = 2 * m := by field_simp
    have h2 : L ≤ D ^ (1 / 10 : ℝ) * L ^ 5 := by
      have h3 : 1 ≤ D ^ (1 / 10 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
      have h4 : L ≤ L ^ 5 := le_self_pow₀ eL (by norm_num)
      calc L ≤ 1 * L ^ 5 := by linarith
        _ ≤ _ := by gcongr
    have h3 : 0 ≤ D ^ (1005 / 10000 : ℝ) := by positivity
    linarith
  refine ⟨hgoalB cB fun v => (cN v).trans (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)), fun a => ?_⟩
  set η : ℝ := (I a).card * r / 2 ^ k with hη
  have hη0 : 0 ≤ η := by positivity
  have hηD : η ≤ 2 * L ^ 2 / D := by
    calc η = (I a).card * (r / 2 ^ k) := by rw [hη]; ring
      _ ≤ L ^ 2 * (2 / D) := by gcongr; exact hI a
      _ = _ := by ring
  have cNa : ∀ v, ((nbrs (holesOf (I a) c) v).card : ℝ) ≤ D ^ (1005 / 10000 : ℝ) := by
    intro v
    refine le_trans ?_ (cN v)
    exact_mod_cast card_le_card (monotone_filter_right _ fun i _ hi =>
      biUnion_subset_biUnion_of_subset_left c (subset_univ (I a)) hi)
  refine hgoalH a ?_ ⟨holeField (k + 1) (ind (holesOf (I a) c)) η, holeField_symm _ _ _, fun v => ?_, ?_, ?_⟩
  · have h1 : (holesOf (I a) c).card = (I a).card * (2 ^ (e + 1) * r) := by
      rw [holesOf, card_biUnion fun i _ j _ h => hdis i j h, sum_congr rfl fun i _ => hc i, sum_const, smul_eq_mul]
    rw [h1]
    push_cast
    calc ((I a).card : ℝ) * (2 ^ (e + 1) * r) ≤ L ^ 2 * (2 * 2 ^ (k + 1 + e) / D) := by gcongr; exact hI a
      _ = 2 ^ (k + 1 + e) * (2 * D ^ (-1 : ℝ) * L ^ 2) := by rw [← hinv]; field_simp
      _ ≤ _ := by gcongr
  · exact holeField_sum hd hkD η (hbal a) v
  · intro v
    refine (hinc (ind (holesOf (I a) c)) (D ^ (1005 / 10000 : ℝ) / D) η hη0 (by positivity) (fun v => ?_) v).trans ?_
    · rw [hav, abs_of_nonneg (by positivity)]
      gcongr
      exact cNa v
    · have h1 : D ^ (1005 / 10000 : ℝ) / D = D ^ (-(8995 / 10000) : ℝ) := by rw [div_eq_mul_inv, hinv, hrp]; norm_num
      rw [h1]
      push_cast
      have h2 : ((k : ℝ) + 1) * D ^ (-(8995 / 10000) : ℝ) ≤ 3 * L * D ^ (-(8995 / 10000) : ℝ) := by gcongr
      have h3 : 2 * η ≤ 4 * D ^ (-1 : ℝ) * L ^ 2 := by
        rw [← hinv]
        calc 2 * η ≤ 2 * (2 * L ^ 2 / D) := by gcongr
          _ = _ := by ring
      linarith
  · intro v i
    refine (hcube (ind (holesOf (I a) c)) _ η hη0 (by omega) (havg a cNa (hH a)) v i).trans ?_
    have h1 : 2 * D ^ (58 / 100 : ℝ) + 2 * (k + 1) * D ^ (1005 / 10000 : ℝ) + D ^ (1005 / 10000 : ℝ) + 3 * (k + 1) * D * η +
        D * η ≤ D ^ (6 / 10 : ℝ) := by
      have h2 : 2 * ((k : ℝ) + 1) * D ^ (1005 / 10000 : ℝ) ≤ 2 * (3 * L) * D ^ (1005 / 10000 : ℝ) := by gcongr
      have h3 : D ^ (1005 / 10000 : ℝ) ≤ L * D ^ (1005 / 10000 : ℝ) := le_mul_of_one_le_left (by positivity) eL
      have h4 : D * η ≤ 2 * L ^ 2 := by
        calc D * η ≤ D * (2 * L ^ 2 / D) := by gcongr
          _ = _ := by field_simp
      have h5 : 3 * ((k : ℝ) + 1) * D * η ≤ 18 * L ^ 3 := by
        calc 3 * ((k : ℝ) + 1) * D * η = 3 * (k + 1) * (D * η) := by ring
          _ ≤ 3 * (3 * L) * (2 * L ^ 2) := by gcongr
          _ = _ := by ring
      have h6 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ eL (by norm_num)
      rw [Real.rpow_zero, mul_one] at e9
      linarith
    have h7 : D ^ (-(7 / 5) : ℝ) = D ^ (6 / 10 : ℝ) / D ^ 2 := by
      rw [show (-(7 / 5) : ℝ) = 6 / 10 - (2 : ℕ) by norm_num, Real.rpow_sub hD0, Real.rpow_natCast]
    rw [h7]
    have h8 : η / D = D * η / D ^ 2 := by field_simp
    rw [h8, ← add_div]
    gcongr

set_option maxHeartbeats 2000000 in
/-- **Lemma 4.1.** -/
theorem contacts : Contacts := by
  refine ⟨7, eventually_atTop.mp ?_⟩
  filter_upwards [exists_param, good_placed, eventually_ge_atTop 1, ev_log_large 1,
    ev_log 5 (a := 1 / 10) (b := 1) 16 (by norm_num), ev_large 3 (b := 1) (by norm_num),
    ev_const (a := -9) (b := 0) 6 (by norm_num),
    ev_log 5 (a := 1 / 10) (b := 1003 / 10000) 4 (by norm_num),
    ev_exp (a := 1003 / 10000) (c := 1 / 2) (-17) (by norm_num) (by norm_num),
    ev_const (a := -17) (b := -16) 2 (by norm_num),
    ev_log 2 (a := 1 / 10) (b := 13 / 100) 4 (by norm_num),
    ev_exp (a := 13 / 100) (c := 1 / 2) (-17) (by norm_num) (by norm_num),
    ev_log 7 (a := -(9 / 10)) (b := -(1 / 10)) 8 (by norm_num),
    ev_log 2 (a := -15) (b := -(11 / 10)) 6 (by norm_num), ev_large 2 (b := 1 / 10) (by norm_num)]
    with d hpar hgood hd eL e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  intro m N I hm hN hI
  obtain ⟨k, e, r, hp⟩ := hpar
  have hgood1 := hgood k e r hp m N I hm hI
  clear hgood
  have hp' := hp
  obtain ⟨hdim, hlow, hhigh, hcore, hle, hlt⟩ := hp
  refine ⟨2 ^ (e + 1) * r, ?_⟩
  change Concl 7 d m N I (2 ^ (e + 1) * r)
  subst hdim
  have hD0 : (0 : ℝ) < ((k + 1 + e : ℕ) : ℝ) := by exact_mod_cast hd
  have hD1 : (1 : ℝ) ≤ ((k + 1 + e : ℕ) : ℝ) := by exact_mod_cast hd
  have heD : (e : ℝ) + 1 ≤ ((k + 1 + e : ℕ) : ℝ) := by push_cast; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hND : (N : ℝ) ≤ ((k + 1 + e : ℕ) : ℝ) := by exact_mod_cast hN
  have hV : (2 : ℝ) ^ (k + 1 + e) = 2 ^ (k + 1) * 2 ^ e := pow_add _ _ _
  unfold Concl
  generalize hDdef : ((k + 1 + e : ℕ) : ℝ) = D at *
  set L := Real.log D with hLdef
  rw [Real.rpow_one] at e1 e2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  set K : ℝ := 2 ^ (k + 1) with hKdef
  have hK0 : 0 < K := by positivity
  have h2k : K = 2 * 2 ^ k := pow_succ' _ _
  have hrp (a b : ℝ) : D ^ a * D ^ b = D ^ (a + b) := (Real.rpow_add hD0 a b).symm
  have hinv : D⁻¹ = D ^ (-1 : ℝ) := (Real.rpow_neg_one D).symm
  have hL5 : 1 ≤ L ^ 5 := one_le_pow₀ eL
  have hD01 : 1 ≤ D ^ (1 / 10 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
  have hm1 : (m : ℝ) + 1 ≤ 2 * (D ^ (1 / 10 : ℝ) * L ^ 5) := by
    have := one_le_mul_of_one_le_of_one_le hD01 hL5
    linarith
  -- d / K is small
  set δ := D ^ (-(1 / 10) : ℝ) / L ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hDK : D / K ≤ δ := by
    rw [div_le_iff₀ hK0]
    calc D = D ^ (-(1 / 10) : ℝ) * D ^ (11 / 10 : ℝ) := by rw [hrp]; norm_num
      _ ≤ D ^ (-(1 / 10) : ℝ) * D ^ (11 / 10 : ℝ) * L := le_mul_of_one_le_right (by positivity) eL
      _ = δ * (D ^ (11 / 10 : ℝ) * L ^ 3) := by rw [hδ]; field_simp
      _ ≤ δ * K := by gcongr
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)).trans (one_le_pow₀ eL)
  have hKD : D ≤ K := by
    have := hDK.trans hδ1
    rwa [div_le_one hK0] at this
  have hr1' : K / D ≤ r + 1 := by rw [div_le_iff₀ hD0]; exact hlt
  have hrup : (r : ℝ) ≤ K / D := by rw [le_div_iff₀ hD0]; exact hle
  have hL0 : 0 < L := by linarith
  have hKDbig : 2 ≤ K / D := by
    rw [le_div_iff₀ hD0]
    refine le_trans ?_ hlow
    calc 2 * D ≤ D ^ (1 / 10 : ℝ) * D := by gcongr
      _ = D ^ (11 / 10 : ℝ) := by
        nth_rw 2 [← Real.rpow_one D]
        rw [hrp]
        norm_num
      _ ≤ D ^ (11 / 10 : ℝ) * L ^ 3 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ eL)
  have hrhalf : K / (2 * D) ≤ r := by
    have : K / (2 * D) = K / D / 2 := by field_simp
    rw [this]
    linarith
  have hrpos : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hrhalf
  have hrnat : 0 < r := by exact_mod_cast hrpos
  have hrk : (r : ℝ) / 2 ^ k ≤ 2 / D := by
    rw [div_le_div_iff₀ (by positivity) hD0]
    linarith
  have hVD : 2 * 2 ^ (k + 1 + e) / D = 2 ^ (e + 1) * (K / D) := by rw [hV, pow_succ 2 e]; ring
  have hδ7 : 7 * D ^ (-(1 / 10) : ℝ) / L ^ 2 = 7 * δ := by rw [hδ]; ring
  have hm4 : 4 * ((m : ℝ) + 1) ≤ D := by linarith
  have hsmall : 2 * ((m + 1) * r) ≤ 2 ^ k := by
    have h1 : ((m : ℝ) + 1) * r ≤ D / 4 * (K / D) := by
      gcongr
      linarith
    have h2 : D / 4 * (K / D) = 2 ^ k / 2 := by rw [h2k]; field_simp; ring
    have h3 : 2 * (((m : ℝ) + 1) * r) ≤ 2 ^ k := by linarith
    exact_mod_cast h3
  have hcardV : Fintype.card (V k) = 2 ^ k := card_V k
  haveI : Nonempty (Conf m r (V k)) := by
    rw [← Fintype.card_pos_iff]
    refine lt_of_lt_of_le ?_ (conf_card m r (V k))
    rw [hcardV]
    refine pow_pos (Nat.choose_pos ?_) m
    have : (m + 1) * r = m * r + r := by ring
    omega
  -- the choices
  have hx0 : 0 < D ^ (-16 : ℝ) := by positivity
  have hx17 : D ^ (-17 : ℝ) ≤ D ^ (-16 : ℝ) / 2 := by linarith
  have h2kD : (2 : ℝ) ^ k ≤ D ^ 2 := by linarith [show (0 : ℝ) < 2 ^ k by positivity]
  obtain ⟨𝒪, hO1, hO2⟩ := good_choices (k := k) (e := e) (m := m) (r := r) I
    (lam₁ := D ^ (1003 / 10000 : ℝ)) (lam₂ := D ^ (58 / 100 : ℝ)) (t := D ^ (-(45 / 100) : ℝ)) (x := D ^ (-16 : ℝ))
    (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hD1 (by norm_num)) hx0.le
    (by
      have h1 : D ^ (-16 : ℝ) ≤ D ^ (-9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      rw [Real.rpow_zero] at e3
      linarith)
    (by
      push_cast
      calc ((e : ℝ) + 1) ^ 4 * 2 ^ k * (2 * N + 1) * D ^ (-16 : ℝ) ≤ D ^ 4 * D ^ 2 * (3 * D) * D ^ (-16 : ℝ) := by
            gcongr
            linarith
        _ = 3 * (D ^ (7 : ℝ) * D ^ (-16 : ℝ)) := by
            rw [show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast]; ring
        _ = 3 * D ^ (-9 : ℝ) := by rw [hrp]; norm_num
        _ ≤ 1 / 2 := by rw [Real.rpow_zero] at e3; linarith)
    (by
      refine le_trans (Real.exp_le_exp.mpr ?_) (e5.trans hx17)
      have h1 : (e : ℝ) * (m * r / 2 ^ k) ≤ 2 * m := by
        calc (e : ℝ) * (m * r / 2 ^ k) = e * m * (r / 2 ^ k) := by ring
          _ ≤ D * m * (2 / D) := by gcongr; linarith
          _ = 2 * m := by field_simp
      linarith)
    (fun a => by
      refine le_trans (Real.exp_le_exp.mpr ?_) (e8.trans hx17)
      have h1 : D ^ (-(45 / 100) : ℝ) * D ^ (58 / 100 : ℝ) = D ^ (13 / 100 : ℝ) := by rw [hrp]; norm_num
      have h2 : (D ^ (-(45 / 100) : ℝ)) ^ 2 = D ^ (-(9 / 10) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
      have h3 : (e : ℝ) ^ 2 * ((I a).card * r / 2 ^ k * (D ^ (-(45 / 100) : ℝ)) ^ 2) ≤ 2 * D ^ (1 / 10 : ℝ) * L ^ 2 := by
        rw [h2]
        calc (e : ℝ) ^ 2 * ((I a).card * r / 2 ^ k * D ^ (-(9 / 10) : ℝ))
            = e ^ 2 * ((I a).card * (r / 2 ^ k) * D ^ (-(9 / 10) : ℝ)) := by ring
          _ ≤ D ^ 2 * (L ^ 2 * (2 / D) * D ^ (-(9 / 10) : ℝ)) := by
            gcongr
            · linarith
            · exact hI a
          _ = 2 * (D * D ^ (-(9 / 10) : ℝ)) * L ^ 2 := by field_simp
          _ = _ := by
            nth_rw 1 [← Real.rpow_one D]
            rw [hrp]
            norm_num
      rw [h1]
      linarith)
  have hc0 : (0 : ℝ) < Fintype.card (Conf m r (V k)) := by exact_mod_cast Fintype.card_pos
  have hOpos : (0 : ℝ) < 𝒪.card := lt_of_lt_of_le (by positivity) hO1
  have hOne : 𝒪.Nonempty := card_pos.mp (by exact_mod_cast hOpos)
  have himage : (𝒪.image placed).card = 𝒪.card := card_image_of_injective _ placed_injective
  refine ⟨?_, ?_, 𝒪.image placed, hOne.image _, fun c hc => ?_, ?_⟩
  · push_cast
    rw [hVD]
    gcongr
  · push_cast
    rw [hVD, hδ7, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : K / D * (1 - 7 * δ) ≤ K / D - 1 := by
      have h2 : K / D * (D / K) = 1 := by field_simp
      have h3 : 1 ≤ K / D * δ := by rw [← h2]; gcongr
      have h4 : 0 ≤ K / D * δ := by positivity
      linarith
    linarith
  · obtain ⟨ω, hω, rfl⟩ := mem_image.mp hc
    obtain ⟨g1, g2⟩ := hO2 ω hω
    exact ⟨placed_card ω, fun i j h => placed_disjoint ω h,
      hgood1 (placed ω) (placed_card ω) (fun i j h => placed_disjoint ω h) g1 g2 fun a v => placed_balanced ω (I a) v⟩
  · rw [himage]
    rcases Nat.eq_zero_or_pos m with hm00 | hmpos
    · have hm00' : (m : ℝ) = 0 := by exact_mod_cast hm00
      rw [hm00', zero_mul, zero_mul]
      exact Real.log_nonneg (by exact_mod_cast hOne.card_pos)
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    have h1 := Real.log_le_log (by positivity) hO1
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h1
    refine le_trans ?_ h1
    have h2 := log_conf_card (V k) hcardV hrnat hsmall
    push_cast at h2 ⊢
    set LC := Real.log (Fintype.card (Conf m r (V k)))
    rw [hδ7]
    -- the four errors
    have q1 : Real.log (D / 2) ≤ Real.log (2 ^ k / r) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ (by norm_num) hrpos]
      linarith
    have q2 : (Real.log r + 1) / r ≤ 4 * δ := by
      have h3 : Real.log r ≤ L := by
        refine Real.log_le_log hrpos (hrup.trans ?_)
        rw [div_le_iff₀ hD0]
        linarith [hhigh, pow_two D]
      have h4 : D ^ (1 / 10 : ℝ) * L ^ 3 / 2 ≤ r := by
        refine le_trans ?_ hrhalf
        rw [le_div_iff₀ (by positivity)]
        calc D ^ (1 / 10 : ℝ) * L ^ 3 / 2 * (2 * D) = D ^ (1 / 10 : ℝ) * D * L ^ 3 := by ring
          _ = D ^ (11 / 10 : ℝ) * L ^ 3 := by
            nth_rw 2 [← Real.rpow_one D]
            rw [hrp]
            norm_num
          _ ≤ K := hlow
      calc (Real.log r + 1) / r ≤ (2 * L) / (D ^ (1 / 10 : ℝ) * L ^ 3 / 2) := by gcongr; linarith
        _ = 4 * δ := by
          rw [hδ, Real.rpow_neg hD0.le]
          field_simp
          ring
    have q3 : 2 * (((m : ℝ) + 1) * r) / 2 ^ k ≤ δ := by
      calc 2 * (((m : ℝ) + 1) * r) / 2 ^ k = 2 * (m + 1) * (r / 2 ^ k) := by ring
        _ ≤ 2 * (2 * (D ^ (1 / 10 : ℝ) * L ^ 5)) * (2 / D) := by gcongr
        _ = 8 * (D ^ (1 / 10 : ℝ) * D⁻¹) * L ^ 7 / L ^ 2 := by field_simp; ring
        _ = 8 * D ^ (-(9 / 10) : ℝ) * L ^ 7 / L ^ 2 := by rw [hinv, hrp]; norm_num
        _ ≤ δ := by rw [hδ]; gcongr
    have q4 : 2 * D ^ (-16 : ℝ) * (2 ^ (k + 1 + e) * (2 * N + 1)) ≤ m * (2 ^ (e + 1) * r) * δ := by
      have h3 : 2 ^ (k + 1 + e) / D ≤ 2 ^ (e + 1) * r := by
        calc 2 ^ (k + 1 + e) / D = 2 ^ (e + 1) * (K / (2 * D)) := by rw [hV, pow_succ 2 e]; field_simp
          _ ≤ _ := by gcongr
      have h4 : 6 * D ^ (-15 : ℝ) ≤ D⁻¹ * δ := by
        rw [hδ, mul_div_assoc', le_div_iff₀ (by positivity), hinv, hrp]
        refine e10.trans (le_of_eq ?_)
        norm_num
      calc 2 * D ^ (-16 : ℝ) * (2 ^ (k + 1 + e) * (2 * N + 1)) ≤ 2 * D ^ (-16 : ℝ) * (2 ^ (k + 1 + e) * (3 * D)) := by
            gcongr
            linarith
        _ = 2 ^ (k + 1 + e) * (6 * (D ^ (-16 : ℝ) * D)) := by ring
        _ = 2 ^ (k + 1 + e) * (6 * D ^ (-15 : ℝ)) := by
            nth_rw 2 [← Real.rpow_one D]
            rw [hrp]
            norm_num
        _ ≤ 2 ^ (k + 1 + e) * (D⁻¹ * δ) := by gcongr
        _ = 2 ^ (k + 1 + e) / D * δ := by ring
        _ ≤ 1 * (2 ^ (e + 1) * r) * δ := by rw [one_mul]; gcongr
        _ ≤ _ := by gcongr
    have h5 : (m : ℝ) * r * (Real.log (D / 2) + 1 - 4 * δ - δ) ≤ LC := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2
      linarith
    have h6 : (2 : ℝ) ^ (e + 1) * (m * r * (Real.log (D / 2) + 1 - 4 * δ - δ)) ≤ 2 ^ (e + 1) * LC := by gcongr
    have h7 : 0 ≤ (m : ℝ) * (2 ^ (e + 1) * r) * δ := by positivity
    linarith

end GrayFine.Contact
