module

public import HamiltonDecompositions.LemmaHBasic

/-!
# Lemma H: the fusion of two parts changes `R` by `O(1/j)` (section 4 of the first written proof)
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset
open scoped Classical

noncomputable section

variable {t ρ σ : Multiset ℕ} {a b c j : ℕ}

theorem erase_cons_of_mem (h : c ∈ ρ) (b : ℕ) : (b ::ₘ ρ).erase c = b ::ₘ ρ.erase c := by
  by_cases e : c = b
  · subst e; rw [Multiset.erase_cons_head, Multiset.cons_erase h]
  · exact Multiset.erase_cons_tail _ (fun h => e h.symm)

theorem map_congr' {f g : ℕ → ℝ} (h : ∀ c ∈ ρ, f c = g c) : (ρ.map f).sum = (ρ.map g).sum := by
  rw [Multiset.map_congr rfl h]

theorem map_sub_sum (f g : ℕ → ℝ) : (ρ.map fun c : ℕ => 2 * (c : ℝ) * (f c - g c)).sum =
    (ρ.map fun c : ℕ => 2 * (c : ℝ) * f c).sum - (ρ.map fun c : ℕ => 2 * (c : ℝ) * g c).sum := by
  rw [← Multiset.sum_map_sub]
  exact map_congr' fun c _ => by ring

/-- The coupling (3), as an identity. -/
theorem merge_diff (ha : 2 ≤ a) (hab : a ≤ b) (hρ : Val ρ) :
    rT (a ::ₘ b ::ₘ ρ) - rT ((a + b) ::ₘ ρ) = theta (a + b + ρ.sum) *
      ((ρ.map fun c : ℕ => 2 * (c : ℝ) * (rT ((a + c - 1) ::ₘ b ::ₘ ρ.erase c) -
          rT ((a + b + c - 1) ::ₘ ρ.erase c))).sum +
        ∑ i ∈ Ico 1 (a - 1), (rT (i ::ₘ (a - 1 - i) ::ₘ b ::ₘ ρ) - rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ)) +
        ((a : ℝ) - 3) * (rT ((a - 1) ::ₘ b ::ₘ ρ) - rT ((a + b - 1) ::ₘ ρ)) +
        ∑ i ∈ (Ico a (a + b - 1)).erase b, (rT ((a + b - 1) ::ₘ ρ) - rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ))) := by
  have hbρ : Val (b ::ₘ ρ) := val_cons.2 ⟨by omega, hρ⟩
  rw [rT_rec (a := a) (by omega) hbρ (by rw [Multiset.sum_cons]; omega),
    rT_rec (a := a + b) (by omega) hρ (by omega), Multiset.sum_cons, ← add_assoc, ← mul_sub]
  congr 1
  unfold Phi
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head,
    map_congr' (ρ := ρ) fun c hc => by rw [erase_cons_of_mem hc b], map_sub_sum]
  have hb : b ∈ Ico a (a + b - 1) := mem_Ico.2 ⟨hab, by omega⟩
  have s1 : ∑ i ∈ Ico 1 (a + b - 1), rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ) =
      ∑ i ∈ Ico 1 (a - 1), rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ) + (rT ((a - 1) ::ₘ b ::ₘ ρ) +
        (rT ((a - 1) ::ₘ b ::ₘ ρ) + ∑ i ∈ (Ico a (a + b - 1)).erase b, rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ))) := by
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ a - 1) (by omega : a - 1 ≤ a + b - 1),
      sum_eq_sum_Ico_succ_bot (by omega : a - 1 < a + b - 1), Nat.sub_add_cancel (by omega : 1 ≤ a),
      ← add_sum_erase _ _ hb, show a + b - 1 - (a - 1) = b by omega, show a + b - 1 - b = a - 1 by omega,
      Multiset.cons_swap b (a - 1) ρ]
  have hcard : (((Ico a (a + b - 1)).erase b).card : ℝ) = b - 2 := by
    rw [card_erase_of_mem hb, Nat.card_Ico, show a + b - 1 - a - 1 = b - 2 by omega, Nat.cast_sub (by omega)]
    norm_num
  rw [s1, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard]
  push_cast
  ring

theorem Phi_one (hρ : Val ρ) (h0 : ρ ≠ 0) : Phi rT 1 ρ = 2 * (ρ.sum : ℝ) * rT ρ := by
  have h1 : (ρ.map fun t : ℕ => 2 * (t : ℝ) * rT ((1 + t - 1) ::ₘ ρ.erase t)).sum = 2 * (ρ.sum : ℝ) * rT ρ := by
    rw [map_congr' (g := fun t : ℕ => 2 * (t : ℝ) * rT ρ) fun t ht => by
      rw [Nat.add_sub_cancel_left, Multiset.cons_erase ht], Multiset.sum_map_mul_right, Multiset.sum_map_mul_left]
    congr 2
    exact (Nat.cast_multiset_sum ρ).symm
  unfold Phi
  rw [h1, show Ico 1 (1 - 1) = ∅ from rfl, sum_empty]
  simp

/-- The coupling (4), as an identity. -/
theorem one_diff (hb : 1 ≤ b) (hρ : Val ρ) :
    rT (1 ::ₘ b ::ₘ ρ) - rT ((b + 1) ::ₘ ρ) = theta (1 + b + ρ.sum) *
      ((ρ.map fun c : ℕ => 2 * (c : ℝ) * (rT (b ::ₘ ρ) - rT ((b + c) ::ₘ ρ.erase c))).sum +
        ∑ i ∈ Ico 1 b, (rT (b ::ₘ ρ) - rT (i ::ₘ (b - i) ::ₘ ρ)) + rT (b ::ₘ ρ)) := by
  have hbρ : Val (b ::ₘ ρ) := val_cons.2 ⟨by omega, hρ⟩
  rw [rT_rec le_rfl hbρ (by rw [Multiset.sum_cons]; omega), rT_rec (a := b + 1) (by omega) hρ (by omega),
    Phi_one hbρ Multiset.cons_ne_zero, Multiset.sum_cons, ← add_assoc, add_comm b 1, ← mul_sub]
  congr 1
  rw [map_sub_sum]
  unfold Phi
  have hc : ((Ico 1 b).card : ℝ) = b - 1 := by rw [Nat.card_Ico, Nat.cast_sub hb, Nat.cast_one]
  have e1 : (ρ.map fun c : ℕ => 2 * (c : ℝ) * rT (b ::ₘ ρ)).sum = 2 * (ρ.sum : ℝ) * rT (b ::ₘ ρ) := by
    rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_left]
    congr 2
    exact (Nat.cast_multiset_sum ρ).symm
  have e2 : (ρ.map fun c : ℕ => 2 * (c : ℝ) * rT ((1 + b + c - 1) ::ₘ ρ.erase c)).sum =
      (ρ.map fun c : ℕ => 2 * (c : ℝ) * rT ((b + c) ::ₘ ρ.erase c)).sum :=
    map_congr' fun c _ => by rw [show 1 + b + c - 1 = b + c by omega]
  rw [e1, e2, sum_sub_distrib, sum_const, nsmul_eq_mul, hc, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_add]
  push_cast
  ring

theorem abs_sub_le_of_nonneg {x y B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxB : x ≤ B) (hyB : y ≤ B) : |x - y| ≤ B := by
  rw [abs_le]; constructor <;> linarith

/-- A sum with few exceptional terms. -/
theorem abs_sum_le_exc {s : Finset ℕ} {u : ℕ → ℝ} {δ η : ℝ} (hη : 0 ≤ η) (P : Finset ℕ) {k : ℕ} (hP : P.card ≤ k)
    (h : ∀ i ∈ s, |u i| ≤ if i ∈ P then δ + η else δ) : |∑ i ∈ s, u i| ≤ s.card * δ + k * η := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  have : ∀ i ∈ s, (if i ∈ P then δ + η else δ) = δ + if i ∈ P then η else 0 := by
    intro i _; split <;> ring
  rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  have hc : ((s.filter fun i => i ∈ P).card : ℝ) ≤ k := by
    exact_mod_cast (card_le_card fun i hi => (mem_filter.1 hi).2).trans hP
  have := mul_le_mul_of_nonneg_right hc hη
  linarith

/-- The bound of the fusion of two parts at least two, at the size `j`. -/
def DD (A : ℝ) (j : ℕ) : Prop :=
  ∀ a b ρ, 2 ≤ a → 2 ≤ b → Big ρ → a + b + ρ.sum = j → |rT (a ::ₘ b ::ₘ ρ) - rT ((a + b) ::ₘ ρ)| ≤ A / j

/-- The bound of the fusion of a part equal to one. -/
def EE (B : ℝ) (j : ℕ) : Prop :=
  ∀ b ρ, 1 ≤ b → Big ρ → (b = 1 → ρ ≠ 0) → 1 + b + ρ.sum = j → |rT (1 ::ₘ b ::ₘ ρ) - rT ((b + 1) ::ₘ ρ)| ≤ B

section

variable {K A : ℝ} (hK1 : 1 ≤ K) (hK : ∀ t, Big t → t ≠ 0 → rT t ≤ K)
include hK1 hK

/-- At most two parts equal to one. -/
theorem le_one (h : Big σ) (h0 : σ ≠ 0) : rT (1 ::ₘ σ) ≤ 3 / 2 * K := by
  refine (rT_one_le le_rfl h.val (h.val.sum_pos h0) (hK σ h h0)).trans_eq ?_
  norm_num

theorem le_one_one (h : Big σ) (h0 : σ ≠ 0) : rT (1 ::ₘ 1 ::ₘ σ) ≤ 9 / 4 * K := by
  refine (rT_one_le le_rfl (val_cons.2 ⟨le_rfl, h.val⟩) (by rw [Multiset.sum_cons]; omega)
    (le_one hK1 hK h h0)).trans_eq ?_
  norm_num; ring

theorem one_bound_two (hA : 0 ≤ A) (hj : 1 ≤ j) (hD : DD A j) (hb : 2 ≤ b) (hρ : Big ρ) (hs : 1 + b + ρ.sum = j + 1) :
    |rT (1 ::ₘ b ::ₘ ρ) - rT ((b + 1) ::ₘ ρ)| ≤ (A + 7 * K) / j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hsR : (b : ℝ) + ρ.sum = j := by
    have : b + ρ.sum = j := by omega
    rw [← this, Nat.cast_add]
  have hbρ : Big (b ::ₘ ρ) := big_cons.2 ⟨hb, hρ⟩
  have f0 := hK _ hbρ Multiset.cons_ne_zero
  have fn := rT_nonneg (b ::ₘ ρ)
  rw [one_diff (by omega) hρ.val, abs_mul, abs_of_pos (theta_pos (by omega)), hs]
  have t1 := abs_map_sum_le (ρ := ρ) (u := fun c => rT (b ::ₘ ρ) - rT ((b + c) ::ₘ ρ.erase c)) (B := A / j) (by
    intro c hc
    have := hD b c (ρ.erase c) hb (hρ c hc) (hρ.erase c) (by have := sum_erase hc; omega)
    rwa [Multiset.cons_erase hc] at this)
  have t2 := abs_sum_le_exc (s := Ico 1 b) (u := fun i => rT (b ::ₘ ρ) - rT (i ::ₘ (b - i) ::ₘ ρ)) (δ := A / j)
    (η := 3 * K) (by linarith) {1, b - 1} card_le_two (by
      intro i hi
      rw [mem_Ico] at hi
      have hAj : 0 ≤ A / j := div_nonneg hA (by linarith)
      split
      · rename_i h
        rw [mem_insert, mem_singleton] at h
        refine (abs_sub_le_of_nonneg (B := 3 * K) fn (rT_nonneg _) (by linarith) ?_).trans (by linarith)
        rcases Nat.lt_or_ge b 3 with h3 | h3
        · have : b = 2 := by omega
          subst this
          have : i = 1 := by omega
          subst this
          by_cases h0 : ρ = 0
          · subst h0
            have := rT_crude 1 (1 ::ₘ 1 ::ₘ 0) (by intro c hc; simp at hc; omega) (by simp)
            norm_num at this ⊢
            linarith
          · have := le_one_one hK1 hK hρ h0
            linarith
        · have h2 := le_one hK1 hK (big_cons.2 ⟨(by omega : 2 ≤ b - 1), hρ⟩) Multiset.cons_ne_zero
          rcases h with rfl | rfl
          · linarith
          · rw [show b - (b - 1) = 1 by omega, Multiset.cons_swap]; linarith
      · rename_i h
        rw [mem_insert, mem_singleton, not_or] at h
        have := hD i (b - i) ρ (by omega) (by omega) hρ (by omega)
        rwa [Nat.add_sub_cancel' hi.2.le, abs_sub_comm] at this)
  have hc : ((Ico 1 b).card : ℝ) = b - 1 := by rw [Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc, Nat.cast_two] at t2
  have t3 : |rT (b ::ₘ ρ)| ≤ K := by rwa [abs_of_nonneg fn]
  have hθ := theta_le (j := j + 1) (by omega)
  have hAj : 0 ≤ A / j := div_nonneg hA (by linarith)
  have hsum : |(ρ.map fun c : ℕ => 2 * (c : ℝ) * (rT (b ::ₘ ρ) - rT ((b + c) ::ₘ ρ.erase c))).sum +
      ∑ i ∈ Ico 1 b, (rT (b ::ₘ ρ) - rT (i ::ₘ (b - i) ::ₘ ρ)) + rT (b ::ₘ ρ)| ≤ (2 * j - 1) * (A / j) + 7 * K := by
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
    have e : (2 * (j : ℝ) - 1) * (A / j) = 2 * ρ.sum * (A / j) + (b - 1) * (A / j) + b * (A / j) := by
      rw [← hsR]; ring
    rw [e]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ b) hAj
    linarith
  have h2j : (0 : ℝ) < 2 * j - 1 := by linarith
  calc theta (j + 1) * _ ≤ 1 / (2 * ((j + 1 : ℕ) : ℝ) - 3) * ((2 * j - 1) * (A / j) + 7 * K) :=
        mul_le_mul hθ hsum (abs_nonneg _) (by push_cast; exact (div_pos one_pos (by linarith)).le)
    _ = A / j + 7 * K / (2 * j - 1) := by push_cast; rw [show 2 * ((j : ℝ) + 1) - 3 = 2 * j - 1 by ring]; field_simp
    _ ≤ A / j + 7 * K / j := by
        have := div_le_div_of_nonneg_left (by linarith : 0 ≤ 7 * K) (by linarith) (by linarith : (j : ℝ) ≤ 2 * j - 1)
        linarith
    _ = (A + 7 * K) / j := by ring

/-- From the fusion of parts at least two to the fusion of a part one. -/
theorem EE_of_DD (hA : 0 ≤ A) (hj : 1 ≤ j) (h1 : DD A (j + 1)) (h2 : DD A j) : EE ((A + 9 * K) / j) (j + 2) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  intro b ρ hb hρ h0 hs
  rcases Nat.lt_or_ge b 2 with h | h
  · have hb1 : b = 1 := by omega
    subst hb1
    have h0 := h0 rfl
    have fn := rT_nonneg (1 ::ₘ ρ)
    have f0 := le_one hK1 hK hρ h0
    have hsR : (ρ.sum : ℝ) = j := by have : ρ.sum = j := by omega
                                     rw [this]
    rw [one_diff le_rfl hρ.val, abs_mul, abs_of_pos (theta_pos (by omega)), hs, Ico_self, sum_empty, add_zero]
    have t1 := abs_map_sum_le (ρ := ρ) (u := fun c => rT (1 ::ₘ ρ) - rT ((1 + c) ::ₘ ρ.erase c)) (B := (A + 7 * K) / j)
      (by
        intro c hc
        have := one_bound_two hK1 hK hA hj h2 (hρ c hc) (hρ.erase c) (by have := sum_erase hc; omega)
        rwa [Multiset.cons_erase hc, add_comm c 1] at this)
    have hθ := theta_le (j := j + 2) (by omega)
    have hsum := (abs_add_le _ _).trans (add_le_add t1 ((abs_of_nonneg fn).le.trans f0))
    rw [hsR] at hsum
    have hB : 0 ≤ (A + 7 * K) / j := div_nonneg (by linarith) (by linarith)
    calc theta (j + 2) * _ ≤ 1 / (2 * ((j + 2 : ℕ) : ℝ) - 3) * (2 * j * ((A + 7 * K) / j) + 3 / 2 * K) :=
          mul_le_mul hθ hsum (abs_nonneg _) (by push_cast; exact (div_pos one_pos (by linarith)).le)
      _ = 1 / (2 * j + 1) * (2 * (A + 7 * K) + 3 / 2 * K) := by
          push_cast; rw [show 2 * ((j : ℝ) + 2) - 3 = 2 * j + 1 by ring]; field_simp
      _ ≤ (A + 9 * K) / j := by
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
  · have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    refine (one_bound_two hK1 hK hA (by omega) h1 h hρ (by omega)).trans ?_
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by push_cast; linarith)

omit hK1 hK in
theorem final_real {j A θ T : ℝ} (hj : 200 ≤ j) (hA : 0 ≤ A) (hθ : θ ≤ 1 / (2 * j - 3)) (hT0 : 0 ≤ T)
    (hT : T ≤ (2 * j - 6.7) * (A / (j - 1))) : θ * T ≤ A / j := by
  calc θ * T ≤ 1 / (2 * j - 3) * ((2 * j - 6.7) * (A / (j - 1))) :=
        mul_le_mul hθ hT hT0 (div_pos one_pos (by linarith)).le
    _ ≤ A / j := by
        rw [one_div_mul_eq_div, ← mul_div_assoc, div_div, div_le_div_iff₀ (by nlinarith) (by linarith)]
        have : (2 * j - 6.7) * j ≤ (j - 1) * (2 * j - 3) := by nlinarith
        nlinarith

set_option maxHeartbeats 1600000 in
/-- **Lemma 4**, the induction step. -/
theorem DD_step (hA : 1000 * K ≤ A) (hj : 200 ≤ j) (ih : ∀ i < j, 1 ≤ i → DD A i) : DD A j := by
  have hjR : (200 : ℝ) ≤ j := by exact_mod_cast hj
  have hA0 : 0 ≤ A := by linarith
  set δ : ℝ := A / (j - 1) with hδ
  have hδ0 : 0 ≤ δ := div_nonneg hA0 (by linarith)
  have cast1 : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have cast2 : ((j - 2 : ℕ) : ℝ) = j - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have cast3 : ((j - 3 : ℕ) : ℝ) = j - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have cast4 : ((j - 4 : ℕ) : ℝ) = j - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
  have d1 := ih (j - 1) (by omega) (by omega)
  have d2 := ih (j - 2) (by omega) (by omega)
  have d3 := ih (j - 3) (by omega) (by omega)
  have d4 := ih (j - 4) (by omega) (by omega)
  have e1 := EE_of_DD (j := j - 3) hK1 hK hA0 (by omega) (by rw [show j - 3 + 1 = j - 2 by omega]; exact d2) d3
  have e2 := EE_of_DD (j := j - 4) hK1 hK hA0 (by omega) (by rw [show j - 4 + 1 = j - 3 by omega]; exact d3) d4
  rw [show j - 3 + 2 = j - 1 by omega, cast3] at e1
  rw [show j - 4 + 2 = j - 2 by omega, cast4] at e2
  unfold DD at d1 d2
  rw [cast1] at d1
  rw [cast2] at d2
  have x4 : (1 + 1 / (2 * ((j : ℝ) - 2))) * ((A + 9 * K) / (j - 4)) ≤ δ + δ / 10 := by
    have h9 : A + 9 * K ≤ 1.009 * A := by linarith
    have hw : 1 + 1 / (2 * ((j : ℝ) - 2)) ≤ 1.003 := by
      have : 1 / (2 * ((j : ℝ) - 2)) ≤ 1 / 396 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have : (1 : ℝ) / 396 ≤ 0.003 := by norm_num
      linarith
    have h1 : (A + 9 * K) / ((j : ℝ) - 4) ≤ 1.03 * δ := by
      rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc _ ≤ 1.003 * (1.03 * δ) := mul_le_mul hw h1 (div_nonneg (by linarith) (by linarith)) (by norm_num)
      _ ≤ _ := by linarith
  have hw1 : 1 ≤ 1 + 1 / (2 * ((j : ℝ) - 2)) := by
    have : 0 ≤ 1 / (2 * ((j : ℝ) - 2)) := (div_pos one_pos (by linarith)).le
    linarith
  have x3 : (A + 9 * K) / ((j : ℝ) - 3) ≤ δ + δ / 10 := by
    have h0 : 0 ≤ (A + 9 * K) / ((j : ℝ) - 4) := div_nonneg (by linarith) (by linarith)
    have h1 : (A + 9 * K) / ((j : ℝ) - 3) ≤ (A + 9 * K) / (j - 4) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    nlinarith
  have x2 : (1 + 1 / (2 * ((j : ℝ) - 2))) * (A / (j - 2)) ≤ δ + δ / 10 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) x4
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  -- the case `a ≤ b`
  have key : ∀ a b ρ, 2 ≤ a → a ≤ b → Big ρ → a + b + ρ.sum = j →
      |rT (a ::ₘ b ::ₘ ρ) - rT ((a + b) ::ₘ ρ)| ≤ A / j := by
    intro a b ρ ha hab hρ hs
    have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hsR : (a : ℝ) + b + ρ.sum = j := by rw [← hs, Nat.cast_add, Nat.cast_add]
    rw [merge_diff ha hab hρ.val, abs_mul, abs_of_pos (theta_pos (by omega)), hs]
    have t1 := abs_map_sum_le (ρ := ρ) (u := fun c => rT ((a + c - 1) ::ₘ b ::ₘ ρ.erase c) -
        rT ((a + b + c - 1) ::ₘ ρ.erase c)) (B := δ) (by
      intro c hc
      have h1 := hρ c hc
      have h2 := sum_erase hc
      have := d1 (a + c - 1) b (ρ.erase c) (by omega) (by omega) (hρ.erase c) (by omega)
      rwa [show a + c - 1 + b = a + b + c - 1 by omega] at this)
    have t2 : |∑ i ∈ Ico 1 (a - 1), (rT (i ::ₘ (a - 1 - i) ::ₘ b ::ₘ ρ) - rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ))| ≤
        (Ico 1 (a - 1)).card * δ + (2 : ℕ) * (δ / 10) := by
      refine abs_sum_le_exc (by linarith) {1, a - 2} card_le_two fun i hi => ?_
      rw [mem_Ico] at hi
      split
      · rename_i h
        rw [mem_insert, mem_singleton] at h
        by_cases hi1 : i = 1
        · subst hi1
          have v1 : Val ((a - 1 - 1) ::ₘ b ::ₘ ρ) := val_cons.2 ⟨by omega, val_cons.2 ⟨by omega, hρ.val⟩⟩
          have v2 : Val ((a + b - 1 - 1) ::ₘ ρ) := val_cons.2 ⟨by omega, hρ.val⟩
          have s1 : ((a - 1 - 1) ::ₘ b ::ₘ ρ).sum = j - 2 := by rw [Multiset.sum_cons, Multiset.sum_cons]; omega
          have s2 : ((a + b - 1 - 1) ::ₘ ρ).sum = j - 2 := by rw [Multiset.sum_cons]; omega
          rw [rT_ones v1 Multiset.cons_ne_zero, rT_ones v2 Multiset.cons_ne_zero, s1, s2, cast2, ← mul_sub, abs_mul,
            abs_of_nonneg (by linarith : 0 ≤ 1 + 1 / (2 * ((j : ℝ) - 2)))]
          rcases Nat.lt_or_ge a 4 with h4 | h4
          · have h3 : a = 3 := by omega
            subst h3
            have := e2 b ρ (by omega) hρ (by omega) (by omega)
            rw [show 3 + b - 1 - 1 = b + 1 by omega]
            exact (mul_le_mul_of_nonneg_left this (by linarith)).trans x4
          · have := d2 (a - 1 - 1) b ρ (by omega) (by omega) hρ (by omega)
            rw [show a - 1 - 1 + b = a + b - 1 - 1 by omega] at this
            exact (mul_le_mul_of_nonneg_left this (by linarith)).trans x2
        · have h2 : i = a - 2 := by tauto
          have := e1 b (i ::ₘ ρ) (by omega) (big_cons.2 ⟨by omega, hρ⟩) (by omega) (by rw [Multiset.sum_cons]; omega)
          rw [show a - 1 - i = 1 by omega, show a + b - 1 - i = b + 1 by omega, Multiset.cons_swap i 1,
            Multiset.cons_swap i b, Multiset.cons_swap i (b + 1)]
          exact this.trans x3
      · rename_i h
        rw [mem_insert, mem_singleton, not_or] at h
        have := d1 (a - 1 - i) b (i ::ₘ ρ) (by omega) (by omega) (big_cons.2 ⟨by omega, hρ⟩)
          (by rw [Multiset.sum_cons]; omega)
        rw [show a + b - 1 - i = a - 1 - i + b by omega, Multiset.cons_swap i (a - 1 - i), Multiset.cons_swap i b,
          Multiset.cons_swap i (a - 1 - i + b)]
        exact this
    have t4 : |∑ i ∈ (Ico a (a + b - 1)).erase b, (rT ((a + b - 1) ::ₘ ρ) - rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ))| ≤
        ((Ico a (a + b - 1)).erase b).card * δ + (1 : ℕ) * (δ / 10) := by
      refine abs_sum_le_exc (by linarith) {a + b - 2} (card_singleton _).le fun i hi => ?_
      obtain ⟨hib, hi⟩ := mem_erase.1 hi
      rw [mem_Ico] at hi
      split
      · rename_i h
        rw [mem_singleton] at h
        have := e1 i ρ (by omega) hρ (by omega) (by omega)
        rw [show a + b - 1 - i = 1 by omega, show a + b - 1 = i + 1 by omega, Multiset.cons_swap, abs_sub_comm]
        exact this.trans x3
      · rename_i h
        rw [mem_singleton] at h
        have := d1 i (a + b - 1 - i) ρ (by omega) (by omega) hρ (by omega)
        rwa [show i + (a + b - 1 - i) = a + b - 1 by omega, abs_sub_comm] at this
    have hcard2 : (((Ico a (a + b - 1)).erase b).card : ℝ) = b - 2 := by
      rw [card_erase_of_mem (mem_Ico.2 ⟨hab, by omega⟩), Nat.card_Ico, show a + b - 1 - a - 1 = b - 2 by omega,
        Nat.cast_sub (by omega)]
      norm_num
    have hcard1 : ((Ico 1 (a - 1)).card : ℝ) = a - 2 := by
      rw [Nat.card_Ico, Nat.sub_sub, Nat.cast_sub ha]; norm_num
    rw [hcard1] at t2
    rw [hcard2] at t4
    push_cast at t2 t4
    have t23 : |∑ i ∈ Ico 1 (a - 1), (rT (i ::ₘ (a - 1 - i) ::ₘ b ::ₘ ρ) - rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ))| +
        |((a : ℝ) - 3) * (rT ((a - 1) ::ₘ b ::ₘ ρ) - rT ((a + b - 1) ::ₘ ρ))| ≤ (2 * a - 9 / 2 + 1 / 2) * δ + δ + 2 / 10 * δ := by
      rcases Nat.lt_or_ge a 3 with h3 | h3
      · have h2 : a = 2 := by omega
        subst h2
        have := e1 b ρ (by omega) hρ (by omega) (by omega)
        rw [show Ico 1 (2 - 1) = ∅ from rfl, sum_empty, abs_zero, abs_mul, show 2 + b - 1 = b + 1 by omega]
        have h' : |((2 : ℕ) : ℝ) - 3| = 1 := by norm_num
        rw [h', zero_add, one_mul]
        refine (this.trans x3).trans ?_
        push_cast
        linarith
      · have := d1 (a - 1) b ρ (by omega) (by omega) hρ (by omega)
        rw [show a - 1 + b = a + b - 1 by omega] at this
        have h3R : (3 : ℝ) ≤ a := by exact_mod_cast h3
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - 3)]
        have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ a - 3)
        have e : A / ((j : ℝ) - 1) = δ := rfl
        rw [e] at this
        linarith
    have hsum := (abs_add_le ((ρ.map fun c : ℕ => 2 * (c : ℝ) * (rT ((a + c - 1) ::ₘ b ::ₘ ρ.erase c) -
          rT ((a + b + c - 1) ::ₘ ρ.erase c))).sum +
        ∑ i ∈ Ico 1 (a - 1), (rT (i ::ₘ (a - 1 - i) ::ₘ b ::ₘ ρ) - rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ)) +
        ((a : ℝ) - 3) * (rT ((a - 1) ::ₘ b ::ₘ ρ) - rT ((a + b - 1) ::ₘ ρ)))
        (∑ i ∈ (Ico a (a + b - 1)).erase b, (rT ((a + b - 1) ::ₘ ρ) - rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ)))).trans
      (add_le_add (abs_add_three _ _ _) t4)
    have hT : |(ρ.map fun c : ℕ => 2 * (c : ℝ) * (rT ((a + c - 1) ::ₘ b ::ₘ ρ.erase c) -
          rT ((a + b + c - 1) ::ₘ ρ.erase c))).sum +
        ∑ i ∈ Ico 1 (a - 1), (rT (i ::ₘ (a - 1 - i) ::ₘ b ::ₘ ρ) - rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ)) +
        ((a : ℝ) - 3) * (rT ((a - 1) ::ₘ b ::ₘ ρ) - rT ((a + b - 1) ::ₘ ρ)) +
        ∑ i ∈ (Ico a (a + b - 1)).erase b, (rT ((a + b - 1) ::ₘ ρ) - rT (i ::ₘ (a + b - 1 - i) ::ₘ ρ))| ≤
        (2 * j - 6.7) * δ := by
      refine hsum.trans ?_
      have e : (2 * (j : ℝ) - 6.7) * δ = 2 * ρ.sum * δ + (2 * a + 2 * b - 6.7) * δ := by rw [← hsR]; ring
      rw [e]
      have hb2 : (2 : ℝ) ≤ b := by linarith
      nlinarith
    exact final_real hjR hA0 (theta_le (by omega)) (abs_nonneg _) hT
  intro a b ρ ha hb hρ hs
  rcases le_total a b with h | h
  · exact key a b ρ ha h hρ hs
  · rw [Multiset.cons_swap, add_comm a b]
    exact key b a ρ hb h hρ (by omega)

/-- **Lemma 4** for the parts at least two. -/
theorem exists_DD : ∃ A : ℝ, 1000 * K ≤ A ∧ ∀ j, 1 ≤ j → DD A j := by
  refine ⟨1000 * K, le_rfl, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases Nat.lt_or_ge j 200 with h | h
    · intro a b ρ ha hb hρ hs
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have h200 : (j : ℝ) ≤ 200 := by exact_mod_cast h.le
      refine (abs_sub_le_of_nonneg (rT_nonneg _) (rT_nonneg _)
        (hK _ (big_cons.2 ⟨ha, big_cons.2 ⟨hb, hρ⟩⟩) Multiset.cons_ne_zero)
        (hK _ (big_cons.2 ⟨by omega, hρ⟩) Multiset.cons_ne_zero)).trans ?_
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    · exact DD_step hK1 hK le_rfl h fun i hi h1 => ih i hi h1

end

end

end HamiltonDecompositions.LH
