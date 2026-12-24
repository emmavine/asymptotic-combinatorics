module

public import HamiltonDecompositions.LemmaHMerge

/-!
# Lemma H: the long types (section 5 of the first written proof)

Instead of the Markov chain of the first written proof, an explicit majorant is propagated from the size `m` to the size `j`:
`m |R(t) - ρ_m| ≤ H 8^ℓ / 4^(j-m) + (j/m) (P (2 - 4^(m-j)) + α c)` for a type `t` of size `j` with `ℓ` parts, `c` of them
equal to one. The vertex is always taken in a smallest part.
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset
open scoped Classical

noncomputable section

variable {t ρ σ : Multiset ℕ} {a b c j m : ℕ}

/-- The number of parts equal to one. -/
def ones (t : Multiset ℕ) : ℕ := t.count 1

theorem ones_cons_one : ones (1 ::ₘ ρ) = ones ρ + 1 := Multiset.count_cons_self _ _
theorem ones_cons_ne (h : a ≠ 1) : ones (a ::ₘ ρ) = ones ρ := Multiset.count_cons_of_ne (fun e => h e.symm) _
theorem ones_big (h : Big t) : ones t = 0 := Multiset.count_eq_zero.2 fun h1 => by have := h 1 h1; omega
theorem big_of_ones (h : Val t) (h0 : ones t = 0) : Big t := fun c hc => by
  have h1 := h c hc
  have : c ≠ 1 := fun e => Multiset.count_eq_zero.1 h0 (e ▸ hc)
  omega
theorem exists_one (h : ones t ≠ 0) : ∃ σ, t = 1 ::ₘ σ :=
  ⟨t.erase 1, (Multiset.cons_erase (by by_contra hc; exact h (Multiset.count_eq_zero.2 hc))).symm⟩

theorem card_le_sum (h : Val t) : Multiset.card t ≤ t.sum := by
  have := Multiset.card_nsmul_le_sum (s := t) (a := 1) h
  simpa using this

theorem ones_le_sum (h : Val t) : ones t ≤ t.sum := (Multiset.count_le_card _ _).trans (card_le_sum h)

section

variable {K A C₁ H : ℝ}

/-- `ρ_j = R((j))` varies slowly. -/
theorem single_diff (hK1 : 1 ≤ K) (hK : ∀ t, Big t → t ≠ 0 → rT t ≤ K) (hA0 : 0 ≤ A) (hD : ∀ j, 1 ≤ j → DD A j) :
    ∀ j, 1 ≤ j → |rT {j + 1} - rT {j}| ≤ (3 * A + 30 * K) / (j + 1 : ℕ) := by
  intro j hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hb1 := hK {j + 1} (by intro c hc; rw [Multiset.mem_singleton] at hc; omega) (Multiset.singleton_ne_zero _)
  rcases Nat.lt_or_ge j 2 with h | h
  · have : j = 1 := by omega
    subst this
    refine (abs_sub_le_of_nonneg (rT_nonneg _) (rT_nonneg _) hb1 (by rw [rT_one]; exact hK1)).trans ?_
    norm_num
    linarith
  · have hb2 := hK {j} (by intro c hc; rw [Multiset.mem_singleton] at hc; omega) (Multiset.singleton_ne_zero _)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hi : 1 ≤ i := by omega
    have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have e := EE_of_DD hK1 hK hA0 hi (hD (i + 1) (by omega)) (hD i hi) (i + 1) 0 (by omega) (by intro c hc; simp at hc)
      (fun h => by omega) (by simp; omega)
    rw [rT_ones (ρ := (i + 1) ::ₘ 0) (by intro c hc; simp at hc; omega) (Multiset.cons_ne_zero)] at e
    have hs : ((i + 1) ::ₘ (0 : Multiset ℕ)).sum = i + 1 := by simp
    rw [hs] at e
    change |(1 + 1 / (2 * ((i + 1 : ℕ) : ℝ))) * rT {i + 1} - rT {i + 1 + 1}| ≤ _ at e
    have fn := rT_nonneg {i + 1}
    have h1 : |rT {i + 1 + 1} - rT {i + 1}| ≤ (A + 9 * K) / i + K / (2 * (i + 1 : ℕ)) := by
      have e2 : rT {i + 1 + 1} - rT {i + 1} = -((1 + 1 / (2 * ((i + 1 : ℕ) : ℝ))) * rT {i + 1} - rT {i + 1 + 1}) +
          rT {i + 1} / (2 * (i + 1 : ℕ)) := by ring
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) ?_)
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right hb2 (by positivity)
    refine h1.trans ?_
    push_cast
    have h2 : (A + 9 * K) / (i : ℝ) ≤ 3 * (A + 9 * K) / (i + 1 + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h3 : K / (2 * ((i : ℝ) + 1)) ≤ 3 * K / (i + 1 + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc _ ≤ 3 * (A + 9 * K) / ((i : ℝ) + 1 + 1) + 3 * K / (i + 1 + 1) := add_le_add h2 h3
      _ = _ := by ring

/-- The bound by the number of parts. -/
theorem base_bound (hK1 : 1 ≤ K) (hK : ∀ t, Big t → t ≠ 0 → rT t ≤ K) (hA0 : 0 ≤ A) (hD : ∀ j, 1 ≤ j → DD A j)
    (hC0 : 0 ≤ C₁) (hC : ∀ j, 1 ≤ j → |rT {j + 1} - rT {j}| ≤ C₁ / (j + 1 : ℕ)) (hH : K + C₁ + A ≤ H) :
    ∀ n : ℕ, ∀ t, Multiset.card t = n → Val t → t ≠ 0 → |rT t - rT {t.sum}| ≤ H * 8 ^ n / t.sum := by
  have hH0 : 0 ≤ H := by linarith
  have single_le : ∀ j, 1 ≤ j → rT {j} ≤ K := by
    intro j hj
    rcases Nat.lt_or_ge j 2 with h | h
    · have : j = 1 := by omega
      subst this; rw [rT_one]; exact hK1
    · exact hK _ (by intro c hc; rw [Multiset.mem_singleton] at hc; omega) (Multiset.singleton_ne_zero _)
  intro n
  induction n with
  | zero => intro t hn _ h0; exact absurd (Multiset.card_eq_zero.1 hn) h0
  | succ n ih =>
    intro t hn ht h0
    have hs := ht.sum_pos h0
    have hsR : (1 : ℝ) ≤ t.sum := by exact_mod_cast hs
    have h8 : (1 : ℝ) ≤ 8 ^ n := one_le_pow₀ (by norm_num)
    have hH8 : H ≤ H * 8 ^ n := le_mul_of_one_le_right hH0 h8
    by_cases h1 : ones t = 0
    · have hb := big_of_ones ht h1
      obtain ⟨a, σ, rfl⟩ := exists_cons h0
      obtain ⟨ha, hσ⟩ := big_cons.1 hb
      by_cases h0' : σ = 0
      · subst h0'
        have : (a ::ₘ (0 : Multiset ℕ)).sum = a := by simp
        rw [this]
        change |rT {a} - rT {a}| ≤ _
        rw [sub_self, abs_zero]
        positivity
      · obtain ⟨b, τ, rfl⟩ := exists_cons h0'
        obtain ⟨hb', hτ⟩ := big_cons.1 hσ
        have hsum : (a ::ₘ b ::ₘ τ).sum = a + b + τ.sum := by rw [Multiset.sum_cons, Multiset.sum_cons, add_assoc]
        have hsum' : ((a + b) ::ₘ τ).sum = a + b + τ.sum := Multiset.sum_cons _ _
        have e1 := hD (a + b + τ.sum) (by omega) a b τ ha hb' hτ rfl
        have e2 := ih ((a + b) ::ₘ τ) (by simp at hn ⊢; omega) (val_cons.2 ⟨by omega, hτ.val⟩) Multiset.cons_ne_zero
        rw [hsum'] at e2
        rw [hsum] at hsR ⊢
        have e3 : rT (a ::ₘ b ::ₘ τ) - rT {a + b + τ.sum} = (rT (a ::ₘ b ::ₘ τ) - rT ((a + b) ::ₘ τ)) +
            (rT ((a + b) ::ₘ τ) - rT {a + b + τ.sum}) := by ring
        rw [e3]
        refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        rw [pow_succ]
        nlinarith
    · obtain ⟨σ, rfl⟩ := exists_one h1
      obtain ⟨_, hσ⟩ := val_cons.1 ht
      by_cases h0' : σ = 0
      · subst h0'
        have : (1 ::ₘ (0 : Multiset ℕ)).sum = 1 := by simp
        rw [this]
        change |rT {1} - rT {1}| ≤ _
        rw [sub_self, abs_zero]
        positivity
      · have hσs := hσ.sum_pos h0'
        have e2 := ih σ (by simpa using hn) hσ h0'
        have e1 := hC σ.sum hσs
        have hr := single_le σ.sum hσs
        have hsum : (1 ::ₘ σ).sum = σ.sum + 1 := by rw [Multiset.sum_cons, add_comm]
        rw [hsum, rT_ones hσ h0']
        obtain ⟨x, hx⟩ : ∃ x : ℝ, x = σ.sum := ⟨_, rfl⟩
        have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast hσs
        have hx2 : ((σ.sum + 1 : ℕ) : ℝ) = x + 1 := by rw [Nat.cast_add, Nat.cast_one, hx]
        rw [hx2] at e1 ⊢
        rw [← hx] at e2 ⊢
        have fn := rT_nonneg σ
        have fup : rT σ ≤ K + H * 8 ^ n / x := by have := (abs_le.1 e2).2; linarith
        have e3 : (1 + 1 / (2 * x)) * rT σ - rT {σ.sum + 1} = (rT σ - rT {σ.sum}) + rT σ / (2 * x) +
            -(rT {σ.sum + 1} - rT {σ.sum}) := by ring
        rw [e3]
        have e4 : |rT σ / (2 * x)| ≤ (K + H * 8 ^ n / x) / (2 * x) := by
          rw [abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right fup (by positivity)
        refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add e2 e4)
          ((abs_neg _).le.trans e1)).trans ?_)
        obtain ⟨y, hy⟩ : ∃ y, y = H * 8 ^ n := ⟨_, rfl⟩
        rw [pow_succ, ← mul_assoc, ← hy]
        have hyH : H ≤ y := by rw [hy]; exact hH8
        have hy0 : 0 ≤ y := by linarith
        have q1 : y / x ≤ 2 * y / (x + 1) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have q2 : (K + y / x) / (2 * x) ≤ (K + y) / (x + 1) := by
          have : y / x ≤ y := div_le_self hy0 hx1
          refine div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
        calc y / x + (K + y / x) / (2 * x) + C₁ / (x + 1) ≤ 2 * y / (x + 1) + (K + y) / (x + 1) + C₁ / (x + 1) := by
              linarith
          _ = (3 * y + K + C₁) / (x + 1) := by ring
          _ ≤ y * 8 / (x + 1) := div_le_div_of_nonneg_right (by linarith) (by linarith)

end

/-! ## The majorant -/

/-- The linear operator of the recursion, on a difference with a constant. -/
theorem Phi_sub (f : Multiset ℕ → ℝ) (ha : 2 ≤ a) (r : ℝ) :
    Phi f a ρ - (2 * (a + ρ.sum) - 3) * r = Phi (fun t => f t - r) a ρ := by
  unfold Phi
  rw [map_sub_sum, sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Multiset.sum_map_mul_right,
    Multiset.sum_map_mul_left, Nat.sub_sub, Nat.cast_sub ha, ← Nat.cast_multiset_sum ρ]
  push_cast
  ring

/-- Bound of the operator from the bounds of the children. -/
theorem Phi_abs_le {F : Multiset ℕ → ℝ} {B₁ B₂ B₃ η : ℝ} (ha : 2 ≤ a) (hη : 0 ≤ η)
    (h1 : ∀ c ∈ ρ, |F ((a + c - 1) ::ₘ ρ.erase c)| ≤ B₁) (h2 : |F ((a - 1) ::ₘ ρ)| ≤ B₂ + if a = 2 then η else 0)
    (h3 : ∀ i ∈ Ico 1 (a - 1), |F (i ::ₘ (a - 1 - i) ::ₘ ρ)| ≤ if i ∈ ({1, a - 2} : Finset ℕ) then B₃ + 2 * η else B₃) :
    |Phi F a ρ| ≤ 2 * ρ.sum * B₁ + (a - 1) * B₂ + (a - 2) * B₃ + 5 * η := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have e1 := abs_map_sum_le (ρ := ρ) (u := fun c => F ((a + c - 1) ::ₘ ρ.erase c)) h1
  have e2 : |((a : ℝ) - 1) * F ((a - 1) ::ₘ ρ)| ≤ (a - 1) * B₂ + η := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - 1)]
    by_cases h : a = 2
    · rw [if_pos h] at h2
      have : (a : ℝ) - 1 = 1 := by rw [h]; norm_num
      rw [this]; linarith
    · rw [if_neg h, add_zero] at h2
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a - 1)
      linarith
  have e3 := abs_sum_le_exc (by linarith : 0 ≤ 2 * η) {1, a - 2} card_le_two h3
  rw [Nat.card_Ico, Nat.sub_sub, Nat.cast_sub ha] at e3
  push_cast at e3
  unfold Phi
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add e1 e2) e3).trans ?_)
  norm_num
  linarith

/-- A smallest part. -/
theorem exists_min_part (h0 : t ≠ 0) : ∃ a ρ, t = a ::ₘ ρ ∧ Multiset.card t * a ≤ t.sum := by
  have hne : t.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
    exact ⟨a, Multiset.mem_toFinset.2 ha⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image t.toFinset id hne
  rw [Multiset.mem_toFinset] at ha
  refine ⟨a, t.erase a, (Multiset.cons_erase ha).symm, ?_⟩
  have := Multiset.card_nsmul_le_sum (s := t) (a := a) fun c hc => hmin c (Multiset.mem_toFinset.2 hc)
  simpa using this

/-- The growth of `8^ℓ` when the vertex is in a smallest part. -/
theorem growth (n : ℕ) {a J : ℝ} (ha : 2 ≤ a) (haJ : a ≤ J) (hn : (n + 1) * a ≤ J) :
    2 * (J - a) * 8 ^ n + (a - 1) * 8 ^ (n + 1) + (a - 2) * 8 ^ (n + 2) ≤
      (2 * J - 3) * (8 ^ (n + 1) / 4 + 8 ^ 42) := by
  have h8 : (0 : ℝ) < 8 ^ n := by positivity
  have e1 : (8 : ℝ) ^ (n + 1) = 8 * 8 ^ n := by ring
  have e2 : (8 : ℝ) ^ (n + 2) = 64 * 8 ^ n := by ring
  rw [e1, e2]
  have h41 : (0 : ℝ) < 8 ^ 42 := by positivity
  rcases Nat.lt_or_ge n 40 with h | h
  · have hle : (8 : ℝ) ^ n ≤ 8 ^ 39 := pow_le_pow_right₀ (by norm_num) (by omega)
    have e3 : (8 : ℝ) ^ 42 = 512 * 8 ^ 39 := by norm_num
    have : 2 * (J - a) * 8 ^ n + (a - 1) * (8 * 8 ^ n) + (a - 2) * (64 * 8 ^ n) ≤ 72 * J * 8 ^ n := by nlinarith
    have h2 : 72 * J * 8 ^ n ≤ 72 * J * 8 ^ 39 := mul_le_mul_of_nonneg_left hle (by linarith)
    have h3 : 72 * J * 8 ^ 39 ≤ (2 * J - 3) * 8 ^ 42 + (2 * J - 3) * (8 * 8 ^ n / 4) := by
      rw [e3]
      have h39 : (0 : ℝ) < 8 ^ 39 := by positivity
      have : 0 ≤ (2 * J - 3) * (8 * 8 ^ n / 4) := by
        have : 0 ≤ 2 * J - 3 := by linarith
        positivity
      nlinarith
    linarith
  · have hn' : (40 : ℝ) ≤ n := by exact_mod_cast h
    have h41a : 41 * a ≤ J := by nlinarith
    have : 0 ≤ (2 * J - 3) * 8 ^ 42 := mul_nonneg (by linarith) h41.le
    nlinarith

set_option maxHeartbeats 4000000 in
theorem majorant {K H P : ℝ} (hK1 : 1 ≤ K) (hH0 : 0 ≤ H) (hP : 2 * H * 8 ^ 42 + 6 * K ≤ P) (hm : 1 ≤ m)
    (hr0 : 0 ≤ rT {m}) (hr : rT {m} ≤ K)
    (hbase : ∀ t, Val t → t.sum = m → |rT t - rT {m}| ≤ H * 8 ^ (Multiset.card t) / m) :
    ∀ d t, Val t → t.sum = m + d → |rT t - rT {m}| ≤
      (H * 8 ^ (Multiset.card t) / 4 ^ d + ((m + d : ℕ) : ℝ) / m * (P * (2 - 1 / 4 ^ d) + K * ones t)) / m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hK0 : 0 < K := by linarith
  have hP0 : 0 ≤ P := by have : 0 ≤ 2 * H * 8 ^ 42 := by positivity
                         linarith
  intro d
  induction d with
  | zero =>
    intro t ht hs
    refine (hbase t ht (by simpa using hs)).trans (div_le_div_of_nonneg_right ?_ hm0.le)
    rw [pow_zero, div_one, add_zero, div_self hm0.ne', one_mul]
    have : (0 : ℝ) ≤ K * ones t := by positivity
    norm_num
    linarith
  | succ d ih =>
    intro t ht hs
    have h0 : t ≠ 0 := ne_zero_of_sum (by omega)
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((m + d : ℕ) : ℝ) := ⟨_, rfl⟩
    have hxm : (m : ℝ) ≤ x := by rw [hx]; exact_mod_cast Nat.le_add_right _ _
    have hx00 : 0 < x := by linarith
    have hx1 : ((m + (d + 1) : ℕ) : ℝ) = x + 1 := by rw [hx]; push_cast; ring
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 / 4 ^ d := ⟨_, rfl⟩
    have hg0 : 0 < g := by rw [hg]; positivity
    have hg1 : g ≤ 1 := by
      rw [hg, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have hg' : (1 : ℝ) / 4 ^ (d + 1) = g / 4 := by rw [hg, pow_succ]; field_simp
    have ih' : ∀ t, Val t → t.sum = m + d → |rT t - rT {m}| ≤
        (H * 8 ^ (Multiset.card t) * g + x / m * (P * (2 - g) + K * ones t)) / m := by
      intro t ht hs
      have := ih t ht hs
      rwa [← hx, ← hg, div_eq_mul_one_div (H * 8 ^ (Multiset.card t)), ← hg] at this
    rw [hx1, hg', div_eq_mul_one_div (H * 8 ^ (Multiset.card t)), hg']
    by_cases h1 : ones t = 0
    · have hb := big_of_ones ht h1
      obtain ⟨a, ρ, rfl, hmin⟩ := exists_min_part h0
      obtain ⟨ha, hρ⟩ := big_cons.1 hb
      rw [Multiset.sum_cons] at hs
      have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
      obtain ⟨n, hn⟩ : ∃ n, n = Multiset.card ρ := ⟨_, rfl⟩
      have hcard : Multiset.card (a ::ₘ ρ) = n + 1 := by rw [Multiset.card_cons, hn]
      rw [hcard] at hmin ⊢
      rw [h1, Nat.cast_zero, mul_zero, add_zero]
      have hJ : (a : ℝ) + ρ.sum = x + 1 := by
        rw [← hx1, ← hs, Nat.cast_add]
      have hj2 : 2 ≤ a + ρ.sum := by omega
      have hη : 0 ≤ x / m * K / m := by positivity
      -- the bounds of the children
      have key := Phi_abs_le (F := fun t => rT t - rT {m}) (ρ := ρ) (a := a)
        (B₁ := (H * 8 ^ n * g + x / m * (P * (2 - g))) / m)
        (B₂ := (H * 8 ^ (n + 1) * g + x / m * (P * (2 - g))) / m)
        (B₃ := (H * 8 ^ (n + 2) * g + x / m * (P * (2 - g))) / m) (η := x / m * K / m) ha hη
        (fun c hc => by
          have h2 := hρ c hc
          have h3 := sum_erase hc
          have := ih' ((a + c - 1) ::ₘ ρ.erase c) (val_cons.2 ⟨by omega, (hρ.erase c).val⟩)
            (by rw [Multiset.sum_cons]; omega)
          rwa [ones_big (big_cons.2 ⟨by omega, hρ.erase c⟩), Nat.cast_zero, mul_zero, add_zero, Multiset.card_cons,
            Multiset.card_erase_add_one hc, ← hn] at this)
        (by
          have := ih' ((a - 1) ::ₘ ρ) (val_cons.2 ⟨by omega, hρ.val⟩) (by rw [Multiset.sum_cons]; omega)
          rw [Multiset.card_cons, ← hn] at this
          refine this.trans (le_of_eq ?_)
          split
          · rename_i h
            rw [h, show 2 - 1 = 1 from rfl, ones_cons_one, ones_big hρ]
            push_cast; ring
          · rw [ones_big (big_cons.2 ⟨by omega, hρ⟩)]
            push_cast; ring)
        (fun i hi => by
          rw [mem_Ico] at hi
          have := ih' (i ::ₘ (a - 1 - i) ::ₘ ρ) (val_cons.2 ⟨hi.1, val_cons.2 ⟨by omega, hρ.val⟩⟩)
            (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega)
          rw [Multiset.card_cons, Multiset.card_cons, ← hn] at this
          refine this.trans ?_
          split
          · have h2 : ones (i ::ₘ (a - 1 - i) ::ₘ ρ) ≤ 2 := by
              unfold ones
              rw [Multiset.count_cons, Multiset.count_cons]
              have := ones_big hρ
              unfold ones at this
              rw [this]
              split <;> split <;> omega
            have h2R : (ones (i ::ₘ (a - 1 - i) ::ₘ ρ) : ℝ) ≤ 2 := by exact_mod_cast h2
            have : K * ones (i ::ₘ (a - 1 - i) ::ₘ ρ) ≤ K * 2 := mul_le_mul_of_nonneg_left h2R (by linarith)
            have h4 : x / m * (P * (2 - g) + K * ones (i ::ₘ (a - 1 - i) ::ₘ ρ)) ≤ x / m * (P * (2 - g) + K * 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            refine (div_le_div_of_nonneg_right (add_le_add_right h4 _) hm0.le).trans (le_of_eq ?_)
            ring
          · rename_i h
            rw [mem_insert, mem_singleton, not_or] at h
            rw [ones_big (big_cons.2 ⟨by omega, big_cons.2 ⟨by omega, hρ⟩⟩)]
            push_cast
            rw [mul_zero, add_zero])
      have hsub := Phi_sub (ρ := ρ) (a := a) rT ha (rT {m})
      rw [hJ] at hsub
      rw [← hsub] at key
      have hrec := rT_rec (by omega : 1 ≤ a) hρ.val hj2
      have hθ0 := theta_pos hj2
      have hθ1 := theta_le hj2
      have hθ2 := theta_mul hj2
      have hcast : ((a + ρ.sum : ℕ) : ℝ) = x + 1 := by rw [Nat.cast_add, hJ]
      rw [hcast] at hθ1 hθ2
      obtain ⟨θ, hθ⟩ : ∃ θ, θ = theta (a + ρ.sum) := ⟨_, rfl⟩
      rw [← hθ] at hrec hθ0 hθ1 hθ2
      have hx0 : (1 : ℝ) ≤ x := by linarith
      have hρs : (ρ.sum : ℝ) = x + 1 - a := by linarith
      have hgr := growth n haR (by have := Nat.cast_nonneg (α := ℝ) ρ.sum; linarith : (a : ℝ) ≤ x + 1) (by
        have : ((n + 1) * a : ℕ) ≤ a + ρ.sum := by rw [Multiset.sum_cons] at hmin; exact hmin
        rw [← hJ]; exact_mod_cast this)
      rw [hρs] at key
      obtain ⟨Y, hY⟩ : ∃ Y, Y = Phi rT a ρ - (2 * (x + 1) - 3) * rT {m} := ⟨_, rfl⟩
      rw [← hY] at key
      have hfin : rT (a ::ₘ ρ) - rT {m} = θ * Y - rT {m} / (2 * (x + 1) - 2) ^ 2 := by
        rw [hrec, hY]
        have : θ * ((2 * (x + 1) - 3) * rT {m}) = (1 - 1 / (2 * (x + 1) - 2) ^ 2) * rT {m} := by
          rw [← mul_assoc, hθ2]
        rw [mul_sub, this]; ring
      rw [hfin]
      -- the bound of `|Y|`
      have hYb : |Y| * m ≤ (2 * (x + 1) - 3) * (H * g * (8 ^ (n + 1) / 4 + 8 ^ 42) + x / m * (P * (2 - g))) +
          5 * (x / m * K) := by
        have e1 : (2 * (x + 1 - a) * ((H * 8 ^ n * g + x / m * (P * (2 - g))) / m) +
            (a - 1) * ((H * 8 ^ (n + 1) * g + x / m * (P * (2 - g))) / m) +
            (a - 2) * ((H * 8 ^ (n + 2) * g + x / m * (P * (2 - g))) / m) + 5 * (x / m * K / m)) * m =
            H * g * (2 * (x + 1 - a) * 8 ^ n + (a - 1) * 8 ^ (n + 1) + (a - 2) * 8 ^ (n + 2)) +
              (2 * (x + 1) - 3) * (x / m * (P * (2 - g))) + 5 * (x / m * K) := by
          field_simp
          ring
        have e2 := mul_le_mul_of_nonneg_right key hm0.le
        rw [e1] at e2
        have e3 := mul_le_mul_of_nonneg_left hgr (by positivity : 0 ≤ H * g)
        linarith
      have h2x : 0 < 2 * (x + 1) - 3 := by linarith
      have hθY : |θ * Y| * m ≤ H * g * (8 ^ (n + 1) / 4 + 8 ^ 42) + x / m * (P * (2 - g)) + 5 * (K / m) := by
        rw [abs_mul, abs_of_pos hθ0, mul_assoc]
        refine (mul_le_mul hθ1 hYb (by positivity) (by positivity)).trans ?_
        rw [mul_add, ← mul_assoc, one_div_mul_cancel h2x.ne', one_mul]
        have : 1 / (2 * (x + 1) - 3) * (5 * (x / m * K)) ≤ 5 * (K / m) := by
          rw [one_div_mul_eq_div, div_le_iff₀ h2x]
          have : 0 ≤ K / m := by positivity
          have e : 5 * (x / m * K) = 5 * (K / m) * x := by ring
          rw [e]
          nlinarith
        linarith
      have hr2 : |rT {m} / (2 * (x + 1) - 2) ^ 2| * m ≤ K / m := by
        rw [abs_of_nonneg (by positivity), show 2 * (x + 1) - 2 = 2 * x by ring, div_mul_eq_mul_div,
          div_le_div_iff₀ (by positivity) hm0]
        have : (m : ℝ) * m ≤ x * x := mul_le_mul hxm hxm hm0.le (by linarith)
        nlinarith
      rw [le_div_iff₀ hm0]
      have htri := abs_sub (θ * Y) (rT {m} / (2 * (x + 1) - 2) ^ 2)
      refine (mul_le_mul_of_nonneg_right htri hm0.le).trans ?_
      rw [add_mul]
      refine (add_le_add hθY hr2).trans ?_
      have hxm1 : 1 ≤ x / m := by rw [le_div_iff₀ hm0]; linarith
      have s1 : H * g * 8 ^ 42 ≤ x / m * (P * (3 / 4 * g)) := by
        have : 2 * H * 8 ^ 42 ≤ P := by linarith
        have h1 : H * g * 8 ^ 42 ≤ P * (3 / 4 * g) := by nlinarith
        have h2 : P * (3 / 4 * g) ≤ x / m * (P * (3 / 4 * g)) := le_mul_of_one_le_left (by positivity) hxm1
        linarith
      have s2 : 6 * (K / m) ≤ 1 / m * (P * (2 - g / 4)) := by
        have h6 : 6 * K ≤ P := by have : 0 ≤ 2 * H * 8 ^ 42 := by positivity
                                  linarith
        have : 6 * K ≤ P * (2 - g / 4) := by nlinarith
        calc 6 * (K / m) = 1 / m * (6 * K) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
      have s3 : (x + 1) / m * (P * (2 - g / 4)) = x / m * (P * (2 - g)) + x / m * (P * (3 / 4 * g)) +
          1 / m * (P * (2 - g / 4)) := by ring
      rw [s3]
      linarith
    · obtain ⟨σ, rfl⟩ := exists_one h1
      obtain ⟨_, hσ⟩ := val_cons.1 ht
      rw [Multiset.sum_cons] at hs
      have hσs : σ.sum = m + d := by omega
      have h0' : σ ≠ 0 := ne_zero_of_sum (by omega)
      have e2 := ih' σ hσ hσs
      rw [rT_ones hσ h0', hσs, ← hx, ones_cons_one, Multiset.card_cons]
      have hx0 : (1 : ℝ) ≤ x := by linarith
      obtain ⟨n, hn⟩ : ∃ n, n = Multiset.card σ := ⟨_, rfl⟩
      obtain ⟨o, ho⟩ : ∃ o : ℝ, o = ones σ := ⟨_, rfl⟩
      have ho0 : 0 ≤ o := by rw [ho]; positivity
      rw [← hn, ← ho] at e2
      rw [← hn]
      push_cast
      rw [← ho]
      have e3 : (1 + 1 / (2 * x)) * rT σ - rT {m} = (1 + 1 / (2 * x)) * (rT σ - rT {m}) + rT {m} / (2 * x) := by ring
      rw [e3]
      have hw : 0 < 1 + 1 / (2 * x) := by positivity
      have hw2 : 1 + 1 / (2 * x) ≤ 2 := by
        have : 1 / (2 * x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hw, abs_of_nonneg (by positivity : 0 ≤ rT {m} / (2 * x))]
      refine (add_le_add (mul_le_mul_of_nonneg_left e2 hw.le) (div_le_div_of_nonneg_right hr (by positivity))).trans ?_
      rw [le_div_iff₀ hm0, add_mul, mul_div_assoc', div_mul_cancel₀ _ hm0.ne']
      have s1 : (1 + 1 / (2 * x)) * (H * 8 ^ n * g) ≤ H * 8 ^ (n + 1) * (g / 4) := by
        have : 0 ≤ H * 8 ^ n * g := by positivity
        rw [pow_succ]
        nlinarith
      have s2 : (1 + 1 / (2 * x)) * (x / m * (P * (2 - g) + K * o)) ≤ (x + 1) / m * (P * (2 - g / 4) + K * o) := by
        have e : (1 + 1 / (2 * x)) * (x / m * (P * (2 - g) + K * o)) = (x + 1 / 2) / m * (P * (2 - g) + K * o) := by
          field_simp
        rw [e]
        refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) hm0.le) ?_ ?_ (by positivity)
        · nlinarith
        · have : 0 ≤ P * (2 - g) := mul_nonneg hP0 (by linarith)
          positivity
      have s3 : K / (2 * x) * m ≤ (x + 1) / m * K := by
        have h1 : K / (2 * x) * m ≤ K := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        have h2 : 1 ≤ (x + 1) / m := by rw [le_div_iff₀ hm0]; linarith
        nlinarith
      rw [mul_add]
      calc _ ≤ H * 8 ^ (n + 1) * (g / 4) + (x + 1) / m * (P * (2 - g / 4) + K * o) + (x + 1) / m * K := by linarith
        _ = _ := by ring

end

end HamiltonDecompositions.LH
