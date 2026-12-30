module

public import Decomp.Place.Virtual
public import Decomp.Place.Host

@[expose] public section

/-!
# The sizes of the levels: layouts with all the required conditions exist

`Ks` is the number of stages of a part (`K` for one part, `K / 2` for two parts); each part has exactly one short level.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset Filter Topology Decomp.Sector

noncomputable section

/-- The size of a class. -/
def uOf (T Ks M : ℕ) : ℕ := (M + 30 * 3 ^ T * Ks - 1) / (30 * 3 ^ T * Ks)

/-- The defect of the short level. -/
def tOf (T Ks M : ℕ) : ℕ := 30 * 3 ^ T * Ks * uOf T Ks M - M

lemma size_eq {T Ks M : ℕ} (hK : 1 ≤ Ks) : M + tOf T Ks M = 30 * 3 ^ T * Ks * uOf T Ks M ∧ tOf T Ks M < 30 * 3 ^ T * Ks := by
  have q : 0 < 30 * 3 ^ T * Ks := by positivity
  have h1 := Nat.div_add_mod (M + 30 * 3 ^ T * Ks - 1) (30 * 3 ^ T * Ks)
  have h2 := Nat.mod_lt (M + 30 * 3 ^ T * Ks - 1) q
  unfold tOf uOf
  set Q := 30 * 3 ^ T * Ks
  set z := (M + Q - 1) / Q
  omega

set_option maxHeartbeats 1000000 in
/-- **The sizes**, for `K ≍ n ^ κ` stages and at most `n ^ (κ / 10)` windows. -/
theorem sizes (T : ℕ) {a κ : ℝ} (ha1 : a ≤ 1 / 4) (hκ : 0 < κ) (hκa : κ < a / 1000) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Ks M : ℕ, 1 ≤ Ks → (Ks : ℝ) ≤ (n : ℝ) ^ κ →
    (n : ℝ) ^ (3 : ℕ) ≤ M →
    2 * tOf T Ks M ≤ uOf T Ks M ∧ tOf T Ks M ≤ n ∧ (2 * tOf T Ks M : ℝ) ≤ (n : ℝ) ^ (a / 10) / 2 ∧ (n : ℝ) ^ (-a / 1000) * M ≤ uOf T Ks M ∧
      (2 ≤ Ks → 30 * 3 ^ T * uOf T Ks M ≤ M) ∧ ∀ r : ℕ, (r : ℝ) ≤ (n : ℝ) ^ (κ / 10) → (n : ℝ) ^ κ ≤ 4 * Ks → (6 * r * 3 ^ T * uOf T Ks M : ℝ) ≤ (n : ℝ) ^ (-(κ / 2)) * M := by
  set c : ℝ := 30 * 3 ^ T with hc
  have c1 : 1 ≤ c := by have : (1 : ℝ) ≤ 3 ^ T := one_le_pow₀ (by norm_num); rw [hc]; linarith
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 ((ev_pow c (show κ < 1 by linarith)).and ((ev_pow (4 * c) (show κ < a / 10 by linarith)).and ((ev_pow c hκa).and
    ((ev_pow 2 (show κ / 10 + -κ < -(κ / 2) by linarith)).and ((eventually_ge_atTop ⌈2 * c ^ 2⌉₊).and (eventually_ge_atTop 2))))))
  refine ⟨n₀, fun n hn Ks M hK hK2 hM => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h₀ n hn
  have n1 : 1 ≤ n := by omega
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast e6
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  have e5 : 2 * c ^ 2 ≤ n := Nat.ceil_le.1 e5
  rw [Real.rpow_one] at e1
  obtain ⟨s1, s2⟩ := size_eq (T := T) (M := M) hK
  set u := uOf T Ks M
  set t := tOf T Ks M
  have k1 : (1 : ℝ) ≤ Ks := by exact_mod_cast hK
  have s1' : (M : ℝ) + t = c * Ks * u := by rw [hc]; exact_mod_cast s1
  have s2' : (t : ℝ) < c * Ks := by rw [hc]; exact_mod_cast s2
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have ck : c * Ks ≤ c * (n : ℝ) ^ κ := mul_le_mul_of_nonneg_left hK2 (by linarith)
  have ck0 : 0 < c * Ks := by positivity
  have ckn : c * Ks ≤ n := ck.trans e1
  have M1 : c * n ≤ M / 2 := by
    have : 2 * c ≤ n := by nlinarith
    have h3 : (n : ℝ) ^ 3 = n * n * n := by ring
    rw [h3] at hM
    nlinarith [mul_pos (show (0 : ℝ) < n by linarith) (show (0 : ℝ) < n by linarith)]
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have cn : (n : ℝ) ≤ c * n := le_mul_of_one_le_left (by linarith) c1
  refine ⟨?_, ?_, by linarith, ?_, fun hK3 => ?_, fun r hr hK4 => ?_⟩
  · have h : (2 : ℝ) * t ≤ u := by
      by_contra q
      rw [not_le] at q
      have q1 : c * Ks * u ≤ c * Ks * (2 * (c * Ks)) := mul_le_mul_of_nonneg_left (by linarith) ck0.le
      have q2 : c * Ks * (2 * (c * Ks)) ≤ n * (2 * n) := by gcongr
      have h3 : (n : ℝ) ^ 3 = n * n * n := by ring
      have q3 : 2 * c ^ 2 ≥ 2 := by nlinarith
      rw [h3] at hM
      have q4 : (n : ℝ) * (2 * n) ≤ n * n * n := by nlinarith [mul_pos (show (0 : ℝ) < n by linarith) (show (0 : ℝ) < n by linarith)]
      have q5 : (M : ℝ) + t ≤ M := by linarith
      have q6 : (t : ℝ) = 0 := by linarith
      rw [q6] at q; linarith
    exact_mod_cast h
  · have h : (t : ℝ) ≤ n := by linarith
    exact_mod_cast h
  · have h1 : (M : ℝ) ≤ (n : ℝ) ^ (a / 1000) * u := by
      calc (M : ℝ) ≤ c * Ks * u := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (ck.trans e3) u0
    calc (n : ℝ) ^ (-a / 1000) * M ≤ (n : ℝ) ^ (-a / 1000) * ((n : ℝ) ^ (a / 1000) * u) := mul_le_mul_of_nonneg_left h1 (pp _).le
      _ = u := by rw [← mul_assoc, rpow_mul_rpow n1, show -a / 1000 + a / 1000 = (0 : ℝ) by ring, Real.rpow_zero, one_mul]
  · have k2 : (2 : ℝ) ≤ Ks := by exact_mod_cast hK3
    have h1 : 2 * (c * u) ≤ c * Ks * u := by
      calc 2 * (c * u) ≤ Ks * (c * u) := mul_le_mul_of_nonneg_right k2 (mul_nonneg (by linarith) u0)
        _ = _ := by ring
    have h2 : c * u ≤ M := by linarith
    rw [hc] at h2
    exact_mod_cast h2
  · have h1 : c * u * Ks ≤ 2 * M := by
      have : c * u * Ks = c * Ks * u := by ring
      linarith
    have h2 : c * u * (n : ℝ) ^ κ ≤ 8 * M := by
      have := mul_le_mul_of_nonneg_left hK4 (mul_nonneg (show 0 ≤ c by linarith) u0)
      linarith
    have h3 : c * u ≤ 8 * M * (n : ℝ) ^ (-κ) := by
      have := mul_le_mul_of_nonneg_right h2 (pp (-κ)).le
      rwa [mul_assoc (c * u), rpow_mul_rpow n1, add_neg_cancel, Real.rpow_zero, mul_one] at this
    calc (6 * r * 3 ^ T * u : ℝ) = r / 5 * (c * u) := by rw [hc]; ring
      _ ≤ (n : ℝ) ^ (κ / 10) / 5 * (8 * M * (n : ℝ) ^ (-κ)) := by
          have := mul_nonneg (show 0 ≤ c by linarith) u0
          gcongr
      _ = 8 / 5 * M * (n : ℝ) ^ (κ / 10 + -κ) := by rw [← rpow_mul_rpow n1]; ring
      _ ≤ 2 * M * (n : ℝ) ^ (κ / 10 + -κ) := by have := (pp (κ / 10 + -κ)).le; gcongr; norm_num
      _ = 2 * (n : ℝ) ^ (κ / 10 + -κ) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e4 M0

/-- **The conditions on the layout**, from the sizes: each side has `Ks` stages and one short level. -/
theorem good_of_sizes {T : ℕ} {a κ : ℝ} {n M Ks : ℕ} (hK : 1 ≤ Ks) (L : Layout T) (hu : L.u = uOf T Ks M) (ht : L.t = tOf T Ks M) {σ : Type} [DecidableEq σ] {sd : ℕ → σ}
    (hside : ∀ s, #(univ.filter fun k : Fin L.K => sd k = s) = Ks) (hsh : ∀ s, #(L.Sh.filter fun x => sd x.1 = s) = 1) (hstages : L.K ≤ n)
    (h1 : tOf T Ks M ≤ n) (h2 : (n : ℝ) ^ (-a / 1000) * M ≤ uOf T Ks M) (h3 : 30 * 3 ^ T * uOf T Ks M ≤ M)
    (h4 : (6 * L.r * 3 ^ T * uOf T Ks M : ℝ) ≤ (n : ℝ) ^ (-(κ / 2)) * M) : L.Good a (κ / 2) n M sd := by
  refine ⟨fun s => ?_, hstages, by rw [ht]; exact h1, by rw [hu]; exact h2, by rw [hu]; exact h3, by rw [hu]; exact h4⟩
  rw [hside, hsh, mul_one, hu, ht, (size_eq hK).1]; ring

/-- One part: all stages are on the same side. -/
lemma alt_one : Layout.Alt (fun _ => ()) () () := fun k => by split_ifs <;> rfl

/-- Two parts: the even stages on the side `true`. -/
lemma alt_two : Layout.Alt (fun k => decide (Even k)) true false := fun k => by by_cases h : Even k <;> simp [h]

/-- Among `2 m` stages, `m` are even and `m` are odd. -/
lemma card_even (m : ℕ) (s : Bool) : #(univ.filter fun k : Fin (2 * m) => decide (Even (k : ℕ)) = s) = m := by
  have key : #(univ.filter fun k : Fin (2 * m) => decide (Even (k : ℕ)) = s) = #(univ : Finset (Fin m)) := by
    refine (card_bij (fun (i : Fin m) _ => (⟨2 * i + if s then 0 else 1, by split_ifs <;> omega⟩ : Fin (2 * m))) (fun i _ => ?_) (fun i _ j _ h => ?_) fun k hk => ?_).symm
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      cases s <;> simp [Nat.even_add_one]
    · have := congrArg Fin.val h
      simp only at this
      ext; omega
    · have h := (mem_filter.1 hk).2
      refine ⟨⟨k / 2, by omega⟩, mem_univ _, Fin.ext ?_⟩
      cases s
      · have h : ¬ Even (k : ℕ) := by simpa using h
        rw [Nat.even_iff] at h
        simp only [Bool.false_eq_true, if_false]; omega
      · have h : Even (k : ℕ) := by simpa using h
        rw [Nat.even_iff] at h
        simp only [if_true]; omega
  rw [key, card_univ, Fintype.card_fin]

end

end Decomp.Place
