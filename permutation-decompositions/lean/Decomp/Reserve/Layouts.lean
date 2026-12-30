module

public import Decomp.Place.Main
public import Decomp.Reserve.Skeleton

@[expose] public section

/-!
# The layouts of the reserve

As `exists_layout_one` and `exists_layout_two`, with the positions `Geo` and with sharp bounds for the defect `t` of the short levels (`t ≤ 30 · 3 ^ T · n ^ κ`), which are
needed by `ShortLevel` and by `Absorbable`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Place

noncomputable section

/-- The number of windows. -/
def rOf (n : ℕ) (κ : ℝ) : ℕ := ⌊(n : ℝ) ^ (κ / 10)⌋₊

/-- What we need to know about the sizes; `M` is the size of a part. -/
structure Sizes {T : ℕ} (L : Layout T) (a κ : ℝ) (n M : ℕ) : Prop where
  short : (2 * L.t : ℝ) ≤ (n : ℝ) ^ (a / 10) / 2
  defect : (L.t : ℝ) ≤ 30 * 3 ^ T * (n : ℝ) ^ κ
  Klow : (n : ℝ) ^ κ ≤ 8 * L.K
  Khigh : (L.K : ℝ) ≤ 2 * (n : ℝ) ^ κ
  uM : (M : ℝ) ≤ 30 * 3 ^ T * (n : ℝ) ^ κ * L.u
  Mu : (30 * 3 ^ T * L.K * L.u : ℝ) ≤ 4 * M
  r : L.r = rOf n κ

/-- The common part of the two proofs. -/
lemma sizes_of {T Ks M n : ℕ} {a κ : ℝ} (L : Layout T) (hK : 1 ≤ Ks) (hu : L.u = uOf T Ks M) (ht : L.t = tOf T Ks M) (hK1 : Ks ≤ L.K) (hK2 : L.K ≤ 2 * Ks)
    (h1 : (Ks : ℝ) ≤ (n : ℝ) ^ κ) (h2 : (n : ℝ) ^ κ ≤ 4 * Ks) (h3 : (2 * tOf T Ks M : ℝ) ≤ (n : ℝ) ^ (a / 10) / 2) (h4 : tOf T Ks M ≤ n) (hM : (n : ℝ) ^ (3 : ℕ) ≤ M)
    (hn : 1 ≤ n) (hr : L.r = rOf n κ) : Sizes L a κ n M := by
  obtain ⟨s1, s2⟩ := size_eq (T := T) (M := M) hK
  have s1' : (M : ℝ) + tOf T Ks M = 30 * 3 ^ T * Ks * uOf T Ks M := by exact_mod_cast s1
  have s2' : (tOf T Ks M : ℝ) ≤ 30 * 3 ^ T * Ks := by exact_mod_cast s2.le
  have t0 : (0 : ℝ) ≤ tOf T Ks M := Nat.cast_nonneg _
  have u0 : (0 : ℝ) ≤ uOf T Ks M := Nat.cast_nonneg _
  have k1 : (Ks : ℝ) ≤ L.K := by exact_mod_cast hK1
  have k2 : (L.K : ℝ) ≤ 2 * Ks := by exact_mod_cast hK2
  have c0 : (0 : ℝ) < 30 * 3 ^ T := by positivity
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have tM : (tOf T Ks M : ℝ) ≤ M := by
    have h5 : (tOf T Ks M : ℝ) ≤ n := by exact_mod_cast h4
    have h6 : (n : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := le_self_pow₀ r1 (by norm_num)
    linarith
  refine ⟨by rw [ht]; exact h3, ?_, by linarith, by linarith, ?_, ?_, hr⟩
  · rw [ht]; exact s2'.trans (mul_le_mul_of_nonneg_left h1 c0.le)
  · rw [hu]
    calc (M : ℝ) ≤ 30 * 3 ^ T * Ks * uOf T Ks M := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 c0.le) u0
  · rw [hu]
    calc (30 * 3 ^ T * L.K * uOf T Ks M : ℝ) ≤ 30 * 3 ^ T * (2 * Ks) * uOf T Ks M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 c0.le) u0
      _ = 2 * (30 * 3 ^ T * Ks * uOf T Ks M) := by ring
      _ ≤ 4 * M := by rw [← s1']; linarith

/-- The numbers of stages. -/
lemma stage_numbers (T : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ (∃ m : ℕ, 2 ≤ 2 * m + 1 ∧ ((2 * m + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ κ ∧ (n : ℝ) ^ κ ≤ 4 * (2 * m + 1 : ℕ) ∧
    2 * T + 20 + 1884 * rOf n κ ≤ 2 * m + 1) ∧ ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) ≤ (n : ℝ) ^ κ ∧ (n : ℝ) ^ κ ≤ 4 * m ∧ 2 * T + 20 + 1884 * rOf n κ ≤ 2 * m := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ((ev_ge (4 * (2 * T + 20) + 40) hκ).and (ev_pow (8 * 1884) (show κ / 10 < κ by linarith))))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h₀ n hn
  set x := (n : ℝ) ^ κ with hx
  have x0 : 0 < x := rpow_pos e1 κ
  have hr : (rOf n κ : ℝ) ≤ (n : ℝ) ^ (κ / 10) := Nat.floor_le (rpow_pos e1 _).le
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  refine ⟨e1, ⟨⌊x / 4⌋₊, ?_, ?_, ?_, ?_⟩, ⟨⌊x / 2⌋₊, ?_, ?_, ?_, ?_⟩⟩
  · have : 1 ≤ ⌊x / 4⌋₊ := Nat.one_le_floor_iff _ |>.2 (by linarith)
    omega
  · have := Nat.floor_le (show 0 ≤ x / 4 by positivity)
    push_cast; linarith
  · have := Nat.lt_floor_add_one (x / 4)
    push_cast; linarith
  · have h1 := Nat.lt_floor_add_one (x / 4)
    have : ((2 * T + 20 + 1884 * rOf n κ : ℕ) : ℝ) ≤ ((2 * ⌊x / 4⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · exact Nat.le_floor (by push_cast; linarith)
  · exact (Nat.floor_le (by positivity)).trans (by linarith)
  · have := Nat.lt_floor_add_one (x / 2); linarith
  · have h1 := Nat.lt_floor_add_one (x / 2)
    have : ((2 * T + 20 + 1884 * rOf n κ : ℕ) : ℝ) ≤ ((2 * ⌊x / 2⌋₊ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- **One part**: an odd number of stages, one short level. -/
theorem layout_one (T : ℕ) (hT : 0 < T) {a κ : ℝ} (ha1 : a ≤ 1 / 4) (hκ : 0 < κ) (hκa : κ < a / 1000) (z₀ : Word T) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : ℕ, (n : ℝ) ^ (3 : ℕ) ≤ M →
    ∃ L : Layout T, Geo L 1 z₀ ∧ L.Good a (κ / 2) n M (fun _ => ()) ∧ Sizes L a κ n M ∧ ¬ Even L.K := by
  obtain ⟨n₁, h₁⟩ := sizes T ha1 hκ hκa
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 (ev_pow 1 (show κ < 1 by linarith))
  obtain ⟨n₃, h₃⟩ := stage_numbers T hκ
  refine ⟨max n₁ (max n₂ n₃), fun n hn M hM => ?_⟩
  obtain ⟨n1, ⟨m, hK2, hK, hK', hpr⟩, -⟩ := h₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  set K := 2 * m + 1 with hKm
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h₁ n ((le_max_left _ _).trans hn) K M (by omega) hK hM
  have Kn : K ≤ n := by
    have := h₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    rw [one_mul, Real.rpow_one] at this
    exact_mod_cast hK.trans this
  have hr : (rOf n κ : ℝ) ≤ (n : ℝ) ^ (κ / 10) := Nat.floor_le (rpow_pos n1 _).le
  let L : Layout T :=
    { K := K, r := rOf n κ, u := uOf T K M, t := tOf T K M, wa := winAt (2 * T + 20), Sh := {(⟨T + 2, by omega⟩, z₀)}
      wa_end := fun j => by have := j.2; unfold winAt; omega
      wa_even := winAt_even ⟨T + 10, by ring⟩
      wa_disj := winAt_disj _
      sh_win := fun x hx j => by rw [mem_singleton.1 hx]; left; unfold winAt; simp only; omega
      t_le := e1 }
  refine ⟨L, ⟨hT, .inl rfl, fun x => ?_, fun j => ?_, by change _ ≤ K; omega⟩, ?_, sizes_of L (by omega) rfl rfl le_rfl (by change K ≤ _; omega) hK hK' e3 e2 hM n1 rfl, ?_⟩
  · change x ∈ ({(⟨T + 2, _⟩, z₀)} : Finset _) ↔ _
    rw [mem_singleton]
    constructor
    · rintro rfl; exact ⟨⟨le_rfl, Nat.lt_succ_self _⟩, rfl⟩
    · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext (by simp only; omega)) h2
  · change _ ≤ winAt _ j; unfold winAt; omega
  · refine good_of_sizes (by omega) L rfl rfl (fun s => ?_) (fun s => ?_) Kn e2 e4 (e5 hK2) (e6 _ hr hK')
    · simp [L]
    · simp [L]
  · change ¬ Even (2 * m + 1); simp

/-- **Two parts**: an even number of stages, two short levels. -/
theorem layout_two (T : ℕ) (hT : 0 < T) {a κ : ℝ} (ha1 : a ≤ 1 / 4) (hκ : 0 < κ) (hκa : κ < a / 1000) (z₀ : Word T) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : ℕ, (n : ℝ) ^ (3 : ℕ) ≤ M →
    ∃ L : Layout T, Geo L 2 z₀ ∧ L.Good a (κ / 2) n M (fun k => decide (Even k)) ∧ Sizes L a κ n M ∧ Even L.K := by
  obtain ⟨n₁, h₁⟩ := sizes T ha1 hκ hκa
  obtain ⟨n₂, h₂⟩ := eventually_atTop.1 (ev_pow 2 (show κ < 1 by linarith))
  obtain ⟨n₃, h₃⟩ := stage_numbers T hκ
  refine ⟨max n₁ (max n₂ n₃), fun n hn M hM => ?_⟩
  obtain ⟨n1, -, ⟨m, hm2, hK, hK', hpr⟩⟩ := h₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h₁ n ((le_max_left _ _).trans hn) m M (by omega) hK hM
  have Kn : 2 * m ≤ n := by
    have := h₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    rw [Real.rpow_one] at this
    have h : (2 : ℝ) * m ≤ n := by linarith
    exact_mod_cast h
  have hr : (rOf n κ : ℝ) ≤ (n : ℝ) ^ (κ / 10) := Nat.floor_le (rpow_pos n1 _).le
  let L : Layout T :=
    { K := 2 * m, r := rOf n κ, u := uOf T m M, t := tOf T m M, wa := winAt (2 * T + 20), Sh := {(⟨T + 2, by omega⟩, z₀), (⟨T + 2 + 1, by omega⟩, z₀)}
      wa_end := fun j => by have := j.2; unfold winAt; omega
      wa_even := winAt_even ⟨T + 10, by ring⟩
      wa_disj := winAt_disj _
      sh_win := fun x hx j => by
        left; unfold winAt
        rcases mem_insert.1 hx with rfl | hx
        · simp only; omega
        · rw [mem_singleton.1 hx]; simp only; omega
      t_le := e1 }
  refine ⟨L, ⟨hT, .inr rfl, fun x => ?_, fun j => ?_, by change _ ≤ 2 * m; omega⟩, ?_, sizes_of L (by omega) rfl rfl (by change m ≤ 2 * m; omega) le_rfl hK hK' e3 e2 hM n1 rfl, even_two_mul m⟩
  · change x ∈ ({(⟨T + 2, _⟩, z₀), (⟨T + 2 + 1, _⟩, z₀)} : Finset _) ↔ _
    rw [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨⟨le_rfl, by simp only; omega⟩, rfl⟩, ⟨⟨by simp only; omega, by simp only; omega⟩, rfl⟩]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases Nat.lt_or_ge (x.1 : ℕ) (T + 3) with h | h
      · exact .inl (Prod.ext (Fin.ext (by simp only; omega)) h3)
      · exact .inr (Prod.ext (Fin.ext (by simp only; omega)) h3)
  · change _ ≤ winAt _ j; unfold winAt; omega
  · refine good_of_sizes (by omega) L rfl rfl (fun s => card_even m s) (fun s => ?_) Kn e2 e4 (e5 hm2) (e6 _ hr hK')
    change #(({(⟨T + 2, _⟩, z₀), (⟨T + 2 + 1, _⟩, z₀)} : Finset (Fin (2 * m) × Word T)).filter fun x => decide (Even (x.1 : ℕ)) = s) = 1
    rw [filter_insert, filter_singleton]
    by_cases h : Even (T + 2) <;> cases s <;> simp only [h, Nat.even_add_one, decide_true, decide_false, not_true_eq_false, not_false_eq_true] <;> simp

end

end Decomp.Reserve
