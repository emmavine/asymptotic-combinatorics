module

public import RuskeySavage.Levels.FromOutcome

@[expose] public section

/-!
# The levels theorem

`stepLevels`: the statement `StepLevels` holds. From `(a, B, C)` one gets `a' = a / 8`, `B' = 2 max(B + 3, 4) + 7` and
`C' = max(C, 0) + 3`; only the threshold on `n` depends on `k`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

/-- Thresholds of the last step. -/
lemma levels_num (a C C' c K₀ Cr : ℝ) (k N₁ : ℕ) (ha : 0 < a) (hc : 0 < c) (hK : 0 < K₀) (hCr : 4 ≤ Cr)
    (hC : C + 2 ≤ C') : ∃ n₀ : ℕ, ∀ n ≥ n₀, 20 ≤ n ∧ (2 * k : ℝ) ≤ n ∧
      4 * k * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2)) ∧ (2 * n : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) ∧
      (8 * k : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) ∧ (2 * N₁ : ℝ) ≤ 5 * (1 + Real.log n) ^ (5 : ℝ) ∧
      (8 * k * N₁ : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) ∧
      (∀ L : ℝ, 0 ≤ L → (n : ℝ) ^ (-Cr) * L ≤ c / 2 * (L * (n : ℝ) ^ (-3 : ℝ) / 2)) ∧
      K₀ * (n : ℝ) ^ (-(a / 2 / 4)) ≤ 1 / 2 ∧
      (2 : ℝ) ^ n * (n : ℝ) ^ (-C') * (2 * k) + 12 * k ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-C) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun n : ℕ => 4 * k * (n : ℝ) ^ (-(a / 2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < a / 2)).comp hcast).const_mul (4 * k : ℝ)
  have t2 : Tendsto (fun n : ℕ => K₀ * (n : ℝ) ^ (-(a / 2 / 4))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < a / 2 / 4)).comp hcast).const_mul K₀
  have t3 : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hcast
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (((t1.eventually (ge_mem_nhds one_pos)).and
    (t2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).and (t3.eventually_ge_atTop (2 * N₁ : ℝ)))
  obtain ⟨n₂, h2⟩ := rpow_le_two_pow (C + 1)
  obtain ⟨n₃, h3⟩ := exists_nat_ge (4 / c)
  refine ⟨n₁ + n₂ + n₃ + 24 * k + 8 * k * N₁ + 20, fun n hn => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := h1 n (by omega)
  have hn20 : (20 : ℝ) ≤ n := by exact_mod_cast (by omega : 20 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hge : (1 : ℝ) ≤ n := by linarith
  have hk24 : (24 * k : ℝ) ≤ n := by exact_mod_cast (by omega : 24 * k ≤ n)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN0 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg N₁
  have hkN : (8 * k * N₁ : ℝ) ≤ n := by exact_mod_cast (by omega : 8 * k * N₁ ≤ n)
  have h5 : (n : ℝ) ^ (5 : ℝ) = (n : ℝ) ^ 5 := by exact_mod_cast Real.rpow_natCast (n : ℝ) 5
  have hp : ∀ r : ℝ, 0 < (n : ℝ) ^ r := fun r => Real.rpow_pos_of_pos hn0 r
  have hn5 : (2 * n : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) := by
    rw [h5]
    have : (2 : ℝ) ≤ (n : ℝ) ^ 4 := by linarith [le_self_pow₀ hge (by norm_num : (4 : ℕ) ≠ 0)]
    nlinarith
  refine ⟨by omega, by linarith, ?_, hn5, by linarith, ?_, by linarith, fun L hL => ?_, g2, ?_⟩
  · have e1 : (n : ℝ) ^ (-a) = (n : ℝ) ^ (-(a / 2)) * (n : ℝ) ^ (-(a / 2)) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [e1, ← mul_assoc]
    exact mul_le_of_le_one_left (hp _).le g1
  · have hl0 : 0 ≤ Real.log n := Real.log_nonneg hge
    have e1 : (1 + Real.log n) ^ (5 : ℝ) = (1 + Real.log n) ^ 5 := by
      exact_mod_cast Real.rpow_natCast (1 + Real.log n) 5
    rw [e1]
    have e2 : 1 + Real.log n ≤ (1 + Real.log n) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  · have e1 : (n : ℝ) ^ (-Cr) ≤ (n : ℝ) ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by linarith)
    have e2 : (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-4 : ℝ) * n := by
      rw [← Real.rpow_add_one hn0.ne']; norm_num
    have e3 : 4 ≤ c * n := by
      have : 4 / c ≤ (n : ℝ) := h3.trans (by exact_mod_cast (by omega : n₃ ≤ n))
      rwa [div_le_iff₀ hc, mul_comm] at this
    have e4 : (n : ℝ) ^ (-4 : ℝ) ≤ c / 4 * (n : ℝ) ^ (-3 : ℝ) := by
      rw [e2]; nlinarith [hp (-4 : ℝ)]
    calc (n : ℝ) ^ (-Cr) * L ≤ c / 4 * (n : ℝ) ^ (-3 : ℝ) * L := mul_le_mul_of_nonneg_right (e1.trans e4) hL
      _ = _ := by ring
  · have e0 : (n : ℝ) ^ (-C') ≤ (n : ℝ) ^ (-(C + 2)) := Real.rpow_le_rpow_of_exponent_le hge (by linarith)
    have e1 : (n : ℝ) ^ (-C) = (n : ℝ) ^ (-(C + 2)) * (n * n) := by
      rw [← mul_assoc, ← Real.rpow_add_one hn0.ne', ← Real.rpow_add_one hn0.ne']; congr 1; ring
    have e2 : 1 ≤ 2 ^ n * (n : ℝ) ^ (-(C + 2)) * n := by
      have e3 : (n : ℝ) ^ (-(C + 2)) * n = ((n : ℝ) ^ (C + 1))⁻¹ := by
        rw [← Real.rpow_add_one hn0.ne', ← Real.rpow_neg hn0.le]; congr 1; ring
      rw [mul_assoc, e3, ← div_eq_mul_inv, le_div_iff₀ (hp _), one_mul]
      exact h2 n (by omega)
    set X := (2 : ℝ) ^ n * (n : ℝ) ^ (-(C + 2)) with hX
    have hX0 : 0 < X := by have := hp (-(C + 2)); positivity
    have e4 : (2 : ℝ) ^ n * (n : ℝ) ^ (-C') * (2 * k) ≤ X * (2 * k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e0 (by positivity)) (by linarith)
    have e5 : (2 : ℝ) ^ n * (n : ℝ) ^ (-C) = X * n * n := by rw [e1, hX]; ring
    rw [e5]
    have e6 : X * (2 * k) ≤ X * n * n / 2 := by
      have : (2 * k : ℝ) ≤ n * n / 2 := by nlinarith
      calc X * (2 * k) ≤ X * (n * n / 2) := mul_le_mul_of_nonneg_left this hX0.le
        _ = _ := by ring
    have e7 : (12 * k : ℝ) ≤ X * n * n / 2 := by nlinarith
    linarith

/-- **The levels theorem.** -/
theorem _root_.Combined.stepLevels : StepLevels := by
  intro a B C ha
  set a₀ := a / 2 / 2 with ha₀
  set B₀ := B + 1 + 1 with hB₀
  set Cr := max (B₀ + 1) 4 with hCrd
  set C' := max C 0 + 3 with hC'
  have ha0 : 0 < a₀ := by rw [ha₀]; linarith
  have hCr4 : 4 ≤ Cr := le_max_right _ _
  have hCrB : B₀ + 1 ≤ Cr := le_max_left _ _
  have hCm : C ≤ max C 0 := le_max_left _ _
  have hCm0 : 0 ≤ max C 0 := le_max_right _ _
  obtain ⟨K₀, n₁, hK₀, hS⟩ := simul (a := a₀) (B := B₀) (Cr := Cr) ha0 (by linarith) (by linarith)
  refine ⟨a₀ / 2, 2 * Cr + 7, C', by linarith, by linarith, by linarith, fun k hk => ?_⟩
  have : NeZero k := ⟨by omega⟩
  have hc0 : 0 < cTri k := cTri_pos
  have hN : 0 < grpN k := by rw [grpN_eq]; omega
  obtain ⟨n₂, h2⟩ := prepare a B C k ha
  obtain ⟨n₃, h3⟩ := family_num k (grpN k) (cTri k) hc0 hN
  obtain ⟨n₄, h4⟩ := levels_num a₀ (C + 1) C' (cTri k) K₀ Cr k (grpN k) ha0 hc0 hK₀ hCr4 (by linarith)
  refine ⟨n₁ + n₂ + n₃ + n₄, fun n hn M o P hMmax hcase hF => ?_⟩
  obtain ⟨-, e1, e2, e3, e4, e5, e6, e7⟩ := h3 n (by omega)
  obtain ⟨hn20, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := h4 n (by omega)
  have hM := hMmax.1.2
  have hMQ := hMmax.1.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkp := k_pos (k := k)
  obtain ⟨P', W, Prot, priv, A, ι, _, pa, pb, R, hPP, hQ⟩ := h2 n (by omega) M o P hM hF
  -- coordinates of the places
  obtain ⟨x₀⟩ : Nonempty ι := by
    have g1 := hQ.many false false fun _ => ⟨rfl, rfl⟩
    have g2 : (0 : ℝ) < _ := lt_of_lt_of_le (by positivity) g1
    obtain ⟨pq, hpq⟩ := card_pos.1 (by exact_mod_cast g2)
    obtain ⟨x, -⟩ := (hQ.idx.act pq.1).1 (mem_filter_i.1 hpq).2.1.1
    exact ⟨x⟩
  have hex : ∀ p, ∃ q : ι × Bool, Active P' p → sd pa pb q.2 q.1 = p := by
    intro p
    by_cases hp : Active P' p
    · obtain ⟨x, s, h⟩ := (hQ.idx.act p).1 hp
      exact ⟨(x, s), fun _ => h⟩
    · exact ⟨(x₀, false), fun h => absurd h hp⟩
  choose q hq using hex
  have hc : Coords P' pa pb (fun p => (q p).1) fun p => (q p).2 := ⟨hq⟩
  have hfam := rowFamily hQ hc hMQ hc0 hN e1 e2 e3 e4 e5 e6 e7
  have hL0 : (0 : ℝ) ≤ regSize o := Nat.cast_nonneg _
  obtain ⟨ω, W₂, g1, g2, g3, g4⟩ := hS n (by omega) k inferInstance ι inferInstance (C + 1) M o P' W Prot priv A
    pa pb R (grpN k) (cTri k) _ _ hQ hc hM (by omega) hn20 hc0 (d7 _ hL0) hfam d1
    (by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn0.le _)) d2
      linarith) d3 d4 d5 d6
  -- the chosen weight
  have hz := fun u v => sysZ hQ hc (by omega : 2 ≤ k) ω u v
  have hclose : ∀ u v : Vx o P' k, |W₂ s(u, v) - (sSys o P' R (fun p => (q p).1) (fun p => (q p).2) W).Z ω s(u, v)| ≤
      1 / 2 * (sSys o P' R (fun p => (q p).1) (fun p => (q p).2) W).Z ω s(u, v) := fun u v =>
    (g4 _).trans (mul_le_mul_of_nonneg_right d8 (hz u v).2.2.1)
  have hOn : OnSec R (fun p => (q p).1) (fun p => (q p).2) ω W Cr 1 W₂ := by
    refine ⟨g2, fun u v h => (hz u v).1 fun h0 => h ?_, fun u v h1 h2 h3 h4 => ?_, fun u => ?_⟩
    · have := hclose u v
      rw [h0, mul_zero, sub_zero] at this
      exact abs_nonpos_iff.1 this
    · have g5 := (abs_le.1 (hclose u v)).1
      have g6 := (hz u v).2.2.2 h1 h2 h3
      have g7 := hQ.wire.floor _ h4
      have g8 : (n : ℝ) ^ (-Cr) ≤ (n : ℝ) ^ (-(B₀ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      have g9 : (n : ℝ) ^ (-(B₀ + 1)) = (n : ℝ) ^ (-B₀) * (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
      have g10 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hn0 (by norm_num)]
        have : (20 : ℝ) ≤ n := by exact_mod_cast hn20
        linarith
      have g11 : (n : ℝ) ^ (-B₀) * (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-B₀) * (1 / 2) :=
        mul_le_mul_of_nonneg_left g10 (Real.rpow_nonneg hn0.le _)
      linarith
    · rw [g3]; split_ifs <;> norm_num
  have ht₁ : 0 < (n : ℝ) ^ (3 / 5 : ℝ) / 2 := by have := Real.rpow_pos_of_pos hn0 (3 / 5 : ℝ); positivity
  exact ⟨P', _, ι, inferInstance, _, _, _, _, _, hPP, level_of hQ hc hk hn20 hMQ hM hc0 ht₁ g1 (by linarith)
    (d7 _ hL0) hOn g3 (fun u v => by
      have g5 := (abs_le.1 (hclose u v)).2
      have g6 := (hz u v).2.1
      have g7 := (hz u v).2.2.1
      have g8 := hQ.wire.nonneg s(u.1.2, v.1.2)
      nlinarith) d2 (by linarith) d9⟩

end Combined.Lev
