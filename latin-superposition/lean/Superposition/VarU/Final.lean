module

public import Superposition.VarU.Main

/-!
# The variance for a fixed `U`, conclusion
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

section
variable {a b : Fin n → Perm (Fin n)} (ha : LatinSeq.IsLatinSquare a) (hb : LatinSeq.IsLatinSquare b)
  (U : Perm (Fin n)) (x₁ x₂ : Fin n)

/-- The number of agreements changes by at most four. -/
theorem cw_change (p q : Fin n × Fin n) : |cw a b (U * swap x₁ x₂) p q - cw a b U p q| ≤ 4 := by
  classical
  set U' := U * swap x₁ x₂ with hU'
  set D : Finset (Fin n) := {a p.1 x₁, a p.1 x₂, a q.1 x₁, a q.1 x₂} with hD
  have cD : (D.card : ℝ) ≤ 4 := by exact_mod_cast card_le_four
  have same : ∀ y ∉ D, ∀ r : Fin n × Fin n, r = p ∨ r = q → tg a b U' r y = tg a b U r y := by
    intro y hy r hr
    simp only [hD, mem_insert, mem_singleton, not_or] at hy
    have ne : ∀ x, y ≠ a r.1 x → (a r.1)⁻¹ y ≠ x := fun x h e => h (by
      rw [Perm.inv_eq_iff_eq] at e; exact e)
    unfold tg
    simp only [Perm.mul_apply]
    rcases hr with rfl | rfl
    · rw [hU', Perm.mul_apply, swap_apply_of_ne_of_ne (ne _ hy.1) (ne _ hy.2.1)]
    · rw [hU', Perm.mul_apply, swap_apply_of_ne_of_ne (ne _ hy.2.2.1) (ne _ hy.2.2.2)]
  have one : ∀ W W' : Perm (Fin n), (∀ y ∉ D, ∀ r : Fin n × Fin n, r = p ∨ r = q → tg a b W r y = tg a b W' r y) →
      (co (tg a b W p) (tg a b W q) : ℝ) ≤ co (tg a b W' p) (tg a b W' q) + D.card := by
    intro W W' h
    have : co (tg a b W p) (tg a b W q) ≤ co (tg a b W' p) (tg a b W' q) + D.card := by
      unfold co
      refine le_trans (card_le_card fun y hy => ?_) (card_union_le _ _)
      by_cases m : y ∈ D
      · exact mem_union_right _ m
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [← h y m p (Or.inl rfl), ← h y m q (Or.inr rfl)]; exact (mem_filter.1 hy).2
    exact_mod_cast this
  have o1 := one U' U same
  have o2 := one U U' fun y hy r hr => (same y hy r hr).symm
  unfold cw
  rw [abs_le]; constructor <;> linarith

include ha hb in
/-- The change of the sum of squares. -/
theorem ssq_change (hn : 0 < n) : |ssq a b (U * swap x₁ x₂) - ssq a b U - 4 * (GG a b U x₁ (U x₂) + GG a b U x₂ (U x₁) -
    GG a b U x₁ (U x₁) - GG a b U x₂ (U x₂))| ≤ 128 * (n : ℝ) ^ 3 := by
  set U' := U * swap x₁ x₂ with hU'
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  set B : Fin n → Fin n → Fin n × Fin n → ℝ := fun y v p => if tg a b U p y = v then 1 else 0 with hB
  set E : Fin n → Fin n → Fin n × Fin n → ℝ := fun y v p => EE a b U U' y v p with hE
  set Δ : Fin n × Fin n → Fin n × Fin n → ℝ := fun p q => cw a b U' p q - cw a b U p q with hΔ
  have dform : ∀ p q, Δ p q = ∑ y, ∑ v, (B y v p * E y v q + E y v p * B y v q + E y v p * E y v q) := fun p q =>
    co_change a b U U' p q
  have B0 : ∀ y v p, 0 ≤ B y v p := fun y v p => by simp only [hB]; split_ifs <;> norm_num
  have Brow : ∀ y v, ∑ p, B y v p = n := by
    intro y v
    simp only [hB]; rw [sum_boole]
    have := tg_fibre hb a U y v
    refine (congrArg (Nat.cast : ℕ → ℝ) ?_).trans (congrArg (Nat.cast : ℕ → ℝ) this)
    congr 1; ext p; simp only [mem_filter, mem_univ, true_and]; exact eq_comm
  have Erow : ∀ y v, ∑ p, |E y v p| ≤ 4 := fun y v => EE_row ha hb U x₁ x₂ y v
  have Erow0 : ∀ y v, 0 ≤ ∑ p, |E y v p| := fun y v => sum_nonneg fun _ _ => abs_nonneg _
  have cwn : ∀ p q, |cw a b U p q| ≤ n := by
    intro p q
    have c : (co (tg a b U p) (tg a b U q) : ℝ) ≤ n := by
      have : co (tg a b U p) (tg a b U q) ≤ n := (card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])
      exact_mod_cast this
    have c0 : (0 : ℝ) ≤ co (tg a b U p) (tg a b U q) := Nat.cast_nonneg _
    unfold cw; rw [abs_le]; constructor <;> linarith
  -- sums over pairs of pairs, exchanged with the sums over the cells
  have ex : ∀ F : Fin n → Fin n → Fin n × Fin n → Fin n × Fin n → ℝ,
      ∑ p, ∑ q, ∑ y, ∑ v, F y v p q = ∑ y, ∑ v, ∑ p, ∑ q, F y v p q := by
    intro F
    have s1 : ∀ p, ∑ q, ∑ y, ∑ v, F y v p q = ∑ y, ∑ v, ∑ q, F y v p q := by
      intro p
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_comm
    simp only [s1]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  -- the linear part
  have lin : ∑ p, ∑ q, cw a b U p q * Δ p q = 2 * (∑ q, ∑ y, ∑ v, E y v q * MM a b U y v q) +
      ∑ y, ∑ v, ∑ p, ∑ q, cw a b U p q * (E y v p * E y v q) := by
    have t1 : ∑ p, ∑ q, ∑ y, ∑ v, cw a b U p q * (B y v p * E y v q) = ∑ q, ∑ y, ∑ v, E y v q * MM a b U y v q := by
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      unfold MM
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      simp only [hB]; split_ifs <;> ring
    have t2 : ∑ p, ∑ q, ∑ y, ∑ v, cw a b U p q * (E y v p * B y v q) = ∑ q, ∑ y, ∑ v, E y v q * MM a b U y v q := by
      rw [← t1, sum_comm]
      refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
      rw [cw_symm a b U p q]; ring
    have t3 := ex fun y v p q => cw a b U p q * (E y v p * E y v q)
    rw [← t3, two_mul]
    nth_rewrite 1 [← t1]
    rw [← t2]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [dform, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by ring
  have quad1 : |∑ y, ∑ v, ∑ p, ∑ q, cw a b U p q * (E y v p * E y v q)| ≤ 16 * (n : ℝ) ^ 3 := by
    have each : ∀ y v, |∑ p, ∑ q, cw a b U p q * (E y v p * E y v q)| ≤ n * 16 := by
      intro y v
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => abs_sum_le_sum_abs _ _).trans ?_)
      have : ∀ p q, |cw a b U p q * (E y v p * E y v q)| ≤ n * (|E y v p| * |E y v q|) := by
        intro p q
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (cwn p q) (by positivity)
      refine (sum_le_sum fun p _ => sum_le_sum fun q _ => this p q).trans ?_
      simp only [← mul_sum]
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_left ?_ n0.le
      have := mul_le_mul (Erow y v) (Erow y v) (Erow0 y v) (by norm_num)
      linarith
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun v _ => each y v)).trans (le_of_eq ?_))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have abs1 : ∑ p, ∑ q, |Δ p q| ≤ 24 * (n : ℝ) ^ 3 := by
    have pt : ∀ p q, |Δ p q| ≤ ∑ y, ∑ v, (B y v p * |E y v q| + |E y v p| * B y v q + |E y v p| * |E y v q|) := by
      intro p q
      rw [dform]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_))
      refine (abs_add_three _ _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (B0 y v p), abs_of_nonneg (B0 y v q)]
    refine (sum_le_sum fun p _ => sum_le_sum fun q _ => pt p q).trans ?_
    rw [ex]
    have each : ∀ y v, ∑ p, ∑ q, (B y v p * |E y v q| + |E y v p| * B y v q + |E y v p| * |E y v q|) ≤ 24 * n := by
      intro y v
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, Brow]
      have e1 := Erow y v
      have e0 := Erow0 y v
      nlinarith
    refine (sum_le_sum fun y _ => sum_le_sum fun v _ => each y v).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have quad2 : ∑ p, ∑ q, Δ p q ^ 2 ≤ 96 * (n : ℝ) ^ 3 := by
    have pt : ∀ p q, Δ p q ^ 2 ≤ 4 * |Δ p q| := by
      intro p q
      rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (cw_change U x₁ x₂ p q) (abs_nonneg _)
    refine (sum_le_sum fun p _ => sum_le_sum fun q _ => pt p q).trans ?_
    simp only [← mul_sum]; linarith
  have q20 : 0 ≤ ∑ p, ∑ q, Δ p q ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have total : ssq a b U' - ssq a b U = 2 * (∑ p, ∑ q, cw a b U p q * Δ p q) + ∑ p, ∑ q, Δ p q ^ 2 := by
    unfold ssq
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by simp only [hΔ]; ring
  have fo := first_order (a := a) (b := b) U x₁ x₂
  have fo' : ∑ q, ∑ y, ∑ v, E y v q * MM a b U y v q = _ := fo
  rw [total, lin, fo']
  rw [abs_le] at quad1 ⊢
  constructor <;> linarith [quad1.1, quad1.2]
end

/-- The harmonic sum. -/
theorem sum_inv_le (hn : 0 < n) : ∑ s : Fin n, 1 / ((n - s.val : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∑ s : Fin n, 1 / ((n - s.val : ℕ) : ℝ) = (harmonic n : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun s => 1 / ((n - s : ℕ) : ℝ)) n, ← sum_range_reflect]
    unfold harmonic
    push_cast
    refine sum_congr rfl fun s hs => ?_
    have := mem_range.1 hs
    rw [show n - (n - 1 - s) = s + 1 by omega, one_div]; push_cast; rfl
  rw [e]
  refine (harmonic_le_one_add_log n).trans ?_
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.2 n0
  have l := Real.log_le_sub_one_of_pos s0
  have : Real.log n = 2 * Real.log (Real.sqrt n) := by rw [Real.log_sqrt n0.le]; ring
  rw [this]; linarith

/-- The variance of the sum of squares. -/
theorem ssq_var : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 30, ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a →
    LatinSeq.IsLatinSquare b → av (fun U => (ssq a b U - av (ssq a b)) ^ 2) ≤ C * Real.sqrt n * (n : ℝ) ^ 7 := by
  obtain ⟨C, C0, T⟩ := tr3_mean
  refine ⟨128 * (5 * C) + 2 * 128 ^ 2, by positivity, fun n hn a b ha hb => ?_⟩
  have hn0 : 0 < n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have r1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact n1
  set g : Perm (Fin n) → Fin n → Fin n → ℝ := fun U x u => GG a b U x u ^ 2 with hg
  have g0 : ∀ U x u, 0 ≤ g U x u := fun U x u => sq_nonneg _
  -- one exchange
  have one : ∀ (U : Perm (Fin n)) (x₁ x₂ : Fin n), (ssq a b (U * swap x₁ x₂) - ssq a b U) ^ 2 ≤
      128 * (g U x₁ (U x₂) + g U x₂ (U x₁) + g U x₁ (U x₁) + g U x₂ (U x₂)) + 2 * 128 ^ 2 * (n : ℝ) ^ 6 := by
    intro U x₁ x₂
    have h := ssq_change ha hb U x₁ x₂ hn0
    set A := GG a b U x₁ (U x₂)
    set B := GG a b U x₂ (U x₁)
    set D := GG a b U x₁ (U x₁)
    set E := GG a b U x₂ (U x₂)
    set z := ssq a b (U * swap x₁ x₂) - ssq a b U - 4 * (A + B - D - E) with hz
    have z2 : z ^ 2 ≤ (128 * (n : ℝ) ^ 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have e : ssq a b (U * swap x₁ x₂) - ssq a b U = 4 * (A + B - D - E) + z := by rw [hz]; ring
    rw [e]
    have s1 : (4 * (A + B - D - E) + z) ^ 2 ≤ 2 * (4 * (A + B - D - E)) ^ 2 + 2 * z ^ 2 := by
      nlinarith [sq_nonneg (4 * (A + B - D - E) - z)]
    have s2 : (A + B - D - E) ^ 2 ≤ 4 * (A ^ 2 + B ^ 2 + D ^ 2 + E ^ 2) := by
      nlinarith [sq_nonneg (A - B), sq_nonneg (A + D), sq_nonneg (A + E), sq_nonneg (B + D), sq_nonneg (B + E),
        sq_nonneg (D - E)]
    change _ ≤ 128 * (A ^ 2 + B ^ 2 + D ^ 2 + E ^ 2) + 2 * 128 ^ 2 * (n : ℝ) ^ 6
    have x : (128 * (n : ℝ) ^ 3) ^ 2 = 128 ^ 2 * (n : ℝ) ^ 6 := by ring
    rw [x] at z2
    linarith [show (4 * (A + B - D - E)) ^ 2 = 16 * (A + B - D - E) ^ 2 by ring]
  -- the sum over the exchanges, for a fixed `U`
  set wt : Fin n → ℝ := fun s => 1 / ((n - s.val : ℕ) : ℝ) with hwt
  have wt0 : ∀ s, 0 < wt s := fun s => one_div_pos.2 (np s)
  have wt1 : ∀ s, wt s ≤ 1 := fun s => by
    simp only [hwt]; rw [div_le_one (np s)]
    exact_mod_cast (show 1 ≤ n - s.val by have := s.isLt; omega)
  have card_wt : ∀ s : Fin n, wt s * ((pos n s).card : ℝ) = 1 := fun s => by
    simp only [hwt, card_pos]; have := np s; field_simp
  have inner : ∀ U : Perm (Fin n), ∑ s, wt s * ∑ j ∈ pos n s, (128 * (g U s (U j) + g U j (U s) + g U s (U s) +
      g U j (U j)) + 2 * 128 ^ 2 * (n : ℝ) ^ 6) ≤ 128 * (5 * Real.sqrt n * ((n : ℝ) ^ 2 * tr3 a b U)) +
        2 * 128 ^ 2 * (n : ℝ) ^ 7 := by
    intro U
    set G := ∑ x, ∑ u, g U x u with hG
    have Gle : G ≤ (n : ℝ) ^ 2 * tr3 a b U := GG_norm hb a U
    have G0 : 0 ≤ G := sum_nonneg fun _ _ => sum_nonneg fun _ _ => g0 _ _ _
    have drop : ∀ (f : Fin n → Fin n → ℝ), (∀ s j, 0 ≤ f s j) → ∑ s, wt s * ∑ j ∈ pos n s, f s j ≤ ∑ s, ∑ j, f s j := by
      intro f hf
      refine sum_le_sum fun s _ => ?_
      refine (mul_le_of_le_one_left (sum_nonneg fun j _ => hf s j) (wt1 s)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hf s j
    have p1 : ∑ s, wt s * ∑ j ∈ pos n s, g U s (U j) ≤ G := by
      refine (drop _ fun s j => g0 _ _ _).trans (le_of_eq ?_)
      exact sum_congr rfl fun s _ => Equiv.sum_comp U fun u => g U s u
    have p2 : ∑ s, wt s * ∑ j ∈ pos n s, g U j (U s) ≤ G := by
      refine (drop _ fun s j => g0 _ _ _).trans (le_of_eq ?_)
      rw [sum_comm]
      exact sum_congr rfl fun s _ => Equiv.sum_comp U fun u => g U s u
    have diag : ∑ s, g U s (U s) ≤ G :=
      sum_le_sum fun s _ => single_le_sum (f := fun u => g U s u) (fun u _ => g0 U s u) (mem_univ (U s))
    have p3 : ∑ s, wt s * ∑ _j ∈ pos n s, g U s (U s) ≤ G := by
      refine le_trans (le_of_eq (sum_congr rfl fun s _ => ?_)) diag
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, card_wt, one_mul]
    have p4 : ∑ s, wt s * ∑ j ∈ pos n s, g U j (U j) ≤ 2 * Real.sqrt n * G := by
      have : ∀ s, wt s * ∑ j ∈ pos n s, g U j (U j) ≤ wt s * G := fun s =>
        mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => g0 _ _ _).trans diag)
          (wt0 s).le
      refine (sum_le_sum fun s _ => this s).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_inv_le hn0) G0
    have p5 : ∑ s, wt s * ∑ _j ∈ pos n s, 2 * 128 ^ 2 * (n : ℝ) ^ 6 = 2 * 128 ^ 2 * (n : ℝ) ^ 7 := by
      have : ∀ s, wt s * ∑ _j ∈ pos n s, 2 * 128 ^ 2 * (n : ℝ) ^ 6 = 2 * 128 ^ 2 * (n : ℝ) ^ 6 := fun s => by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc, card_wt, one_mul]
      rw [sum_congr rfl fun s _ => this s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have e : ∑ s, wt s * ∑ j ∈ pos n s, (128 * (g U s (U j) + g U j (U s) + g U s (U s) + g U j (U j)) +
        2 * 128 ^ 2 * (n : ℝ) ^ 6) = 128 * (∑ s, wt s * ∑ j ∈ pos n s, g U s (U j) + ∑ s, wt s * ∑ j ∈ pos n s, g U j (U s) +
          ∑ s, wt s * ∑ _j ∈ pos n s, g U s (U s) + ∑ s, wt s * ∑ j ∈ pos n s, g U j (U j)) +
            ∑ s, wt s * ∑ _j ∈ pos n s, 2 * 128 ^ 2 * (n : ℝ) ^ 6 := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [sum_add_distrib, ← mul_sum]; ring
    rw [e, p5]
    have r0 : G ≤ Real.sqrt n * G := le_mul_of_one_le_left G0 r1
    have f : 5 * Real.sqrt n * G ≤ 5 * Real.sqrt n * ((n : ℝ) ^ 2 * tr3 a b U) := mul_le_mul_of_nonneg_left Gle (by positivity)
    linarith [show 5 * Real.sqrt n * G = 3 * (Real.sqrt n * G) + 2 * Real.sqrt n * G by ring]
  -- Poincaré
  refine (poincare (ssq a b)).trans ?_
  have step : ∑ s : Fin n, energy s (ssq a b) / ((n - s.val : ℕ) : ℝ) ≤ av fun U => ∑ s, wt s * ∑ j ∈ pos n s,
      (128 * (g U s (U j) + g U j (U s) + g U s (U s) + g U j (U j)) + 2 * 128 ^ 2 * (n : ℝ) ^ 6) := by
    rw [av_sum]
    refine sum_le_sum fun s _ => ?_
    rw [av_mul, av_sum, div_eq_inv_mul, ← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (wt0 s).le
    unfold energy
    exact sum_le_sum fun j _ => av_mono fun U => one U s j
  refine step.trans ((av_mono inner).trans ?_)
  have tm := T n hn a b ha hb
  have e : av (fun U => 128 * (5 * Real.sqrt n * ((n : ℝ) ^ 2 * tr3 a b U)) + 2 * 128 ^ 2 * (n : ℝ) ^ 7) =
      128 * (5 * Real.sqrt n * ((n : ℝ) ^ 2 * av (tr3 a b))) + 2 * 128 ^ 2 * (n : ℝ) ^ 7 := by
    rw [av_add, av_const, av_mul, av_mul, av_mul]
  rw [e]
  have x1 : 128 * (5 * Real.sqrt n * ((n : ℝ) ^ 2 * av (tr3 a b))) ≤ 128 * (5 * C) * Real.sqrt n * (n : ℝ) ^ 7 := by
    have := mul_le_mul_of_nonneg_left tm (show 0 ≤ 128 * (5 * Real.sqrt n) * (n : ℝ) ^ 2 by positivity)
    linarith [show 128 * (5 * Real.sqrt n) * (n : ℝ) ^ 2 * (C * (n : ℝ) ^ 5) = 128 * (5 * C) * Real.sqrt n * (n : ℝ) ^ 7 by ring]
  have x2 : 2 * 128 ^ 2 * (n : ℝ) ^ 7 ≤ 2 * 128 ^ 2 * Real.sqrt n * (n : ℝ) ^ 7 := by
    have := mul_le_mul_of_nonneg_left r1 (show 0 ≤ 2 * 128 ^ 2 * (n : ℝ) ^ 7 by positivity)
    linarith
  linarith

theorem varConc : VarConc := by
  intro δ hδ
  obtain ⟨C, C0, n₁, V⟩ := varV_close pairFormula
  obtain ⟨D, D0, n₂, L⟩ := av_errL tieMoment
  obtain ⟨S, S0, P⟩ := ssq_var
  set B : ℝ := 2 * C * (1 + D) with hB
  refine ⟨max (max n₁ n₂) (max 30 (max ⌈4 * B / δ⌉₊ ⌈(4 * S / δ ^ 2) ^ 2⌉₊)), fun n hn a b ha hb => ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have h3 : 30 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h4 : 4 * B / δ ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have h5 : (4 * S / δ ^ 2) ^ 2 ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set e2 := Real.exp (-2) with he2
  have e2p : 0 < e2 := Real.exp_pos _
  have e2l : e2 ≤ 1 := by rw [he2]; exact Real.exp_le_one_iff.2 (by norm_num)
  set c0 : ℝ := (n : ℝ) ^ 2 * (Real.exp (-1) - 5 / 2 * e2) with hc0
  set k : ℝ := e2 / (2 * (n : ℝ) ^ 2) with hk
  have k0 : 0 < k := by positivity
  set main : Perm (Fin n) → ℝ := fun U => c0 + k * pairsH a b U with hmain
  set err : Perm (Fin n) → ℝ := fun U => C * (n + errL a b U / (n : ℝ) ^ 3) with herr
  have close : ∀ U, |varV a b U - main U| ≤ err U := fun U => V n h1 a b hb U
  have err_mean : av err ≤ C * (1 + D) * n := by
    have : av err = C * (n + av (errL a b) / (n : ℝ) ^ 3) := by
      simp only [herr, av_mul, av_add, av_const, div_eq_inv_mul]
    rw [this]
    have q : av (errL a b) / (n : ℝ) ^ 3 ≤ D * n := by
      rw [div_le_iff₀ (by positivity)]; exact (L n h2 a b ha hb).trans (le_of_eq (by ring))
    have := mul_le_mul_of_nonneg_left (add_le_add (le_refl (n : ℝ)) q) C0
    linarith [show C * ((n : ℝ) + D * n) = C * (1 + D) * n by ring]
  have mean_close : |av (varV a b) - av main| ≤ av err := by
    rw [← av_sub]; exact (abs_av_le _).trans (av_mono close)
  have dev : ∀ U, main U - av main = k * (ssq a b U - av (ssq a b)) := by
    intro U
    have p : ∀ U, main U = (c0 + k * ((n : ℝ) ^ 3 - (n : ℝ) ^ 4)) + k * ssq a b U := fun U => by
      simp only [hmain]; rw [pairsH_eq hb a U]; ring
    have : av main = (c0 + k * ((n : ℝ) ^ 3 - (n : ℝ) ^ 4)) + k * av (ssq a b) := by
      rw [show main = fun U => (c0 + k * ((n : ℝ) ^ 3 - (n : ℝ) ^ 4)) + k * ssq a b U from funext p, av_add, av_const,
        av_mul]
    rw [p, this]; ring
  have sdev : av (fun U => |ssq a b U - av (ssq a b)|) ≤ δ * (n : ℝ) ^ 4 := by
    have pt : ∀ x : ℝ, |x| ≤ δ * (n : ℝ) ^ 4 / 2 + 1 / (2 * (δ * (n : ℝ) ^ 4)) * x ^ 2 := by
      intro x
      have w : 0 < δ * (n : ℝ) ^ 4 := by positivity
      have : δ * (n : ℝ) ^ 4 / 2 + 1 / (2 * (δ * (n : ℝ) ^ 4)) * x ^ 2 - |x| =
          (δ * (n : ℝ) ^ 4 - |x|) ^ 2 / (2 * (δ * (n : ℝ) ^ 4)) := by
        rw [← sq_abs x]; field_simp; ring
      have q : 0 ≤ (δ * (n : ℝ) ^ 4 - |x|) ^ 2 / (2 * (δ * (n : ℝ) ^ 4)) := by positivity
      linarith
    refine (av_mono fun U => pt _).trans ?_
    rw [av_add, av_const, av_mul]
    have v := mul_le_mul_of_nonneg_left (P n h3 a b ha hb) (show 0 ≤ 1 / (2 * (δ * (n : ℝ) ^ 4)) by positivity)
    have r : 4 * S / δ ^ 2 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le h5
    have rr : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt n0.le
    have s0 := Real.sqrt_nonneg (n : ℝ)
    have fin : 1 / (2 * (δ * (n : ℝ) ^ 4)) * (S * Real.sqrt n * (n : ℝ) ^ 7) ≤ δ * (n : ℝ) ^ 4 / 2 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      have h : 4 * S ≤ Real.sqrt n * δ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at r
      have := mul_le_mul_of_nonneg_right h (show 0 ≤ Real.sqrt n * (n : ℝ) ^ 7 / 4 by positivity)
      have x : Real.sqrt n * δ ^ 2 * (Real.sqrt n * (n : ℝ) ^ 7 / 4) = δ ^ 2 * (n : ℝ) ^ 8 / 4 := by
        calc _ = (Real.sqrt n * Real.sqrt n) * (δ ^ 2 * (n : ℝ) ^ 7 / 4) := by ring
          _ = _ := by rw [rr]; ring
      have y : 2 * (δ * (n : ℝ) ^ 4) * (δ * (n : ℝ) ^ 4 / 2) = δ ^ 2 * (n : ℝ) ^ 8 := by ring
      have z : 0 ≤ δ ^ 2 * (n : ℝ) ^ 8 := by positivity
      rw [y]
      linarith [show 4 * S * (Real.sqrt n * (n : ℝ) ^ 7 / 4) = S * Real.sqrt n * (n : ℝ) ^ 7 by ring]
    linarith
  have pt : ∀ U, |varV a b U - av (varV a b)| ≤ err U + (k * |ssq a b U - av (ssq a b)| + av err) := by
    intro U
    have e : varV a b U - av (varV a b) = (varV a b U - main U) + (main U - av main) + -(av (varV a b) - av main) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, dev U, abs_mul, abs_of_pos k0]
    linarith [close U, mean_close]
  have split : av (fun U => err U + (k * |ssq a b U - av (ssq a b)| + av err)) =
      av err + (k * av (fun U => |ssq a b U - av (ssq a b)|) + av err) := by
    have s1 := av_add err fun U => k * |ssq a b U - av (ssq a b)| + av err
    have s2 := av_add (fun U => k * |ssq a b U - av (ssq a b)|) fun _ => av err
    have s3 := av_mul k fun U => |ssq a b U - av (ssq a b)|
    rw [s1, s2, s3, av_const]
  refine (av_mono pt).trans ((le_of_eq split).trans ?_)
  have t1 : k * av (fun U => |ssq a b U - av (ssq a b)|) ≤ δ / 2 * (n : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left sdev k0.le).trans ?_
    have : k * (δ * (n : ℝ) ^ 4) = e2 * (δ / 2 * (n : ℝ) ^ 2) := by rw [hk]; field_simp
    rw [this]; exact mul_le_of_le_one_left (by positivity) e2l
  have t2 : B * n ≤ δ / 4 * (n : ℝ) ^ 2 := by
    have h : 4 * B ≤ n * δ := by rwa [div_le_iff₀ hδ] at h4
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ) / 4 by positivity)
    linarith [show 4 * B * ((n : ℝ) / 4) = B * n by ring, show (n : ℝ) * δ * ((n : ℝ) / 4) = δ / 4 * (n : ℝ) ^ 2 by ring]
  have t3 : 0 ≤ δ * (n : ℝ) ^ 2 := by positivity
  linarith [show B * (n : ℝ) = 2 * (C * (1 + D) * n) by rw [hB]; ring]

end Superposition
