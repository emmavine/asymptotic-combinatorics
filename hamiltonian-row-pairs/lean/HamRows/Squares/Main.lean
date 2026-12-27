module

public import HamRows.Squares.Small
public import HamRows.Reveal.Main

/-!
# Lemma 6.2

* In probability: `core_small` for the reversed rows, and the distance of the laws.
* In mean: `Φ` and `min (Φ, B)`, `B = O(n^(10 δ))`, have the same mean up to the tail of the row sums; for `min (Φ, B)` the reversal costs
  `4 B tvDist`, which is small since `10 δ` is less than the exponent of the distance of the laws.
-/

@[expose] public section

namespace HamRows.Squares

open Finset Equiv Intercalates Filter
open Schedules (Kern)
open scoped Classical Topology

noncomputable section

variable {n m : ℕ}

/-! ## The distance of the laws -/

theorem dist_small : ∃ c > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, 1000 * m ≤ n → LatinSeq.tvDist n m ≤ C * (n : ℝ) ^ (-c) := by
  obtain ⟨c, hc, C, n₀, H⟩ := Variance.Rate.entropyRate
  refine ⟨c / 2, by positivity, √|C|, Real.sqrt_nonneg _, max n₀ 10, fun n hn m hm => ?_⟩
  have n10 : 10 ≤ n := (le_max_right _ _).trans hn
  have n1 : (10 : ℝ) ≤ n := by exact_mod_cast n10
  have n0 : (0 : ℝ) < n := by linarith
  have blk : LatinSeq.blockSize n ≤ n / 2 := by
    have a : (LatinSeq.blockSize n : ℝ) ≤ √(n : ℝ) := by
      refine (Nat.floor_le (by positivity)).trans ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have b : √(n : ℝ) ≤ n / 3 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have c : (3 * LatinSeq.blockSize n : ℝ) ≤ n := by linarith
    have c : 3 * LatinSeq.blockSize n ≤ n := by exact_mod_cast c
    omega
  refine (LatinSeq.tvDist_le (by omega)).trans ?_
  have h := H n ((le_max_left _ _).trans hn) m (by omega)
  have h' : LatinSeq.relEnt n m ≤ |C| * (n : ℝ) ^ (-c) := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  refine (Real.sqrt_le_sqrt h').trans (le_of_eq ?_)
  rw [Real.sqrt_mul (abs_nonneg C), Real.sqrt_eq_rpow ((n : ℝ) ^ (-c)), ← Real.rpow_mul n0.le]
  congr 2; ring

/-! ## The rows have few Hamiltonian pairs -/

theorem row_tail {w P : ℝ} (hm : 2 * m ≤ n) (H : ∀ h : List (Perm (Fin n)), Rect h → h.length < m →
    ex (hostG h) (fun σ => if w ≤ Wh h σ then 1 else 0) ≤ P) {s : ℕ} (hs : s < m) :
    (qKern n).pr m (fun h => w ≤ Wh (h.take s) (row h s)) ≤ P := by
  have e : (fun h : List (Perm (Fin n)) => w ≤ Wh (h.take s) (row h s)) =
      fun h => (fun l : List (Perm (Fin n)) => w ≤ Wh (l.take s) (row l s)) (h.take (s + 1)) := funext fun h => by
    dsimp only
    rw [List.take_take, min_eq_left (Nat.le_succ s), row_take (Nat.lt_succ_self s)]
  rw [e, Schedules.pr_take (qKern n) (by omega : s + 1 ≤ m) fun l => w ≤ Wh (l.take s) (row l s)]
  unfold Kern.pr
  rw [Kern.E_succ_real]
  refine (E_mono_rect (g := fun _ => P) (by omega) fun h hl hh => ?_).trans (Kern.E_const _ _ _ _).le
  rw [mean_ex (nextSet_nonempty hh (by omega))]
  refine le_trans (le_of_eq ?_) (H h hh (by omega))
  refine congrArg _ (funext fun σ => ?_)
  refine if_congr ?_ rfl rfl
  rw [← hl]
  change w ≤ Wh ((h ++ [σ]).take h.length) (row (h ++ [σ]) h.length) ↔ _
  rw [List.take_left' rfl, row_last]

theorem inner_le {u : ℕ → ℕ → ℝ} (hu : Coef u) {h : List (Perm (Fin n))} (hn : h.length ≤ n) {s : ℕ} (hs : s < h.length) :
    |∑ r ∈ range s, u r s * (hamI (row h r) (row h s) - Real.exp 1 / n)| ≤ Wh (h.take s) (row h s) + 3 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have len : (h.take s).length = s := by rw [List.length_take]; omega
  unfold Wh
  rw [len]
  have one : ∀ r ∈ range s, |u r s * (hamI (row h r) (row h s) - Real.exp 1 / n)| ≤ hamI (row (h.take s) r) (row h s) + 3 / n := by
    intro r hr
    rw [row_take (mem_range.1 hr), abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hu r s)).trans ((abs_sub _ _).trans ?_)
    rw [abs_of_nonneg (hamI_nonneg _ _), abs_of_nonneg (by positivity)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right e3 n0.le)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have : (s : ℝ) ≤ n := by exact_mod_cast (by omega : s ≤ n)
  rw [← mul_div_assoc, div_le_iff₀ n0]; linarith

theorem PhiL_nonneg (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : 0 ≤ PhiL u h := by
  unfold PhiL
  refine div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))

theorem PhiL_le {u : ℕ → ℕ → ℝ} (hu : Coef u) {h : List (Perm (Fin n))} (hn : h.length ≤ n) (h0 : 0 < h.length) {c w : ℝ} (hc : 0 < c)
    (hV : c * h.length ≤ Vu u h.length n) (hw : 3 ≤ w) (H : ∀ s < h.length, Wh (h.take s) (row h s) ≤ w) : PhiL u h ≤ 4 * w ^ 2 / c := by
  have l0 : (0 : ℝ) < h.length := by exact_mod_cast h0
  rw [PhiL_eq, div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hV) hc]
  have one : ∀ s ∈ range h.length, (∑ r ∈ range s, u r s * (hamI (row h r) (row h s) - Real.exp 1 / n)) ^ 2 ≤ 4 * w ^ 2 := by
    intro s hs
    have hs := mem_range.1 hs
    have := (inner_le hu hn hs).trans (by linarith [H s hs] : _ ≤ 2 * w)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (le_of_eq (by ring))
  have s := sum_le_sum one
  rw [sum_const, card_range, nsmul_eq_mul] at s
  have a := mul_le_mul_of_nonneg_right s hc.le
  have b := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 4 * w ^ 2)
  linarith

/-! ## The mean -/

theorem min_close {x B : ℝ} (hB : 1 ≤ B) : |min x B - 1| ≤ |x - 1| := by
  rcases le_total x B with q | q
  · rw [min_eq_left q]
  · rw [min_eq_right q, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- The mean of `Φ`, from the reversed sum, the distance of the laws and the tail of the row sums. -/
theorem mean_close {u : ℕ → ℕ → ℝ} (hu : Coef u) (hm : 2 * m ≤ n) (m0 : 0 < m) (n3 : 3 ≤ n) {c w P ε d : ℝ} (hc : 0 < c)
    (hV : c * m ≤ Vu u m n) (hw : 3 ≤ w) (hB : 1 ≤ 4 * w ^ 2 / c) (H : ∀ h : List (Perm (Fin n)), Rect h → h.length < m →
      ex (hostG h) (fun σ => if w ≤ Wh h σ then 1 else 0) ≤ P) (core : (qKern n).E m (fun h => |PhiL u h.reverse - 1|) [] ≤ ε)
    (hd : LatinSeq.tvDist n m ≤ d) :
    |(qKern n).E m (PhiL u) [] - 1| ≤ ε + 4 * (4 * w ^ 2 / c) * d + 4 * (n : ℝ) ^ 2 / c * (m * P) := by
  set B := 4 * w ^ 2 / c with hBd
  have B0 : 0 < B := by linarith
  have mn : m ≤ n := by omega
  have n3r : (3 : ℝ) ≤ n := by exact_mod_cast n3
  -- the reversal, for the truncated sum
  have rev := rev_close mn (fun h => B⁻¹ * min (PhiL u h) B) fun h => by
    have a : 0 ≤ min (PhiL u h) B := le_min (PhiL_nonneg u h) B0.le
    rw [abs_of_nonneg (by positivity), inv_mul_le_iff₀ B0, mul_one]
    exact min_le_right _ _
  rw [Kern.E_mul, Kern.E_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 B0), inv_mul_le_iff₀ B0] at rev
  have rev' : |(qKern n).E m (fun h => min (PhiL u h) B) [] - (qKern n).E m (fun h => min (PhiL u h.reverse) B) []| ≤ 4 * B * d := by
    refine rev.trans ?_
    have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 * B); linarith
  have near : |(qKern n).E m (fun h => min (PhiL u h.reverse) B) [] - 1| ≤ ε := by
    have e : (qKern n).E m (fun h => min (PhiL u h.reverse) B) [] - 1 = (qKern n).E m (fun h => min (PhiL u h.reverse) B - 1) [] := by
      rw [Kern.E_sub, Kern.E_const]
    rw [e, ← Real.norm_eq_abs]
    refine (Kern.norm_E_le _ m _ _).trans (le_trans (Kern.E_mono _ fun h _ => ?_) core)
    exact min_close hB
  -- the truncation
  have low : (qKern n).E m (fun h => min (PhiL u h) B) [] ≤ (qKern n).E m (PhiL u) [] := Kern.E_mono _ fun h _ => min_le_left _ _
  have up : (qKern n).E m (PhiL u) [] ≤ (qKern n).E m (fun h => min (PhiL u h) B) [] + 4 * (n : ℝ) ^ 2 / c * (m * P) := by
    have pt : (qKern n).E m (PhiL u) [] ≤ (qKern n).E m (fun h => min (PhiL u h) B + 4 * (n : ℝ) ^ 2 / c *
        ∑ s ∈ range m, if w ≤ Wh (h.take s) (row h s) then (1 : ℝ) else 0) [] := by
      refine Kern.E_mono _ fun h hl => ?_
      have hl : h.length = m := by simpa using hl
      have z : ∀ s ∈ range m, (0 : ℝ) ≤ if w ≤ Wh (h.take s) (row h s) then (1 : ℝ) else 0 := fun s _ => by split_ifs <;> norm_num
      by_cases q : ∃ s < m, w ≤ Wh (h.take s) (row h s)
      · obtain ⟨s, hs, q⟩ := q
        have a : (1 : ℝ) ≤ ∑ s ∈ range m, if w ≤ Wh (h.take s) (row h s) then (1 : ℝ) else 0 :=
          le_trans (by rw [if_pos q]) (single_le_sum z (mem_range.2 hs))
        have b := PhiL_le hu (h := h) (by omega) (by omega) hc (by rw [hl]; exact hV) n3r fun s hs => by
          unfold Wh
          refine (sum_le_sum fun r _ => hamI_le_one _ _).trans ?_
          rw [sum_const, card_range, nsmul_eq_mul, mul_one, List.length_take]
          exact_mod_cast (by omega : min s h.length ≤ n)
        have g : 0 ≤ 4 * (n : ℝ) ^ 2 / c := by positivity
        have a' := mul_le_mul_of_nonneg_left a g
        have mp : 0 ≤ min (PhiL u h) B := le_min (PhiL_nonneg u h) B0.le
        linarith
      · push Not at q
        have b := PhiL_le hu (h := h) (by omega) (by omega) hc (by rw [hl]; exact hV) hw fun s hs => (q s (by omega)).le
        rw [min_eq_left b]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg z))
    refine pt.trans ?_
    rw [Kern.E_add, Kern.E_mul, Kern.E_sum]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (sum_le_sum fun s hs => row_tail (w := w) (P := P) hm H (mem_range.1 hs)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have r := abs_le.1 rev'
  have q := abs_le.1 near
  have P0 : 0 ≤ 4 * (n : ℝ) ^ 2 / c * (m * P) := by linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The lemma -/

theorem squaresAt (PN : PairNear) (DS : DeltaSmall) (TT : Tails) : Squares := by
  obtain ⟨c, hc, C, C0, n₁, TV⟩ := dist_small
  set δ := min (1 / 100) (c / 20) with hδ
  have δ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have δ1 : δ ≤ 1 / 100 := min_le_left _ _
  have δc : 20 * δ ≤ c := by have := min_le_right (1 / 100) (c / 20); linarith
  set κ := δ / 1000 with hκ
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ 1 / 1000 := by rw [hκ]; linarith
  have κδ : 50 * κ ≤ δ := by rw [hκ]; linarith
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have thousand : ∀ {n m : ℕ}, (m : ℝ) ≤ κ * n → 1000 * m ≤ n := fun {n m} hm => by
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (1000 * m : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  refine ⟨κ, κ0, κ1, fun c₁ hc₁ ε hε => ?_, fun c₁ hc₁ c₂ hc₂ ε hε => ?_⟩
  · -- in probability
    obtain ⟨L, L0, n₂, core⟩ := core_small δ0 δ1 κ0 κ1 κδ PN DS TT hc₁ (show 0 < ε ^ 2 / 2 by positivity)
    have lim : Tendsto (fun n : ℕ => 4 * (C * (n : ℝ) ^ (-c))) atTop (𝓝 (4 * (C * 0))) :=
      (((tendsto_rpow_neg_atTop hc).comp cast).const_mul C).const_mul 4
    rw [mul_zero, mul_zero] at lim
    obtain ⟨n₃, small⟩ := eventually_atTop.1 ((tendsto_order.1 lim).2 (ε / 2) (by positivity))
    refine ⟨L, max n₁ (max n₂ n₃), fun n hn m hm hL u hu hV => ?_⟩
    have hd := TV n ((le_max_left _ _).trans hn) m (thousand hm)
    have hs := small n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    obtain ⟨-, hcore⟩ := core n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) m hm hL u hu hV
    have mn : m ≤ n := by have := thousand hm; omega
    have rev := rev_close mn (fun h => if ε < |PhiL u h - 1| then (1 : ℝ) else 0) fun h => by split_ifs <;> norm_num
    have mk : (qKern n).E m (fun h => if ε < |PhiL u h.reverse - 1| then (1 : ℝ) else 0) [] ≤ ε⁻¹ * (ε ^ 2 / 2) := by
      refine le_trans (Kern.E_mono (qKern n) (g := fun h => ε⁻¹ * |PhiL u h.reverse - 1|) fun h _ => ?_) ?_
      · split_ifs with q
        · rw [← div_eq_inv_mul, le_div_iff₀ hε, one_mul]; exact q.le
        · positivity
      · rw [Kern.E_mul]; exact mul_le_mul_of_nonneg_left hcore (by positivity)
    have e : ε⁻¹ * (ε ^ 2 / 2) = ε / 2 := by field_simp
    rw [e] at mk
    have := (abs_le.1 rev).2
    unfold Kern.pr
    linarith
  · -- in mean
    obtain ⟨L, L0, n₂, core⟩ := core_small δ0 δ1 κ0 κ1 κδ PN DS TT hc₁ (show 0 < ε / 3 by positivity)
    obtain ⟨C', n₃, T⟩ := TT δ δ0 δ1 κ κ0 κ1 κδ
    obtain ⟨n₄, n44, big⟩ := Reveal.num_joint (δ := 2 * δ) (c := 1) (by positivity) one_pos
    set c' := c₁ * c₂ with hc'
    have c'0 : 0 < c' := by positivity
    have lim : Tendsto (fun n : ℕ => 16 * C / c' * (n : ℝ) ^ (-(c - 10 * δ))) atTop (𝓝 (16 * C / c' * 0)) :=
      ((tendsto_rpow_neg_atTop (by linarith)).comp cast).const_mul _
    rw [mul_zero] at lim
    have F1 := (tendsto_order.1 lim).2 (ε / 3) (by positivity)
    have F2 := ((tendsto_rpow_atTop (show 0 < 5 * δ by positivity)).comp cast).eventually_ge_atTop (max 3 c')
    have F3 := cast.eventually_ge_atTop (max (L / c₂ ^ 2) (24 / (c' * ε)))
    obtain ⟨n₅, EV⟩ := eventually_atTop.1 (F1.and (F2.and F3))
    refine ⟨max (max n₁ n₂) (max (max n₃ n₄) n₅), fun n hn m hm hm2 u hu hV => ?_⟩
    have N1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have N2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have N3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have N4 : n₄ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    obtain ⟨G1, G2, G3⟩ := EV n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have n4 : 4 ≤ n := n44.trans N4
    have n0r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have m1000 := thousand hm
    have m0r : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm2
    have m0 : 0 < m := by exact_mod_cast m0r
    have V' : c' * m ≤ Vu u m n := by
      refine le_trans ?_ hV
      rw [le_div_iff₀ n0r, hc']
      have := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ c₁ * m)
      linarith
    have hL : L * n ≤ (m : ℝ) ^ 2 := by
      have a := (le_max_left _ _).trans G3
      rw [div_le_iff₀ (by positivity)] at a
      have b := mul_le_mul_of_nonneg_right a n0r.le
      have d : (c₂ * n) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm2 2
      linarith
    obtain ⟨-, hcore⟩ := core n N2 m hm hL u hu hV
    set w := (n : ℝ) ^ (5 * δ) with hw
    have w3 : 3 ≤ w := (le_max_left _ _).trans G2
    have wc : c' ≤ w := (le_max_right _ _).trans G2
    have tail : ∀ h : List (Perm (Fin n)), Rect h → h.length < m →
        ex (hostG h) (fun σ => if w ≤ Wh h σ then 1 else 0) ≤ 2 * Real.exp (-((n : ℝ) ^ (2 * δ))) := by
      intro h hh hl
      have hl' : (h.length : ℝ) ≤ κ * n := (Nat.cast_le.2 hl.le).trans hm
      have := (T n N3 h hh hl').2.1 w (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))
      rwa [hw, ← Real.rpow_add n0r, show 5 * δ + -(3 * δ) = 2 * δ by ring] at this
    have hB : 1 ≤ 4 * w ^ 2 / c' := by
      rw [le_div_iff₀ c'0]; nlinarith
    have main := mean_close hu (by omega) m0 (by omega) c'0 V' w3 hB tail hcore (TV n N1 m m1000)
    refine main.trans ?_
    have t1 : 4 * (4 * w ^ 2 / c') * (C * (n : ℝ) ^ (-c)) ≤ ε / 3 := by
      refine le_trans (le_of_eq ?_) G1.le
      have : (n : ℝ) ^ (-(c - 10 * δ)) = w ^ 2 * (n : ℝ) ^ (-c) := by
        rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul n0r.le, ← Real.rpow_add n0r]; congr 1; push_cast; ring
      rw [this]; ring
    have t2 : 4 * (n : ℝ) ^ 2 / c' * (m * (2 * Real.exp (-((n : ℝ) ^ (2 * δ))))) ≤ ε / 3 := by
      have a := (big n N4).2
      rw [one_mul] at a
      set E := Real.exp ((n : ℝ) ^ (2 * δ)) with hE
      have E0 : 0 < E := Real.exp_pos _
      rw [Real.exp_neg, ← hE]
      have b : (n : ℝ) ^ 3 * E⁻¹ ≤ 1 / n := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ E0 n0r]
        have : (n : ℝ) ^ 3 * n ≤ (n : ℝ) ^ 3 * (n + 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have mn : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
      have d := (le_max_right _ _).trans G3
      rw [div_le_iff₀ (by positivity)] at d
      calc 4 * (n : ℝ) ^ 2 / c' * (m * (2 * E⁻¹)) ≤ 4 * (n : ℝ) ^ 2 / c' * (n * (2 * E⁻¹)) := by gcongr
        _ = 8 / c' * ((n : ℝ) ^ 3 * E⁻¹) := by ring
        _ ≤ 8 / c' * (1 / n) := by gcongr
        _ ≤ ε / 3 := by
            rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

theorem stepSquares : StepSquares := squaresAt

end

end HamRows.Squares
