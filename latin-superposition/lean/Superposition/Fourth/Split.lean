module

public import Superposition.Fourth.Tools

/-!
# The increment, up to functions of one variable

On the free cells `(y, v)` the value after the next edge is a function of `y`, plus a function of `v`, plus
`rest - load`, where `load y v` is a sum over the pairs whose target contains the cell, and `rest` is small.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- The weight of a pair with `w` free cells, when `N` lines are free. -/
noncomputable def psi (N w : ℕ) : ℝ := 2 * gg (N - 1) (w - 1) - gg (N - 1) w

/-- The second difference. -/
noncomputable def gam (N w : ℕ) : ℝ := gg (N - 1) (w - 2) - 2 * gg (N - 1) (w - 1) + gg (N - 1) w

/-- The sum of the weights of the living pairs whose target contains the cell `(y, v)`. -/
noncomputable def load (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (y v : Fin n) : ℝ :=
  ∑ p, if tg a b U p y = v then (if Alive a b U σ τ t p then psi (n - t) (cells a b U σ τ t p) else 0) else 0

/-- The remainder. -/
noncomputable def rest (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (y v : Fin n) : ℝ :=
  ∑ p, if Alive a b U σ τ t p ∧ tg a b U p y ≠ v ∧ tg a b U p y ∈ unused τ t ∧
    (tg a b U p).symm v ∈ unused σ t then gam (n - t) (cells a b U σ τ t p) else 0

theorem cells_le (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) (p : Fin n × Fin n) :
    cells a b U σ τ t p ≤ n - t := (card_filter_le _ _).trans (card_unused σ t).le

/-- **The decomposition.** -/
theorem martNext_split (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) : ∃ (A0 : ℝ) (A1 A2 : Fin n → ℝ),
    ∀ y ∈ unused σ t, ∀ v ∈ unused τ t,
      martNext a b U σ τ t y v = A0 + A1 y + A2 v + (rest a b U σ τ t y v - load a b U σ τ t y v) := by
  set N := n - t with hN
  set w : Fin n × Fin n → ℕ := fun p => cells a b U σ τ t p with hw
  refine ⟨∑ p, if Alive a b U σ τ t p then gg (N - 1) (w p) else 0,
    fun y => ∑ p, if Alive a b U σ τ t p ∧ tg a b U p y ∈ unused τ t then gg (N - 1) (w p - 1) - gg (N - 1) (w p) else 0,
    fun v => ∑ p, if Alive a b U σ τ t p ∧ (tg a b U p).symm v ∈ unused σ t then
      gg (N - 1) (w p - 1) - gg (N - 1) (w p) else 0, fun y hy v hv => ?_⟩
  unfold martNext rest load
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  set P := tg a b U p with hP
  by_cases al : Alive a b U σ τ t p
  swap
  · simp [al]
  simp only [al, true_and, if_true]
  by_cases hit : P y = v
  · have hs : P.symm v = y := by rw [← hit, symm_apply_apply]
    rw [if_neg (not_not.2 hit), if_pos (hit ▸ hv), if_pos (hs.symm ▸ hy), if_neg fun h => h.1 hit, if_pos hit]
    unfold psi; ring
  rw [if_pos hit, next_card, if_neg hit]
  have ne : y ≠ P.symm v := fun e => hit (by rw [e, apply_symm_apply])
  set C := (unused σ t).filter fun z => P z ∈ unused τ t with hC
  have cw : C.card = w p := rfl
  have wc : cells a b U σ τ t p = w p := rfl
  rw [wc]
  have yC : y ∈ C ↔ P y ∈ unused τ t := ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨hy, h⟩⟩
  have sC : P.symm v ∈ C ↔ P.symm v ∈ unused σ t :=
    ⟨fun h => (mem_filter.1 h).1, fun h => mem_filter.2 ⟨h, by rw [apply_symm_apply]; exact hv⟩⟩
  by_cases r : P y ∈ unused τ t <;> by_cases c : P.symm v ∈ unused σ t
  · rw [if_pos r, if_pos c, if_pos ⟨hit, r, c⟩, card_erase_of_mem (mem_erase.2 ⟨ne.symm, sC.2 c⟩),
      card_erase_of_mem (yC.2 r), cw, show w p - 1 - 1 = w p - 2 by omega]
    unfold gam; ring
  · rw [if_pos r, if_neg c, if_neg fun h => c h.2.2, erase_eq_of_notMem fun h => c (sC.1 (mem_erase.1 h).2),
      card_erase_of_mem (yC.2 r), cw]
    ring
  · rw [if_neg r, if_pos c, if_neg fun h => r h.2.1, card_erase_of_mem (mem_erase.2 ⟨ne.symm, sC.2 c⟩),
      erase_eq_of_notMem fun h => r (yC.1 h), cw]
    ring
  · rw [if_neg r, if_neg c, if_neg fun h => r h.2.1, erase_eq_of_notMem fun h => c (sC.1 (mem_erase.1 h).2),
      erase_eq_of_notMem fun h => r (yC.1 h), cw]
    ring

/-- The increments are controlled by `load` and `rest`. -/
theorem incr_four (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t : ℕ} (ht : t < n) (μ : ℝ) :
    freeMean σ τ t (fun y v => incr a b U σ τ t y v ^ 4) ≤
      2048 * (freeMean σ τ t (fun y v => rest a b U σ τ t y v ^ 4) +
        freeMean σ τ t fun y v => (load a b U σ τ t y v - μ) ^ 4) := by
  obtain ⟨A0, A1, A2, e⟩ := martNext_split a b U σ τ t
  obtain ⟨c1, c2⟩ := centred n a b U σ τ t ht
  have h := dc_four (card_unused σ t) (card_unused τ t) (Nat.sub_pos_of_lt ht)
    (f := incr a b U σ τ t) (g := fun y v => rest a b U σ τ t y v - load a b U σ τ t y v)
    (A0 := A0 - mart a b U σ τ t) (A1 := A1) (A2 := A2)
    (fun y hy v hv => by unfold incr; rw [e y hy v hv]; ring) c1 c2 (-μ)
  rw [← freeMean_add, ← freeMean_mul]
  unfold freeMean
  refine div_le_div_of_nonneg_right (h.trans ?_) (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  have := add_four (rest a b U σ τ t y v) (-(load a b U σ τ t y v - μ))
  rw [show rest a b U σ τ t y v + -(load a b U σ τ t y v - μ) =
    rest a b U σ τ t y v - load a b U σ τ t y v - -μ by ring,
    show (-(load a b U σ τ t y v - μ)) ^ 4 = (load a b U σ τ t y v - μ) ^ 4 by ring] at this
  linarith

/-! ## Bounds for the weights -/

theorem psi_le {N w : ℕ} (hw : w ≤ N) (hN : 0 < N) : |psi N w| ≤ 6 := by
  unfold psi
  have a := gg_two (N - 1) (w - 1) (by omega)
  have b := gg_two (N - 1) w (by omega)
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem psi_step {N w : ℕ} (hw : w + 1 ≤ N) : |psi N w - psi N (w + 1)| ≤ 12 / N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rcases Nat.lt_or_ge N 2 with h | h
  · have N1 : N = 1 := by omega
    have a := psi_le (w := w) (N := N) (by omega) (by omega)
    have b := psi_le hw (by omega)
    rw [N1] at a b ⊢
    rw [abs_le] at a b ⊢
    constructor <;> norm_num <;> linarith [a.1, a.2, b.1, b.2]
  have M0 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have two : 2 / ((N - 1 : ℕ) : ℝ) ≤ 4 / N := by
    rw [div_le_div_iff₀ M0 N0]
    have : (N : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 2 * (N - 1) by omega)
    linarith
  have a : |gg (N - 1) w - gg (N - 1) (w + 1)| ≤ 4 / N := (gg_lip (by omega) (by omega)).trans two
  have b : |gg (N - 1) (w - 1) - gg (N - 1) w| ≤ 4 / N := by
    rcases Nat.eq_zero_or_pos w with z | z
    · rw [z]; simp; positivity
    · have := (gg_lip (N := N - 1) (w := w - 1) (by omega) (by omega)).trans two
      rwa [Nat.sub_add_cancel z] at this
  unfold psi
  rw [Nat.add_sub_cancel]
  have e : (12 : ℝ) / N = 3 * (4 / N) := by ring
  rw [e]
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem psi_lip {N : ℕ} : ∀ {w w' : ℕ}, w ≤ w' → w' ≤ N → |psi N w - psi N w'| ≤ 12 / N * ((w' : ℝ) - w) := by
  intro w w' h h'
  induction w', h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have a := ih (by omega)
    have b := psi_step h'
    have := abs_add_le (psi N w - psi N k) (psi N k - psi N (k + 1))
    rw [sub_add_sub_cancel] at this
    push_cast
    have e : 12 / (N : ℝ) * ((k : ℝ) + 1 - w) = 12 / N * ((k : ℝ) - w) + 12 / N := by ring
    rw [e]; linarith

theorem psi_lip' {N w w' : ℕ} (h : w ≤ N) (h' : w' ≤ N) : |psi N w - psi N w'| ≤ 12 / N * |(w : ℝ) - w'| := by
  rcases le_total w w' with q | q
  · have := psi_lip q h'
    rw [abs_sub_comm (w : ℝ), abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast q : (w : ℝ) ≤ w'))]; exact this
  · have := psi_lip q h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast q : (w' : ℝ) ≤ w))]; exact this

theorem gam_le {N w : ℕ} (hw : w ≤ N) (h2 : 2 ≤ w) : |gam N w| ≤ 36 / (N : ℝ) ^ 2 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rcases Nat.lt_or_ge N 3 with h | h
  · have hN : N = 2 := by omega
    have hw' : w = 2 := by omega
    subst hN; subst hw'
    unfold gam
    have a := gg_two (2 - 1) (2 - 2) (by norm_num)
    have b := gg_two (2 - 1) (2 - 1) (by norm_num)
    have c := gg_two (2 - 1) 2 (by norm_num)
    rw [abs_le] at a b c ⊢
    norm_num at *
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 2 := ⟨w - 2, by omega⟩
  have e : gam (M + 3) (u + 2) = gg M u / (((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
    unfold gam
    simp only [show M + 3 - 1 = M + 2 by omega, show u + 2 - 2 = u by omega, show u + 2 - 1 = u + 1 by omega]
    rw [gg_succ (M + 2) (u + 1), gg_succ (M + 2) u, show M + 2 - 1 = M + 1 by omega, gg_succ (M + 1) u,
      show M + 1 - 1 = M by omega]
    have a : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have b : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    field_simp; ring
  have a : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := by positivity
  rw [e, abs_div, abs_of_pos a, div_le_div_iff₀ a (by positivity)]
  have g := gg_two M u (by omega)
  have k : ((M + 3 : ℕ) : ℝ) ^ 2 ≤ 18 * (((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
    push_cast; nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  calc |gg M u| * ((M + 3 : ℕ) : ℝ) ^ 2 ≤ 2 * (18 * (((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ))) :=
        mul_le_mul g k (by positivity) (by norm_num)
    _ = _ := by ring

end Superposition
