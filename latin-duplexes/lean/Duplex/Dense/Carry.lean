module

public import Duplex.Dense.Projection

@[expose] public section

/-!
# Small lifts of close phases differ by an additive function

`Extends L act D S C`: the domain `D` is inside the letters `act`, each of them has at least `0.09 n` cells in `D`, and the
larger domain `C` has its letters in `S`; each letter of `S` which is not in `act` has a cell of `C` with its two other letters
in `act`. Lifts of maximum `1 / 100` are small enough: there is no integer carry on `C`.
-/

namespace Duplex.Dense
open Finset ProperPlex

noncomputable section

variable {n : ℕ} {L : Square n} {act S : Finset (Letter n)} {D C : Finset (Cell n)} {ρ : Cell n → ℝ} {g : ℝ}
  {θ θ' ψ : Phase n} {z z' : Cell n → ℝ}

structure Extends (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) (S : Finset (Letter n))
    (C : Finset (Cell n)) : Prop where
  square : Duplex.IsLatin L
  inside : ∀ e ∈ D, latin L e ⊆ act
  degree : ∀ v ∈ act, 0.09 * (n : ℝ) ≤ #{e ∈ D | v ∈ latin L e}
  sub : D ⊆ C
  active : act ⊆ S
  letters : ∀ e ∈ C, latin L e ⊆ S
  reach : ∀ v ∈ S, v ∉ act → ∃ e ∈ C, v ∈ latin L e ∧ ∀ w ∈ latin L e, w ≠ v → w ∈ act

theorem extend (h : Dense L act D ρ g) (sub : D ⊆ C) (active : act ⊆ S) (letters : ∀ e ∈ C, latin L e ⊆ S)
    (reach : ∀ v ∈ S, v ∉ act → ∃ e ∈ C, v ∈ latin L e ∧ ∀ w ∈ latin L e, w ≠ v → w ∈ act) : Extends L act D S C where
  square := h.square
  inside := h.inside
  degree v hv := by have := h.degree_ge hv; have := h.npos; linarith
  sub := sub
  active := active
  letters := letters
  reach := reach

/-- No other letter. -/
theorem extend_self (h : Dense L act D ρ g) : Extends L act D act D :=
  h.extend (subset_refl _) (subset_refl _) h.inside fun _ hv hn => (hn hv).elim

theorem cell_split {R : Type} [AddCommGroup R] (b : Letter n → R) {e : Cell n} {v : Letter n} (hv : v ∈ latin L e) :
    cellSum (latin L) b e = b v + ∑ w ∈ (latin L e).erase v, b w := (add_sum_erase _ _ hv).symm

theorem others_bound {b : Letter n → ℝ} {M : ℝ} {e : Cell n} {v : Letter n} (hv : v ∈ latin L e)
    (h : ∀ w ∈ latin L e, w ≠ v → |b w| ≤ M) : |∑ w ∈ (latin L e).erase v, b w| ≤ 2 * M := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w hw => h w (mem_of_mem_erase hw) (ne_of_mem_erase hw)).trans_eq ?_)
  rw [sum_const, card_erase_of_mem hv, three, nsmul_eq_mul]
  norm_num

/-- The number of letters with a large value, from the mean square. -/
theorem card_large (b : Letter n → ℝ) {t E : ℝ} (ht : 0 < t) (hE : ∑ v, b v ^ 2 ≤ E) :
    (#{v | t < |b v|} : ℝ) * t ^ 2 ≤ E := by
  refine le_trans ?_ hE
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
  rw [← sq_abs (b v)]
  exact pow_le_pow_left₀ ht.le (mem_filter.mp hv).2.le 2

/-- The real representatives of the difference of two close phases. -/
theorem near_rep (hn : Near (θ - θ')) : ∃ (b : Letter n → ℝ) (γ : Fin 3 → UnitAddCircle), ∑ i, γ i = 0 ∧
    (∀ v, (b v : UnitAddCircle) = θ v - θ' v - γ v.1) ∧ (∀ v, |b v| ≤ 1 / 2) ∧ ∑ v, b v ^ 2 < 3 * n / 10 ^ 4 := by
  obtain ⟨γ, h1, h2⟩ := hn
  refine ⟨fun v => rep (θ v - θ' v - γ v.1), γ, h1, fun v => coe_rep _, fun v => by rw [abs_rep]; exact norm_le_half _, ?_⟩
  convert h2 using 2 with v
  rw [← sq_abs, abs_rep]
  rfl

theorem rep_cell {b : Letter n → ℝ} {γ : Fin 3 → UnitAddCircle} (h0 : ∑ i, γ i = 0)
    (hb : ∀ v, (b v : UnitAddCircle) = θ v - θ' v - γ v.1) (e : Cell n) :
    ((cellSum (latin L) b e : ℝ) : UnitAddCircle) = cellSum (latin L) θ e - cellSum (latin L) θ' e := by
  have h1 : cellSum (latin L) (fun v => (b v : UnitAddCircle)) e = cellSum (latin L) (fun v => (θ - θ') v - γ v.1) e :=
    sum_congr rfl fun v _ => hb v
  rw [coe_cell, h1, cell_sub_gauge h0, cell_sub]

/-- **Absence of carries.** -/
theorem Extends.no_carry (h : Extends L act D S C) (hz : Lift L C (1 / 100) θ z) (hz' : Lift L C (1 / 100) θ' z')
    (hn : Near (θ - θ')) : ∃ (b : Letter n → ℝ) (γ : Fin 3 → UnitAddCircle), ∑ i, γ i = 0 ∧
      (∀ v, (b v : UnitAddCircle) = θ v - θ' v - γ v.1) ∧ (∀ v ∈ S, |b v| ≤ 1 / 4) ∧
      ∀ e ∈ C, z e - z' e = cellSum (latin L) b e := by
  obtain ⟨b, γ, h0, hb, hb1, hb2⟩ := near_rep hn
  have hnp : (0 : ℝ) < n := by
    by_contra! hc
    have := sum_nonneg fun v (_ : v ∈ (univ : Finset (Letter n))) => sq_nonneg (b v)
    linarith
  have hw : ∀ e ∈ C, |z e - z' e| ≤ 1 / 50 := fun e he => by
    linarith [abs_sub (z e) (z' e), hz.le e he, hz'.le e he]
  -- a cell with a sum below `0.98` has no carry
  have hcarry : ∀ e ∈ C, |cellSum (latin L) b e| < 0.98 → z e - z' e = cellSum (latin L) b e := fun e he hs => by
    refine sub_eq_zero.mp (eq_zero_of_coe ?_ ?_)
    · rw [AddCircle.coe_sub, AddCircle.coe_sub, hz.eq e he, hz'.eq e he, rep_cell h0 hb, sub_self]
    · linarith [abs_sub (z e - z' e) (cellSum (latin L) b e), hw e he]
  -- hence a bound at one letter from bounds at the two others
  have hone : ∀ e ∈ C, ∀ v ∈ latin L e, ∀ M, M ≤ 0.23 → (∀ w ∈ latin L e, w ≠ v → |b w| ≤ M) → |b v| ≤ 0.02 + 2 * M := by
    intro e he v hv M hM hb3
    have h1 := others_bound hv hb3
    have h2 := cell_split b hv
    have h3 := hcarry e he (by
      rw [h2]
      linarith [abs_add_le (b v) (∑ w ∈ (latin L e).erase v, b w), hb1 v])
    have h4 : b v = (z e - z' e) - ∑ w ∈ (latin L e).erase v, b w := by linarith
    rw [h4]
    linarith [abs_sub (z e - z' e) (∑ w ∈ (latin L e).erase v, b w), hw e he]
  -- first bound, from one cell with two ordinary letters
  have h1 : ∀ v ∈ act, |b v| ≤ 0.27 := fun v hv => by
    have h2 := card_large b (t := 1 / 8) (by norm_num) hb2.le
    have h3 := h.degree v hv
    obtain ⟨e, he, h4⟩ := exists_clean h.square v (s := {e ∈ D | v ∈ latin L e}) (fun e he => (mem_filter.mp he).2)
      {v | 1 / 8 < |b v|} (by
        have h5 : (#{v | 1 / 8 < |b v|} : ℝ) < #{e ∈ D | v ∈ latin L e} := by linarith
        exact Nat.cast_lt.mp h5)
    obtain ⟨h5, h6⟩ := mem_filter.mp he
    refine (hone e (h.sub h5) v h6 (1 / 8) (by norm_num) fun w hw hne => ?_).trans (by norm_num)
    simpa using h4 w hw hne
  have h2 : ∀ e ∈ D, z e - z' e = cellSum (latin L) b e := fun e he => by
    refine hcarry e (h.sub he) ?_
    have h3 : |cellSum (latin L) b e| ≤ 3 * 0.27 := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v hv => h1 v (h.inside e he hv)).trans_eq ?_)
      rw [sum_const, three, nsmul_eq_mul]; norm_num
    linarith
  -- second bound, by averaging over the star
  have h3 : ∀ v ∈ act, |b v| ≤ 0.102 := fun v hv => by
    let s : Finset (Cell n) := {e ∈ D | v ∈ latin L e}
    have hs : 0.09 * (n : ℝ) ≤ #s := h.degree v hv
    have h4 : ∀ e ∈ s, |b v| ≤ 0.06 + 12.5 * ∑ w ∈ (latin L e).erase v, b w ^ 2 := fun e he => by
      obtain ⟨h5, h6⟩ := mem_filter.mp he
      have h7 := h2 e h5
      rw [cell_split b h6] at h7
      have h8 := sq_sum_le_card_mul_sum_sq (s := (latin L e).erase v) (f := b)
      rw [card_erase_of_mem h6, three] at h8
      have h9 : b v = (z e - z' e) - ∑ w ∈ (latin L e).erase v, b w := by linarith
      have h10 := abs_sub (z e - z' e) (∑ w ∈ (latin L e).erase v, b w)
      rw [← h9] at h10
      have h11 := hw e (h.sub h5)
      have h12 := sq_abs (∑ w ∈ (latin L e).erase v, b w)
      norm_num at h8
      nlinarith [sq_nonneg (|∑ w ∈ (latin L e).erase v, b w| - 0.08)]
    have h5 := sum_le_sum h4
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h5
    have h6 := others_le h.square v (s := s) (fun e he => (mem_filter.mp he).2) (f := fun w => b w ^ 2) fun _ => sq_nonneg _
    have h7 : (#s : ℝ) * |b v| ≤ #s * 0.102 := by linarith
    exact le_of_mul_le_mul_left h7 (lt_of_lt_of_le (by positivity) hs)
  have h4 : ∀ v ∈ S, |b v| ≤ 0.224 := fun v hv => by
    by_cases hv' : v ∈ act
    · exact (h3 v hv').trans (by norm_num)
    · obtain ⟨e, he, h5, h6⟩ := h.reach v hv hv'
      exact (hone e he v h5 0.102 (by norm_num) fun w hw hne => h3 w (h6 w hw hne)).trans (by norm_num)
  refine ⟨b, γ, h0, hb, fun v hv => (h4 v hv).trans (by norm_num), fun e he => hcarry e he ?_⟩
  have h5 : |cellSum (latin L) b e| ≤ 3 * 0.224 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v hv => h4 v (h.letters e he hv)).trans_eq ?_)
    rw [sum_const, three, nsmul_eq_mul]; norm_num
  linarith

/-! ## Consequences for the projection -/

/-- Small lifts of close phases have the same projection. -/
theorem proj_eq_of_near (h : Dense L act D ρ g) (hz : Lift L D (1 / 100) θ z) (hz' : Lift L D (1 / 100) θ' z')
    (hn : Near (θ - θ')) : proj L act D z = proj L act D z' := by
  obtain ⟨b, -, -, -, -, h1⟩ := h.extend_self.no_carry hz hz' hn
  rw [← h.proj_add_cell z' b]
  exact h.proj_congr fun e he => by linarith [h1 e he]

/-- A phase with a small lift of projection not zero is far from the gauges. -/
theorem not_near_of_proj_ne (h : Dense L act D ρ g) (hz : Lift L D (1 / 100) θ z) (h0 : proj L act D z ≠ 0) :
    ¬ Near θ := fun hn => h0 (by
  have h1 : Lift L D (1 / 100) (0 : Phase n) 0 := (Lift.zero fun e _ => by simp [cellSum]).mono (subset_refl _) (by norm_num)
  have h2 := h.proj_eq_of_near hz h1 (by rwa [sub_zero])
  rwa [map_zero] at h2)

/-- The phase corrected by the potentials of its lift. -/
def correct (L : Square n) (act : Finset (Letter n)) (D : Finset (Cell n)) (θ : Phase n) (z : Cell n → ℝ) : Phase n :=
  fun v => θ v - (pot L act D z v : UnitAddCircle)

/-- The corrected phase has the projection as a lift, and the correction is small. -/
theorem correct_lift (h : Dense L act D ρ g) {r : ℝ} (hr : 0 ≤ r) (hz : Lift L D r θ z) :
    Lift L D (boundP g * r) (correct L act D θ z) (proj L act D z) ∧
      ∀ v, ‖correct L act D θ z v - θ v‖ ≤ bound g * r :=
  ⟨⟨fun e he => by rw [proj_of_mem he]; exact hz.shift _ e he, fun e _ => h.proj_sup hr hz.le e⟩, fun v => by
    rw [correct, sub_sub_cancel_left, norm_neg]
    exact (norm_coe_le _).trans (h.pot_sup hr hz.le v)⟩

/-- If the projection of the lift is zero, the corrected phase is exact on the domain. -/
theorem correct_exact (hz : ∀ e ∈ D, (z e : UnitAddCircle) = cellSum (latin L) θ e) (h0 : proj L act D z = 0) :
    ∀ e ∈ D, cellSum (latin L) (correct L act D θ z) e = 0 := fun e he => by
  have h1 := congrFun h0 e
  rw [proj_of_mem he, Pi.zero_apply] at h1
  have h3 : ((z e - cellSum (latin L) (pot L act D z) e : ℝ) : UnitAddCircle) =
      cellSum (latin L) (correct L act D θ z) e := by
    rw [AddCircle.coe_sub, hz e he, coe_cell]
    exact (cell_sub θ (fun v => (pot L act D z v : UnitAddCircle)) e).symm
  rw [← h3, h1]
  simp

end

end Duplex.Dense
