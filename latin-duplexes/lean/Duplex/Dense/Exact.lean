module

public import Duplex.Dense.Carry
public import Duplex.Dense.Count

@[expose] public section

/-!
# The group of exact phases, and the cost of a projection

A phase is exact on `C` if it vanishes on all cells of `C`. After a normalisation at two letters, exact phases form a finite
group, with at most a constant times `n` members: two different members are far from each other.
-/

namespace Duplex.Dense
open Finset ProperPlex ProperPlex.LatinParity

noncomputable section

variable {n : ℕ} {L : Square n} {act S hot : Finset (Letter n)} {D C : Finset (Cell n)} {ρ : Cell n → ℝ} {g δ : ℝ}
  {θ θ' ψ : Phase n} {z : Cell n → ℝ} {p q : Letter n}

/-- An exact phase close to a gauge is a gauge, on the active letters and on the supplementary ones. -/
theorem exact_near (h : Dense L act D ρ g) (hE : Extends L act D S C) (hθ : ∀ e ∈ C, cellSum (latin L) θ e = 0)
    (hn : Near θ) : ∃ γ : Fin 3 → UnitAddCircle, ∑ i, γ i = 0 ∧ ∀ v ∈ S, θ v = γ v.1 := by
  have h1 : Lift L C (1 / 100) θ 0 := (Lift.zero hθ).mono (subset_refl _) (by norm_num)
  have h2 : Lift L C (1 / 100) (0 : Phase n) 0 := (Lift.zero fun e _ => by simp [cellSum]).mono (subset_refl _) (by norm_num)
  obtain ⟨b, γ, h3, h4, -, h5⟩ := hE.no_carry h1 h2 (by rwa [sub_zero])
  obtain ⟨β, h6, h7⟩ := h.kernel (b := b) fun e he => by rw [← h5 e (hE.sub he)]; simp
  have h8 : ∑ i, (γ i + (β i : UnitAddCircle)) = 0 := by
    have h9 := congrArg (fun x : ℝ => (x : UnitAddCircle)) h6
    simp only [Fin.sum_univ_three, AddCircle.coe_add, AddCircle.coe_zero] at h9 h3 ⊢
    calc _ = (γ 0 + γ 1 + γ 2) + ((β 0 : UnitAddCircle) + β 1 + β 2) := by abel
      _ = 0 := by rw [h3, h9, add_zero]
  have h9 : ∀ v ∈ act, θ v = γ v.1 + (β v.1 : UnitAddCircle) := fun v hv => by
    have h10 := h4 v
    rw [h7 v hv, Pi.zero_apply, sub_zero] at h10
    rw [h10]
    abel
  refine ⟨fun i => γ i + (β i : UnitAddCircle), h8, fun v hv => ?_⟩
  by_cases hv' : v ∈ act
  · exact h9 v hv'
  obtain ⟨e, he, h10, h11⟩ := hE.reach v hv hv'
  have h12 := cell_split θ h10
  have h13 := cell_split (fun w => γ w.1 + (β w.1 : UnitAddCircle)) h10
  rw [hθ e he] at h12
  rw [cell_gauge h8 (L := L) e] at h13
  have h14 : ∑ w ∈ (latin L e).erase v, θ w = ∑ w ∈ (latin L e).erase v, (γ w.1 + (β w.1 : UnitAddCircle)) :=
    sum_congr rfl fun w hw => h9 w (h11 w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
  rw [h14] at h12
  exact add_right_cancel (h12.symm.trans h13)

/-- Phases which are zero off `S`, at the letters `p` and `q`, and on the cells of `C`. -/
def exactGroup (L : Square n) (S : Finset (Letter n)) (C : Finset (Cell n)) (p q : Letter n) : AddSubgroup (Phase n) where
  carrier := {θ | (∀ v ∉ S, θ v = 0) ∧ θ p = 0 ∧ θ q = 0 ∧ ∀ e ∈ C, cellSum (latin L) θ e = 0}
  zero_mem' := by simp [cellSum]
  add_mem' := by
    rintro a b ⟨h1, h2, h3, h4⟩ ⟨h5, h6, h7, h8⟩
    exact ⟨fun v hv => by simp [h1 v hv, h5 v hv], by simp [h2, h6], by simp [h3, h7],
      fun e he => by rw [cell_add, h4 e he, h8 e he, add_zero]⟩
  neg_mem' := by
    rintro a ⟨h1, h2, h3, h4⟩
    refine ⟨fun v hv => by simp [h1 v hv], by simp [h2], by simp [h3], fun e he => ?_⟩
    have := cell_sub (L := L) 0 a e
    rw [zero_sub, h4 e he] at this
    rw [this]
    simp [cellSum]

/-- A gauge which vanishes at two letters of different types vanishes. -/
theorem gauge_zero {R : Type} [AddCommGroup R] {γ : Fin 3 → R} (h : ∑ i, γ i = 0) {i j : Fin 3} (hij : i ≠ j) (hi : γ i = 0)
    (hj : γ j = 0) (k : Fin 3) : γ k = 0 := by
  obtain ⟨c, ht⟩ := triple_of_ne hij
  rw [ht.total, hi, hj, zero_add, zero_add] at h
  have hk : k ∈ ({i, j, c} : Finset (Fin 3)) := by rw [ht.cover]; exact mem_univ k
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> assumption

/-- A member of the group which is a gauge on `S` is zero. -/
theorem exactGroup_eq_zero (hθ : θ ∈ exactGroup L S C p q) (hp : p ∈ S) (hq : q ∈ S) (hpq : p.1 ≠ q.1)
    {γ : Fin 3 → UnitAddCircle} (h0 : ∑ i, γ i = 0) (hγ : ∀ v ∈ S, θ v = γ v.1) : θ = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := hθ
  have h4 := gauge_zero h0 hpq ((hγ p hp).symm.trans h2) ((hγ q hq).symm.trans h3)
  funext v
  by_cases hv : v ∈ S
  · rw [hγ v hv, h4, Pi.zero_apply]
  · rw [h1 v hv, Pi.zero_apply]

/-- Two close members of the group are equal. -/
theorem exactGroup_near (h : Dense L act D ρ g) (hE : Extends L act D S C) (hp : p ∈ S) (hq : q ∈ S) (hpq : p.1 ≠ q.1)
    (hθ : θ ∈ exactGroup L S C p q) (hθ' : θ' ∈ exactGroup L S C p q) (hn : Near (θ - θ')) : θ = θ' := by
  have h1 := sub_mem hθ hθ'
  obtain ⟨γ, h2, h3⟩ := exact_near h hE h1.2.2.2 hn
  exact sub_eq_zero.mp (exactGroup_eq_zero h1 hp hq hpq h2 h3)

/-- **The group is finite**, with at most a constant times `n` members. -/
theorem exactGroup_card (h : Dense L act D ρ g) (hE : Extends L act D S C) (hot : Hot L hot C δ) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p.1 ≠ q.1) {J : ℕ} (hJ : 0 < J) (hδ : (10 ^ 13 * J * δ) ^ J * n ≤ 1) :
    Finite (exactGroup L S C p q) ∧ (Nat.card (exactGroup L S C p q) : ℝ) ≤ 8 * 12 ^ J * n := by
  have h1 (T : Finset (Phase n)) (hT : (T : Set (Phase n)) ⊆ exactGroup L S C p q) : (#T : ℝ) ≤ 8 * 12 ^ J * n := by
    refine hot.card_le T (fun θ hθ => ?_) (fun θ hθ ψ hψ hne hn => hne ?_) hJ hδ
    · rw [cost, sum_eq_zero fun e he => by rw [(hT hθ).2.2.2 e he, norm_zero]]
      exact mul_nonneg hot.nonneg (sq_nonneg _)
    · exact exactGroup_near h hE hp hq hpq (hT hθ) (hT hψ) hn
  have h2 : (exactGroup L S C p q : Set (Phase n)).Finite := by
    by_contra hi
    obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hi (⌊(8 * 12 ^ J * n : ℝ)⌋₊ + 1)
    have h3 := h1 T hT
    rw [hc] at h3
    push_cast at h3
    exact absurd h3 (not_le.mpr (Nat.lt_floor_add_one _))
  refine ⟨h2.to_subtype, ?_⟩
  have h3 := h1 h2.toFinset (by simp)
  rwa [← Set.ncard_eq_toFinset_card _ h2] at h3

/-- Every exact phase has one normalised form, modulo a gauge on `S`. -/
theorem exists_normal (hpq : p.1 ≠ q.1) (hC : ∀ e ∈ C, latin L e ⊆ S) (hp : p ∈ S) (hq : q ∈ S)
    (hθ : ∀ e ∈ C, cellSum (latin L) θ e = 0) :
    ∃! χ : Phase n, χ ∈ exactGroup L S C p q ∧
      ∃ γ : Fin 3 → UnitAddCircle, ∑ i, γ i = 0 ∧ ∀ v ∈ S, θ v = χ v + γ v.1 := by
  obtain ⟨c, ht⟩ := triple_of_ne hpq
  let γ (i : Fin 3) : UnitAddCircle := if i = p.1 then θ p else if i = q.1 then θ q else -(θ p + θ q)
  have h1 : γ p.1 = θ p := by simp [γ]
  have h2 : γ q.1 = θ q := by simp [γ, hpq.symm]
  have h3 : ∑ i, γ i = 0 := by
    rw [ht.total, h1, h2]
    simp [γ, ht.ic.symm, ht.bc.symm]
  refine ⟨fun v => if v ∈ S then θ v - γ v.1 else 0, ⟨⟨fun v hv => if_neg hv, ?_, ?_, fun e he => ?_⟩, γ, h3, fun v hv => ?_⟩, ?_⟩
  · simp [hp, h1]
  · simp [hq, h2]
  · rw [← hθ e he, ← cell_sub_gauge h3 θ]
    exact sum_congr rfl fun v hv => if_pos (hC e he hv)
  · simp [hv]
  · rintro χ ⟨h4, γ', h5, h6⟩
    have h7 : (fun v => if v ∈ S then θ v - γ v.1 else 0) ∈ exactGroup L S C p q :=
      ⟨fun v hv => if_neg hv, by simp [hp, h1], by simp [hq, h2], fun e he => by
        rw [← hθ e he, ← cell_sub_gauge h3 θ]
        exact sum_congr rfl fun v hv => if_pos (hC e he hv)⟩
    refine sub_eq_zero.mp (exactGroup_eq_zero (sub_mem h4 h7) hp hq hpq (γ := fun i => γ i - γ' i)
      (by rw [sum_sub_distrib, h3, h5, sub_zero]) fun v hv => ?_)
    rw [Pi.sub_apply, if_pos hv, h6 v hv]
    abel

/-! ## The cost of a projection -/

theorem card_clean (hL : Duplex.IsLatin L) (v : Letter n) {s : Finset (Cell n)} (hs : ∀ e ∈ s, v ∈ latin L e)
    (B : Finset (Letter n)) : #s ≤ #{e ∈ s | ∀ w ∈ latin L e, w ≠ v → w ∉ B} + #B := by
  rw [← card_filter_add_card_filter_not (s := s) fun e => ∀ w ∈ latin L e, w ≠ v → w ∉ B]
  refine Nat.add_le_add_left ?_ _
  by_contra! hc
  obtain ⟨e, he, h1⟩ := exists_clean hL v (fun e he => hs e (mem_filter.mp he).1) B hc
  obtain ⟨w, h2, h3, h4⟩ := (mem_filter.mp he).2
  exact h1 w h2 h3 h4

/-- **Cost of the projection of a small lift**, for a phase close to `ψ`. -/
theorem norm_proj_le (h : Dense L act D ρ g) (hz : Lift L D (1 / 100) θ z) (hn : Near (θ - ψ)) :
    ∑ e, |proj L act D z e| ≤ boundP g * (3000 * cost L D ψ) := by
  obtain ⟨b, γ, h0, hb, hb1, hb2⟩ := near_rep (near_sub_comm.mp hn)
  have hnp := h.npos
  have hx : ∀ e ∈ D, ((z e + cellSum (latin L) b e : ℝ) : UnitAddCircle) = cellSum (latin L) ψ e := fun e he => by
    rw [AddCircle.coe_add, hz.eq e he, rep_cell h0 hb]
    abel
  let big : Finset (Letter n) := {v | v ∈ act ∧ 1 / 5 < |b v|}
  let B : Finset (Letter n) := {v | 1 / 15 < |b v|}
  have hB : (#B : ℝ) ≤ 0.0675 * n := by linarith [card_large b (t := 1 / 15) (by norm_num) hb2.le]
  -- a large value is expensive
  have h1 : ∀ v ∈ big, 0.0016 * (n : ℝ) ≤ ∑ e ∈ D with v ∈ latin L e, ‖cellSum (latin L) ψ e‖ := fun v hv => by
    obtain ⟨-, hv1, hv2⟩ := mem_filter.mp hv
    let s : Finset (Cell n) := {e ∈ D | v ∈ latin L e}
    let t : Finset (Cell n) := {e ∈ s | ∀ w ∈ latin L e, w ≠ v → w ∉ B}
    have h2 : (#s : ℝ) ≤ #t + #B := by exact_mod_cast card_clean h.square v (fun e he => (mem_filter.mp he).2) B
    have h3 : (n : ℝ) / 8 ≤ #s := h.degree_ge hv1
    have h4 : ∀ e ∈ t, 0.028 ≤ ‖cellSum (latin L) ψ e‖ := fun e he => by
      obtain ⟨h5, h6⟩ := mem_filter.mp he
      obtain ⟨h7, h8⟩ := mem_filter.mp h5
      have h9 := others_bound (b := b) h8 (M := 1 / 15) fun w hw hne => by simpa [B] using h6 w hw hne
      have h10 := hz.le e h7
      have h11 : z e + cellSum (latin L) b e = b v + (z e + ∑ w ∈ (latin L e).erase v, b w) := by rw [cell_split b h8]; ring
      have h12 := abs_add_le (z e) (∑ w ∈ (latin L e).erase v, b w)
      have h13 := abs_add_le (b v) (z e + ∑ w ∈ (latin L e).erase v, b w)
      have h14 := abs_sub_abs_le_abs_add (b v) (z e + ∑ w ∈ (latin L e).erase v, b w)
      rw [← h11] at h13 h14
      have h15 := abs_le_two_norm (x := z e + cellSum (latin L) b e) (by linarith [hb1 v])
      rw [hx e h7] at h15
      linarith
    have h5 := sum_le_sum h4
    rw [sum_const, nsmul_eq_mul] at h5
    have h6 : ∑ e ∈ t, ‖cellSum (latin L) ψ e‖ ≤ ∑ e ∈ s, ‖cellSum (latin L) ψ e‖ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _
    linarith
  have h2 : (#big : ℝ) * n ≤ 1875 * cost L D ψ := by
    have h3 := sum_le_sum h1
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 : ∑ v ∈ big, ∑ e ∈ D with v ∈ latin L e, ‖cellSum (latin L) ψ e‖ ≤ 3 * cost L D ψ := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => norm_nonneg _).trans_eq ?_
      rw [← swap D fun e _ => ‖cellSum (latin L) ψ e‖, cost, mul_sum]
      exact sum_congr rfl fun e _ => by rw [sum_const, three, nsmul_eq_mul]; norm_num
    linarith
  -- on the other cells the sum is at most twice the distance
  have h3 : ∑ e ∈ D, |z e + cellSum (latin L) b e| ≤ 3000 * cost L D ψ := by
    have h4 : ∀ e ∈ D, |z e + cellSum (latin L) b e| ≤ 2 * ‖cellSum (latin L) ψ e‖ + 1.51 * ∑ v ∈ latin L e, if v ∈ big then 1 else 0 := by
      intro e he
      have h5 := hz.le e he
      have h6 := abs_add_le (z e) (cellSum (latin L) b e)
      have h0' : ∀ v ∈ latin L e, (0 : ℝ) ≤ if v ∈ big then 1 else 0 := fun v _ => by split_ifs <;> norm_num
      by_cases h7 : ∃ v ∈ latin L e, v ∈ big
      · obtain ⟨v, h8, h9⟩ := h7
        have h10 := single_le_sum h0' h8
        rw [if_pos h9] at h10
        have h11 := abs_cell_le (L := L) hb1 e
        linarith [norm_nonneg (cellSum (latin L) ψ e)]
      · push Not at h7
        have h8 : |cellSum (latin L) b e| ≤ 3 * (1 / 5) := by
          have h9 : ∀ v ∈ latin L e, |b v| ≤ 1 / 5 := fun v hv => by
            by_contra! hc
            exact h7 v hv (mem_filter.mpr ⟨mem_univ _, h.inside e he hv, hc⟩)
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h9).trans_eq ?_)
          rw [sum_const, three, nsmul_eq_mul]; norm_num
        have h9 := abs_le_two_norm (x := z e + cellSum (latin L) b e) (by linarith)
        rw [hx e he] at h9
        linarith [sum_nonneg h0']
    refine (sum_le_sum h4).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h5 : ∑ e ∈ D, ∑ v ∈ latin L e, (if v ∈ big then (1 : ℝ) else 0) ≤ #big * n := by
      have h6 := sum_cell_le h.square D fun v => if v ∈ big then (1 : ℝ) else 0
      have h7 : ∑ v, |if v ∈ big then (1 : ℝ) else 0| = #big := by
        rw [sum_congr rfl fun v _ => abs_of_nonneg (by split_ifs <;> norm_num)]
        simp
      rw [h7, mul_comm] at h6
      exact (sum_le_sum fun e _ => le_abs_self _).trans h6
    have h6 := cost_nonneg (L := L) D ψ
    change 2 * cost L D ψ + _ ≤ _
    linarith
  rw [← h.proj_add_cell z b]
  exact (h.proj_one _).trans (mul_le_mul_of_nonneg_left h3 h.boundP_pos.le)

end

end Duplex.Dense
