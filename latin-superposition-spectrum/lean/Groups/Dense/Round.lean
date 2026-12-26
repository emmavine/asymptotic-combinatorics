module

public import Mathlib

/-!
# Signs with zero sums on two families of even fibres, and rounding of a table

If all the fibres of `r : T → I` and of `c : T → K` are even, pair the elements inside the fibres of `r` (involution `ρ`) and inside the
fibres of `c` (involution `γ`). Then `ρ p` is never in the orbit of `p` under `ρ γ`, so the orbits can be coloured with two colours
exchanged by `ρ` and by `γ`.
-/

@[expose] public section

namespace Groups.Lists

open Finset Equiv

section Signs

variable {T : Type} [Fintype T] [DecidableEq T]

/-- An involution without fixed point on a finite type with an even number of elements. -/
lemma exists_pairing (α : Type) [Fintype α] (h : Even (Fintype.card α)) : ∃ ρ : α → α, (∀ a, ρ (ρ a) = a) ∧ ∀ a, ρ a ≠ a := by
  obtain ⟨m, hm⟩ := h
  have e : Nonempty (α ≃ Bool × Fin m) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [hm, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
  obtain ⟨e⟩ := e
  refine ⟨fun a => e.symm (!(e a).1, (e a).2), fun a => ?_, fun a h => ?_⟩
  · simp
  · have := congrArg (fun a => (e a).1) h
    simp at this

/-- The same inside the fibres of a map. -/
lemma exists_fibre_pairing {I : Type} [DecidableEq I] (r : T → I) (h : ∀ i, Even (univ.filter fun t => r t = i).card) :
    ∃ ρ : Perm T, (∀ t, ρ (ρ t) = t) ∧ (∀ t, ρ t ≠ t) ∧ ∀ t, r (ρ t) = r t := by
  have ex : ∀ i, ∃ ρ : {t // r t = i} → {t // r t = i}, (∀ a, ρ (ρ a) = a) ∧ ∀ a, ρ a ≠ a := fun i =>
    exists_pairing _ (by rw [Fintype.card_subtype]; exact h i)
  choose σ h1 h2 using ex
  let ρ : T → T := fun t => (σ (r t) ⟨t, rfl⟩).1
  have r1 : ∀ t, r (ρ t) = r t := fun t => (σ (r t) ⟨t, rfl⟩).2
  have inv : Function.Involutive ρ := by
    intro t
    have key : ∀ (i : I) (x : {t // r t = i}), (σ (r x.1) ⟨x.1, rfl⟩).1 = (σ i x).1 := by
      rintro i ⟨x, rfl⟩; rfl
    change (σ (r (σ (r t) ⟨t, rfl⟩).1) ⟨(σ (r t) ⟨t, rfl⟩).1, rfl⟩).1 = t
    rw [key (r t) (σ (r t) ⟨t, rfl⟩), h1]
  exact ⟨inv.toPerm ρ, inv, fun t e => h2 (r t) ⟨t, rfl⟩ (Subtype.ext e), r1⟩

/-- Two involutions without fixed point have a common two-colouring. -/
lemma two_colour (ρ γ : Perm T) (r1 : ∀ t, ρ (ρ t) = t) (r2 : ∀ t, ρ t ≠ t) (c1 : ∀ t, γ (γ t) = t) (c2 : ∀ t, γ t ≠ t) :
    ∃ ε : T → ℤ, (∀ t, ε t = 1 ∨ ε t = -1) ∧ (∀ t, ε (ρ t) = -ε t) ∧ ∀ t, ε (γ t) = -ε t := by
  classical
  have ρ2 : ρ * ρ = 1 := Perm.ext r1
  have γ2 : γ * γ = 1 := Perm.ext c1
  set π := ρ * γ with hπ
  have cj : ρ * π * ρ⁻¹ = π⁻¹ := by
    have ρi : ρ⁻¹ = ρ := inv_eq_of_mul_eq_one_left ρ2
    have γi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_left γ2
    rw [hπ, mul_inv_rev, ρi, γi, ← mul_assoc, ρ2, one_mul]
  have cz : ∀ k : ℤ, ρ * π ^ k = π ^ (-k) * ρ := by
    intro k
    have h : ρ * π ^ k * ρ⁻¹ = (π⁻¹) ^ k := by rw [← cj, conj_zpow]
    rw [zpow_neg, ← inv_zpow, ← h, inv_mul_cancel_right]
  -- `ρ t` is not in the orbit of `t`
  have no : ∀ t, ¬Perm.SameCycle π t (ρ t) := by
    rintro t ⟨k, hk⟩
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · refine r2 ((π ^ j) t) ?_
      have h1 : ρ ((π ^ j) t) = (π ^ (-j)) (ρ t) := by
        have := congrArg (fun f : Perm T => f t) (cz j); exact this
      rw [h1, ← hk, ← Perm.mul_apply, ← zpow_add]
      congr 2; ring
    · refine c2 ((π ^ j) t) ?_
      have h0 : γ = ρ * π := by rw [hπ, ← mul_assoc, ρ2, one_mul]
      have h1 : γ ((π ^ j) t) = (π ^ (-(j + 1))) (ρ t) := by
        have h2 : γ * π ^ j = π ^ (-(j + 1)) * ρ := by
          rw [h0, mul_assoc, ← cz, add_comm, zpow_add, zpow_one]
        have := congrArg (fun f : Perm T => f t) h2; exact this
      rw [h1, ← hk, ← Perm.mul_apply, ← zpow_add]
      congr 2; ring
  -- `ρ` acts on the orbits
  have act : ∀ t u, Perm.SameCycle π t u → Perm.SameCycle π (ρ t) (ρ u) := by
    rintro t u ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    have := congrArg (fun f : Perm T => f t) (cz k)
    exact this.symm
  let Q := Quotient (Perm.SameCycle.setoid π)
  let bar : Q → Q := Quotient.map ρ act
  have bar2 : ∀ q, bar (bar q) = q := by
    intro q
    induction q using Quotient.inductionOn with
    | _ t => exact congrArg (Quotient.mk _) (r1 t)
  have barne : ∀ q, bar q ≠ q := by
    intro q
    induction q using Quotient.inductionOn with
    | _ t =>
      intro h
      exact no t (Perm.SameCycle.symm (Quotient.exact h))
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let ε : Q → ℤ := fun q => if e q < e (bar q) then 1 else -1
  have flip : ∀ q, ε (bar q) = -ε q := by
    intro q
    have hne : e q ≠ e (bar q) := fun h => barne q (e.injective h).symm
    simp only [ε, bar2]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le)]
    · rw [if_neg (not_lt.2 h.le), if_pos h]; norm_num
  refine ⟨fun t => ε (Quotient.mk _ t), fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp only [ε]; split_ifs <;> simp
  · exact flip (Quotient.mk _ t)
  · have h1 : γ t = ρ (π t) := by rw [hπ, Perm.mul_apply, r1]
    have h2 : (Quotient.mk (Perm.SameCycle.setoid π) (π t)) = Quotient.mk _ t :=
      Quotient.sound (Perm.SameCycle.symm ⟨1, by rw [zpow_one]⟩)
    have h3 := flip (Quotient.mk _ (π t))
    dsimp only
    rw [h1, ← h2]
    exact h3

/-- **Signs with zero sums** on two families of even fibres. -/
theorem exists_signs {I K : Type} [DecidableEq I] [DecidableEq K] (r : T → I) (c : T → K)
    (hr : ∀ i, Even (univ.filter fun t => r t = i).card) (hc : ∀ k, Even (univ.filter fun t => c t = k).card) :
    ∃ ε : T → ℤ, (∀ t, ε t = 1 ∨ ε t = -1) ∧ (∀ i, ∑ t ∈ univ.filter (fun t => r t = i), ε t = 0) ∧
      ∀ k, ∑ t ∈ univ.filter (fun t => c t = k), ε t = 0 := by
  obtain ⟨ρ, r1, r2, r3⟩ := exists_fibre_pairing r hr
  obtain ⟨γ, c1, c2, c3⟩ := exists_fibre_pairing c hc
  obtain ⟨ε, h1, h2, h3⟩ := two_colour ρ γ r1 r2 c1 c2
  refine ⟨ε, h1, fun i => ?_, fun k => ?_⟩
  · refine sum_involution (fun t _ => ρ t) (fun t _ => by rw [h2]; ring) (fun t _ _ => r2 t)
      (fun t ht => mem_filter.2 ⟨mem_univ _, (r3 t).trans (mem_filter.1 ht).2⟩) fun t _ => r1 t
  · refine sum_involution (fun t _ => γ t) (fun t _ => by rw [h3]; ring) (fun t _ _ => c2 t)
      (fun t ht => mem_filter.2 ⟨mem_univ _, (c3 t).trans (mem_filter.1 ht).2⟩) fun t _ => c1 t

end Signs

/-- **Rounding**: half of an integer table with zero margins, rounded up or down, with zero margins. -/
theorem exists_half {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] (s : I → K → ℤ)
    (h1 : ∀ i, ∑ k, s i k = 0) (h2 : ∀ k, ∑ i, s i k = 0) :
    ∃ A : I → K → ℤ, (∀ i k, 2 * A i k = s i k ∨ 2 * A i k = s i k + 1 ∨ 2 * A i k = s i k - 1) ∧ (∀ i, ∑ k, A i k = 0) ∧
      ∀ k, ∑ i, A i k = 0 := by
  let T := {p : I × K // s p.1 p.2 % 2 = 1}
  -- the parity of the number of odd entries
  have par : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ), ∑ i, f i = 0 → Even (univ.filter fun i => f i % 2 = 1).card := by
    intro ι _ f hf
    have h3 : ∑ i, f i % 2 = 2 * (-∑ i, f i / 2) := by
      have : ∀ i, f i % 2 = f i - 2 * (f i / 2) := fun i => by omega
      rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, hf, ← mul_sum]; ring
    have h4 : ∑ i, f i % 2 = ((univ.filter fun i => f i % 2 = 1).card : ℤ) := by
      rw [← sum_boole]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · exact h
      · omega
    rw [h4] at h3
    exact (Int.even_coe_nat _).1 ⟨-∑ i, f i / 2, by rw [h3]; ring⟩
  have cr : ∀ i, (univ.filter fun t : T => t.1.1 = i).card = (univ.filter fun k => s i k % 2 = 1).card := by
    intro i
    refine card_bij (fun t _ => t.1.2) (fun t ht => ?_) (fun t ht t' ht' e => ?_) fun k hk => ?_
    · have := (mem_filter.1 ht).2
      exact mem_filter.2 ⟨mem_univ _, this ▸ t.2⟩
    · exact Subtype.ext (Prod.ext ((mem_filter.1 ht).2.trans (mem_filter.1 ht').2.symm) e)
    · exact ⟨⟨(i, k), (mem_filter.1 hk).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
  have cc : ∀ k, (univ.filter fun t : T => t.1.2 = k).card = (univ.filter fun i => s i k % 2 = 1).card := by
    intro k
    refine card_bij (fun t _ => t.1.1) (fun t ht => ?_) (fun t ht t' ht' e => ?_) fun i hi => ?_
    · have := (mem_filter.1 ht).2
      exact mem_filter.2 ⟨mem_univ _, this ▸ t.2⟩
    · exact Subtype.ext (Prod.ext e ((mem_filter.1 ht).2.trans (mem_filter.1 ht').2.symm))
    · exact ⟨⟨(i, k), (mem_filter.1 hi).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨ε, e1, e2, e3⟩ := exists_signs (fun t : T => t.1.1) (fun t : T => t.1.2)
    (fun i => by rw [cr]; exact par _ (h1 i)) (fun k => by rw [cc]; exact par (fun i => s i k) (h2 k))
  -- the signs on all the entries, zero at the even ones
  let η : I → K → ℤ := fun i k => if h : s i k % 2 = 1 then ε ⟨(i, k), h⟩ else 0
  have η1 : ∀ i k, (s i k % 2 = 1 ∧ (η i k = 1 ∨ η i k = -1)) ∨ (s i k % 2 = 0 ∧ η i k = 0) := by
    intro i k
    by_cases h : s i k % 2 = 1
    · left; refine ⟨h, ?_⟩; simp only [η, dif_pos h]; exact e1 _
    · right; refine ⟨by omega, ?_⟩; simp only [η, dif_neg h]
  have η2 : ∀ i, ∑ k, η i k = 0 := by
    intro i
    rw [← e2 i, ← sum_filter_add_sum_filter_not univ (fun k => s i k % 2 = 1), add_eq_left.2]
    · refine (sum_bij (fun t _ => t.1.2) (fun t ht => ?_) (fun t ht t' ht' e => ?_) (fun k hk => ?_) fun t ht => ?_).symm
      · have := (mem_filter.1 ht).2
        exact mem_filter.2 ⟨mem_univ _, this ▸ t.2⟩
      · exact Subtype.ext (Prod.ext ((mem_filter.1 ht).2.trans (mem_filter.1 ht').2.symm) e)
      · exact ⟨⟨(i, k), (mem_filter.1 hk).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
      · obtain ⟨⟨i', k⟩, h⟩ := t
        have := (mem_filter.1 ht).2
        dsimp only at this h ⊢
        subst this
        simp only [η, dif_pos h]
    · exact sum_eq_zero fun k hk => by simp only [η, dif_neg (mem_filter.1 hk).2]
  have η3 : ∀ k, ∑ i, η i k = 0 := by
    intro k
    rw [← e3 k, ← sum_filter_add_sum_filter_not univ (fun i => s i k % 2 = 1), add_eq_left.2]
    · refine (sum_bij (fun t _ => t.1.1) (fun t ht => ?_) (fun t ht t' ht' e => ?_) (fun i hi => ?_) fun t ht => ?_).symm
      · have := (mem_filter.1 ht).2
        exact mem_filter.2 ⟨mem_univ _, this ▸ t.2⟩
      · exact Subtype.ext (Prod.ext e ((mem_filter.1 ht).2.trans (mem_filter.1 ht').2.symm))
      · exact ⟨⟨(i, k), (mem_filter.1 hi).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
      · obtain ⟨⟨i, k'⟩, h⟩ := t
        have := (mem_filter.1 ht).2
        dsimp only at this h ⊢
        subst this
        simp only [η, dif_pos h]
    · exact sum_eq_zero fun i hi => by simp only [η, dif_neg (mem_filter.1 hi).2]
  have A2 : ∀ i k, 2 * ((s i k + η i k) / 2) = s i k + η i k := fun i k => by
    rcases η1 i k with ⟨h, h' | h'⟩ | ⟨h, h'⟩ <;> rw [h'] <;> omega
  refine ⟨fun i k => (s i k + η i k) / 2, fun i k => ?_, fun i => ?_, fun k => ?_⟩
  · dsimp only
    rw [A2]
    rcases η1 i k with ⟨-, h' | h'⟩ | ⟨-, h'⟩ <;> rw [h'] <;> omega
  · change ∑ k, (s i k + η i k) / 2 = 0
    have : 2 * ∑ k, (s i k + η i k) / 2 = 0 := by
      rw [mul_sum, sum_congr rfl fun k _ => A2 i k, sum_add_distrib, h1, η2]; ring
    omega
  · change ∑ i, (s i k + η i k) / 2 = 0
    have : 2 * ∑ i, (s i k + η i k) / 2 = 0 := by
      rw [mul_sum, sum_congr rfl fun i _ => A2 i k, sum_add_distrib, h2, η3]; ring
    omega

end Groups.Lists
