module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Permutations with a single cycle on the whole set, and the removal of a point

Mathlib only.
-/

@[expose] public section

namespace LongCycle

open Equiv

variable {X Y : Type*}

/-- `σ` is a single cycle on the whole set. -/
def Long (σ : Perm X) : Prop := ∀ x y, σ.SameCycle x y

theorem long_congr (e : X ≃ Y) (σ : Perm X) : Long (e.permCongr σ) ↔ Long σ := by
  have pw : ∀ (i : ℤ) (x : X), ((e.permCongr σ) ^ i) (e x) = e ((σ ^ i) x) := by
    intro i x
    have : (e.permCongr σ) ^ i = e.permCongr (σ ^ i) := (map_zpow e.permCongrHom σ i).symm
    rw [this, Equiv.permCongr_apply, e.symm_apply_apply]
  constructor
  · intro h x y
    obtain ⟨i, hi⟩ := h (e x) (e y)
    rw [pw] at hi
    exact ⟨i, e.injective hi⟩
  · intro h x y
    obtain ⟨i, hi⟩ := h (e.symm x) (e.symm y)
    refine ⟨i, ?_⟩
    rw [← e.apply_symm_apply x, pw, hi, e.apply_symm_apply]

theorem Long.apply_ne [Fintype X] (hX : 2 ≤ Fintype.card X) {σ : Perm X} (h : Long σ) (x : X) : σ x ≠ x := by
  intro e
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨y, hy⟩ := exists_ne x
  exact hy ((h x y).eq_of_left e).symm

section Remove

variable [DecidableEq X] (σ : Perm X) (x : X)

theorem remove_self : (swap x (σ x) * σ) x = x := by rw [Perm.mul_apply, swap_apply_right]

theorem remove_of_ne {z : X} (hz : z ≠ x) (h : σ z ≠ x) : (swap x (σ x) * σ) z = σ z := by
  rw [Perm.mul_apply]
  exact swap_apply_of_ne_of_ne h fun e => hz (σ.injective e)

theorem remove_of_eq {z : X} (h : σ z = x) : (swap x (σ x) * σ) z = σ x := by rw [Perm.mul_apply, h, swap_apply_left]

theorem remove_ne_iff (z : X) : (swap x (σ x) * σ) z ≠ x ↔ z ≠ x := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · exact (swap x (σ x) * σ).injective (h.trans (remove_self σ x).symm)
  · rw [h]; exact remove_self σ x

variable [Finite X]

/-- The points other than `x` are in one cycle after the removal if and only if `σ` is a single cycle. -/
theorem long_remove (hx : σ x ≠ x) : Long σ ↔ ∀ u v, u ≠ x → v ≠ x → (swap x (σ x) * σ).SameCycle u v := by
  set τ := swap x (σ x) * σ with hτ
  let pr : X → X := fun z => if z = x then σ x else z
  constructor
  · intro h u v hu hv
    have step : ∀ z, τ.SameCycle (pr z) (pr (σ z)) := by
      intro z
      by_cases hz : z = x
      · have e1 : pr z = σ x := if_pos hz
        have e2 : pr (σ z) = σ x := by rw [hz]; exact if_neg hx
        rw [e1, e2]
      · have e1 : pr z = z := if_neg hz
        by_cases h' : σ z = x
        · have e2 : pr (σ z) = τ z := (if_pos h').trans (remove_of_eq σ x h').symm
          rw [e1, e2]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
        · have e2 : pr (σ z) = τ z := (if_neg h').trans (remove_of_ne σ x hz h').symm
          rw [e1, e2]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    have all : ∀ (i : ℕ) z, τ.SameCycle (pr z) (pr ((σ ^ i) z)) := by
      intro i
      induction i with
      | zero => intro z; exact Perm.SameCycle.refl _ _
      | succ i ih => intro z; rw [pow_succ', Perm.mul_apply]; exact (ih z).trans (step _)
    obtain ⟨i, hi⟩ := (h u v).exists_nat_pow_eq
    have := all i u
    rwa [hi, show pr u = u from if_neg hu, show pr v = v from if_neg hv] at this
  · intro h
    have step : ∀ z, σ.SameCycle z (τ z) := by
      intro z
      by_cases hz : z = x
      · rw [hz, remove_self]
      · by_cases h' : σ z = x
        · rw [remove_of_eq σ x h']
          have : σ x = σ (σ z) := by rw [h']
          rw [this]
          exact Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
        · rw [remove_of_ne σ x hz h']; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    have sub : ∀ u v, τ.SameCycle u v → σ.SameCycle u v := by
      intro u v huv
      obtain ⟨i, rfl⟩ := huv.exists_nat_pow_eq
      clear huv
      induction i with
      | zero => exact Perm.SameCycle.refl _ _
      | succ i ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (step _)
    have reach : ∀ u, σ.SameCycle u (σ x) := by
      intro u
      by_cases hu : u = x
      · rw [hu]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
      · exact sub _ _ (h u (σ x) hu hx)
    exact fun u v => (reach u).trans (reach v).symm

/-- **Removal of a point.** -/
theorem long_contract (hx : σ x ≠ x) (h : ∀ z, (swap x (σ x) * σ) z ≠ x ↔ z ≠ x) :
    Long σ ↔ Long (Perm.subtypePerm (p := fun z => z ≠ x) (swap x (σ x) * σ) h) := by
  rw [long_remove σ x hx]
  constructor
  · intro H u v
    exact Perm.sameCycle_subtypePerm.2 (H u v u.2 v.2)
  · intro H u v hu hv
    exact Perm.sameCycle_subtypePerm.1 (H ⟨u, hu⟩ ⟨v, hv⟩)

end Remove

end LongCycle
