module

public import SteinerMatchings.PhaseGap

@[expose] public section

/-! Conditional summation on a proper set of slots. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n r : ℕ} {q : Word d n → ℝ}

/-- The fiber of a restriction to prescribed slots. -/
def fiber (e : Fin r ↪ Fin d) (y : Word r n) : Finset (Word d n) :=
  univ.filter (fun x => x ∘ e = y)

@[simp] theorem mem_fiber (e : Fin r ↪ Fin d) (y : Word r n) (x : Word d n) :
    x ∈ fiber e y ↔ x ∘ e = y := by
  simp [fiber]

theorem fiber_mass (hq : DistinctLaw q) (hr : r < d)
    (e : Fin r ↪ Fin d) (y : Word r n) :
    ∑ x ∈ fiber e y, q x =
      if Function.Injective y then 1 / (n.descFactorial r : ℝ) else 0 := by
  split_ifs with hy
  · exact hq.marginal r hr e y hy
  · apply sum_eq_zero
    intro x hx
    apply hq.support
    intro h
    apply hy
    rw [← (mem_fiber e y x).mp hx]
    exact h.comp e.injective

theorem fiber_draw_mass (hq : DistinctLaw q) (hn : d ≤ n) (hr : r + 1 < d)
    (e : Fin r ↪ Fin d) (a : Fin d) (ha : a ∉ Set.range e)
    (y : Word r n) (z : Fin n) :
    ((n : ℝ) - r) * (∑ x ∈ (fiber e y).filter (fun x => x a = z), q x) =
      if z ∈ Set.range y then 0 else ∑ x ∈ fiber e y, q x := by
  let e' : Fin (r + 1) ↪ Fin d :=
    ⟨Fin.cons a e, Fin.cons_injective_of_injective ha e.injective⟩
  have hset : (fiber e y).filter (fun x => x a = z) =
      fiber e' (Fin.cons z y) := by
    ext x
    simp only [mem_filter, mem_fiber]
    constructor
    · rintro ⟨he, hz⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [e'] using hz
      · simpa [e'] using congrFun he j
    · intro he
      constructor
      · funext i
        simpa [e'] using congrFun he i.succ
      · simpa [e'] using congrFun he 0
  have hp : (0 : ℝ) < (n : ℝ) - r := sub_pos.mpr (by exact_mod_cast (show r < n by omega))
  rw [hset, fiber_mass hq hr, fiber_mass hq (by omega : r < d)]
  simp only [Fin.cons_injective_iff]
  by_cases hz : z ∈ Set.range y
  · simp [hz]
  by_cases hy : Function.Injective y
  · simp only [hz, hy, not_false_eq_true, and_self, if_true, if_false, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_sub (show r ≤ n by omega)]
    rw [one_div, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one, one_div]
  · simp [hy, hz]

section Algebra

variable {R : Type*} [CommRing R]

theorem sum_unseen {y : Word r n} (hy : Function.Injective y) (g : Fin n → R) :
    (∑ z, if z ∈ Set.range y then (0 : R) else g z) =
      (∑ z, g z) - ∑ i, g (y i) := by
  let s := univ.image y
  have hs : ∀ z, z ∈ s ↔ z ∈ Set.range y := by
    intro z
    simp [s, Set.mem_range]
  have hsum : ∑ z ∈ s, g z = ∑ i, g (y i) := sum_image hy.injOn
  have hc : sᶜ = univ.filter (fun z => z ∉ Set.range y) := by
    ext z
    simp [hs]
  rw [← hsum, ← sum_add_sum_compl s g, add_sub_cancel_left, hc, sum_filter]
  exact sum_congr rfl fun z _ => by simp only [ite_not]

theorem fiber_draw (L : ℝ →+* R) (hq : DistinctLaw q) (hn : d ≤ n) (hr : r + 1 < d)
    (e : Fin r ↪ Fin d) (a : Fin d) (ha : a ∉ Set.range e)
    (y : Word r n) (g : Fin n → R) :
    ((n : R) - r) * (∑ x ∈ fiber e y, L (q x) * g (x a)) =
      (∑ x ∈ fiber e y, L (q x)) * ((∑ z, g z) - ∑ i, g (y i)) := by
  by_cases hy : Function.Injective y
  · rw [← sum_unseen hy, ← sum_fiberwise (fiber e y) (fun x => x a) (fun x => L (q x) * g (x a)),
        mul_sum, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [sum_congr rfl (g := fun x => L (q x) * g z)
      (fun x hx => by rw [(mem_filter.mp hx).2]), ← sum_mul, ← mul_assoc]
    have h := congrArg L (fiber_draw_mass hq hn hr e a ha y z)
    simp only [map_mul, map_sum, map_sub, map_natCast, apply_ite L, map_zero] at h
    rw [h]
    split <;> simp
  · have hz : ∀ x ∈ fiber e y, L (q x) = 0 := by
      intro x hx
      rw [hq.support, map_zero]
      intro h
      apply hy
      rw [← (mem_fiber e y x).mp hx]
      exact h.comp e.injective
    rw [sum_eq_zero (s := fiber e y) (f := fun x => L (q x) * g (x a))
      (fun x hx => by rw [hz x hx, zero_mul]), sum_eq_zero hz, mul_zero, zero_mul]

/-- The expected next draw given a function of some already exposed slots. -/
theorem draw (L : ℝ →+* R) (hq : DistinctLaw q) (hn : d ≤ n)
    (s : Finset (Fin d)) (a : Fin d) (ha : a ∉ s) (hs : s.card + 1 < d)
    (F : Word d n → R) (hF : ∀ x y, (∀ b ∈ s, x b = y b) → F x = F y)
    (g : Fin n → R) :
    ((n : R) - s.card) * (∑ x, L (q x) * (F x * g (x a))) =
      ∑ x, L (q x) * (F x * ((∑ z, g z) - ∑ b ∈ s, g (x b))) := by
  let e : Fin s.card ↪ Fin d :=
    ⟨fun i => (s.equivFin.symm i).val, Subtype.val_injective.comp s.equivFin.symm.injective⟩
  have hae : a ∉ Set.range e := by
    rintro ⟨i, rfl⟩
    exact ha (s.equivFin.symm i).property
  have hsum (x : Word d n) : ∑ b ∈ s, g (x b) = ∑ i, g ((x ∘ e) i) := by
    rw [sum_subtype s (p := fun b => b ∈ s) (fun _ => Iff.rfl) (fun b => g (x b))]
    exact (s.equivFin.symm.sum_comp (fun b => g (x b.val))).symm
  rw [← sum_fiberwise univ (fun x => x ∘ e) (fun x => L (q x) * (F x * g (x a))),
    ← sum_fiberwise univ (fun x => x ∘ e)
      (fun x => L (q x) * (F x * ((∑ z, g z) - ∑ b ∈ s, g (x b)))), mul_sum]
  apply sum_congr rfl
  intro y _
  change _ * (∑ x ∈ fiber e y, _) = ∑ x ∈ fiber e y, _
  by_cases hy : (fiber e y).Nonempty
  · obtain ⟨u, hu⟩ := hy
    have hc (x : Word d n) (hx : x ∈ fiber e y) : F x = F u := by
      apply hF
      intro b hb
      have hh := congrFun (((mem_fiber e y x).mp hx).trans
        ((mem_fiber e y u).mp hu).symm) (s.equivFin ⟨b, hb⟩)
      simpa [e] using hh
    calc
      _ = F u * (((n : R) - s.card) * (∑ x ∈ fiber e y, L (q x) * g (x a))) := by
        rw [mul_left_comm (F u), mul_sum (fiber e y) _ (F u)]
        congr 1
        exact sum_congr rfl fun x hx => by rw [hc x hx, mul_left_comm]
      _ = _ := by
        rw [fiber_draw L hq hn hs e a hae, sum_mul, mul_sum]
        apply sum_congr rfl
        intro x hx
        rw [hc x hx, hsum, (mem_fiber e y x).mp hx]
        ring
  · simp [not_nonempty_iff_eq_empty.mp hy]

end Algebra

end

end SteinerMatchings.Signs
