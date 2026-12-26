module

public import Resolutions.Statement

/-!
# The necessary conditions, and the usual description of the lines
-/

@[expose] public section

namespace Resolutions

open Finset

/-! ## The conditions are necessary -/

/-- A sum over the points of a class is a sum over its blocks. -/
theorem sum_family {W ι M : Type} [AddCommMonoid M] {E : Finset (Finset W)} {S : ι → Finset W} {f : E → ι} (h : IsFamily E S f)
    (i : ι) (g : W → M) [DecidableEq ι] : ∑ v ∈ S i, g v = ∑ t ∈ univ.filter (fun t : E => f t = i), ∑ v ∈ t.1, g v := by
  classical
  have e : S i = (univ.filter fun t : E => f t = i).biUnion fun t => t.1 := by
    ext v
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨t, ht, -⟩ := (h i v).1 hv
      exact ⟨t, ht⟩
    · rintro ⟨t, h1, h2⟩
      by_contra hv
      exact (h i v).2 hv t h1 h2
  rw [e, sum_biUnion]
  intro t ht t' ht' ne
  refine disjoint_left.2 fun v hv hv' => ne ?_
  have h1 := (mem_filter.1 (mem_coe.1 ht)).2
  have h2 := (mem_filter.1 (mem_coe.1 ht')).2
  have hS : v ∈ S i := by
    by_contra q
    exact (h i v).2 q t h1 hv
  exact ((h i v).1 hS).unique ⟨h1, hv⟩ ⟨h2, hv'⟩

theorem theoremNecessary : TheoremNecessary := by
  classical
  intro W _ ι E S f hE h i
  constructor
  · rw [card_eq_sum_ones, sum_family h i fun _ => 1]
    exact dvd_sum fun t _ => by rw [← card_eq_sum_ones, (hE t.1 t.2).1]
  · rw [sum_family h i fun v => v]
    exact sum_eq_zero fun t _ => (hE t.1 t.2).2

/-! ## Lines of the affine space -/

theorem three_zero {d : ℕ} (x : Fin d → ZMod 3) : x + x + x = 0 := by
  funext i
  have : ∀ a : ZMod 3, a + a + a = 0 := by decide
  exact this (x i)

/-- The lines of `AG(d, 3)` are the sets `{x, x + u, x + 2 u}` with `u ≠ 0`. -/
theorem mem_agLines {d : ℕ} {t : Finset (Fin d → ZMod 3)} : t ∈ agLines d ↔ ∃ x u, u ≠ 0 ∧ t = {x, x + u, x + u + u} := by
  unfold agLines zeroTriples
  rw [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨-, h3⟩, h0⟩
    obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.1 h3
    rw [sum_insert (by simp [xy, xz]), sum_pair yz] at h0
    refine ⟨x, y - x, sub_ne_zero.2 (Ne.symm xy), ?_⟩
    have e : x + (y - x) + (y - x) = z := by
      have h1 := three_zero y
      have : z = -(x + y) := by rw [eq_neg_iff_add_eq_zero, ← h0]; abel
      rw [this, ← sub_eq_zero, ← h1]; abel
    rw [e, add_sub_cancel]
  · rintro ⟨x, u, hu, rfl⟩
    have u2 : u + u ≠ 0 := fun h => hu (by have := three_zero u; rwa [h, zero_add] at this)
    have h1 : x ≠ x + u := fun h => hu (left_eq_add.1 h)
    have h2 : x ≠ x + u + u := fun h => u2 (left_eq_add.1 (h.trans (add_assoc _ _ _)))
    have h3 : x + u ≠ x + u + u := fun h => hu (left_eq_add.1 h)
    refine ⟨⟨subset_univ _, card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩⟩, ?_⟩
    rw [sum_insert (by simp [h1, h2]), sum_pair h3]
    have a := three_zero x
    have b := three_zero u
    calc x + (x + u + (x + u + u)) = (x + x + x) + (u + u + u) := by abel
      _ = 0 := by rw [a, b, add_zero]

/-! ## Lines of the projective space -/

theorem two_zero {m : ℕ} (x : Fin m → ZMod 2) : x + x = 0 := by
  funext i
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (x i)

theorem eq_of_add {m : ℕ} {x y : Fin m → ZMod 2} (h : x + y = 0) : x = y := by
  have := two_zero y
  exact add_right_cancel (h.trans this.symm)

/-- The lines of `PG(m-1, 2)` are the sets of the non-zero vectors of the subspaces of dimension two. -/
theorem mem_pgLines {m : ℕ} {t : Finset (Fin m → ZMod 2)} : t ∈ pgLines m ↔
    ∃ P : Submodule (ZMod 2) (Fin m → ZMod 2), Module.finrank (ZMod 2) P = 2 ∧ ∀ x, x ∈ t ↔ x ∈ P ∧ x ≠ 0 := by
  classical
  have card2 : ∀ P : Submodule (ZMod 2) (Fin m → ZMod 2), Nat.card P = 2 ^ Module.finrank (ZMod 2) P := fun P => by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  -- `t` with the zero vector
  have cnt : ∀ (P : Submodule (ZMod 2) (Fin m → ZMod 2)) (t : Finset (Fin m → ZMod 2)), (∀ x, x ∈ t ↔ x ∈ P ∧ x ≠ 0) →
      Nat.card P = t.card + 1 := by
    intro P t h
    have n0 : (0 : Fin m → ZMod 2) ∉ t := fun q => ((h 0).1 q).2 rfl
    rw [← card_insert_of_notMem n0]
    refine Nat.subtype_card _ fun x => ?_
    rw [mem_insert, h]
    by_cases q : x = 0
    · subst q; simp
    · simp [q]
  unfold pgLines zeroTriples pgPoints
  rw [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs, h3⟩, h0⟩
    obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.1 h3
    rw [sum_insert (by simp [xy, xz]), sum_pair yz] at h0
    have hz : z = x + y := (eq_of_add (by rw [← h0]; abel : x + y + z = 0)).symm
    have nz : ∀ v ∈ ({x, y, z} : Finset (Fin m → ZMod 2)), v ≠ 0 := fun v hv => (mem_erase.1 (hs hv)).1
    have xx := two_zero x
    have yy := two_zero y
    let P : Submodule (ZMod 2) (Fin m → ZMod 2) :=
      { carrier := {v | v = 0 ∨ v = x ∨ v = y ∨ v = x + y}
        zero_mem' := Or.inl rfl
        add_mem' := by
          have e1 : x + (x + y) = y := by rw [← add_assoc, xx, zero_add]
          have e2 : y + (x + y) = x := by rw [add_comm x y, ← add_assoc, yy, zero_add]
          have e3 : x + y + (x + y) = 0 := two_zero _
          have e4 : x + y + x = y := by rw [add_comm, e1]
          have e5 : x + y + y = x := by rw [add_comm, e2]
          have e6 : y + x = x + y := add_comm y x
          intro a b ha hb
          rcases ha with h | h | h | h <;> rcases hb with h' | h' | h' | h' <;>
            simp only [Set.mem_setOf_eq, h, h', zero_add, add_zero, xx, yy, e1, e2, e3, e4, e5, e6, true_or, or_true]
        smul_mem' := by
          intro c v hv
          have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
          rcases this c with rfl | rfl
          · exact Or.inl (zero_smul _ _)
          · rw [one_smul]; exact hv }
    have hP : ∀ v, v ∈ ({x, y, z} : Finset (Fin m → ZMod 2)) ↔ v ∈ P ∧ v ≠ 0 := by
      intro v
      have : v ∈ P ↔ v = 0 ∨ v = x ∨ v = y ∨ v = x + y := Iff.rfl
      constructor
      · intro hv
        refine ⟨this.2 (Or.inr ?_), nz v hv⟩
        rw [mem_insert, mem_insert, mem_singleton, hz] at hv
        exact hv
      · rintro ⟨h1, h2⟩
        rw [mem_insert, mem_insert, mem_singleton, hz]
        exact (this.1 h1).resolve_left h2
    refine ⟨P, ?_, hP⟩
    have h4 := cnt P _ hP
    rw [h3, card2] at h4
    exact Nat.pow_right_injective (le_refl 2) (h4.trans (by norm_num))
  · rintro ⟨P, h2, hP⟩
    have h4 := cnt P t hP
    rw [card2, h2] at h4
    have h3 : t.card = 3 := by omega
    refine ⟨⟨fun x hx => mem_erase.2 ⟨((hP x).1 hx).2, mem_univ _⟩, h3⟩, ?_⟩
    obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.1 h3
    have hx := (hP x).1 (by simp)
    have hy := (hP y).1 (by simp)
    have hs : x + y ∈ ({x, y, z} : Finset (Fin m → ZMod 2)) := (hP _).2 ⟨P.add_mem hx.1 hy.1, fun q => xy (eq_of_add q)⟩
    rw [mem_insert, mem_insert, mem_singleton] at hs
    rw [sum_insert (by simp [xy, xz]), sum_pair yz]
    rcases hs with q | q | q
    · exact absurd (add_eq_left.1 q) hy.2
    · exact absurd (add_eq_right.1 q) hx.2
    · rw [← q, ← add_assoc]; exact two_zero _

end Resolutions
