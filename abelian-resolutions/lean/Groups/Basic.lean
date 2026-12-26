module

public import Groups.Statement

/-!
# The obstruction, and the relations between the statements
-/

@[expose] public section

namespace Groups

open Finset

theorem prod_of_unique {α M : Type} [Fintype α] [CommMonoid M] {T : Set (α × α)} [Fintype T] (p : α × α → α)
    (h : ∀ x, ∃! c, c ∈ T ∧ p c = x) (F : α → M) : ∏ c : T, F (p c) = ∏ x, F x := by
  refine Fintype.prod_bijective (fun c : T => p c) ⟨fun c d e => ?_, fun x => ?_⟩ _ _ fun _ => rfl
  · exact Subtype.ext ((h (p d)).unique ⟨c.2, e⟩ ⟨d.2, rfl⟩)
  · obtain ⟨c, ⟨m, e⟩, -⟩ := h x
    exact ⟨⟨c, m⟩, e⟩

/-- Sum the labels of the cells of a transversal: `2 σ = σ`. -/
theorem theoremObstruction : TheoremObstruction := by
  classical
  intro G _ _ ne T hT
  apply ne
  have hf : Fintype T := Fintype.ofFinite T
  have r := prod_of_unique (T := T) (fun c => c.1) hT.1 fun g : G => Abelianization.of g
  have k := prod_of_unique (T := T) (fun c => c.2) hT.2.1 fun g : G => Abelianization.of g
  have s := prod_of_unique (T := T) (fun c => c.1 * c.2) hT.2.2 fun g : G => Abelianization.of g
  simp only [map_mul] at s
  rw [prod_mul_distrib, r, k] at s
  exact mul_eq_left.1 s

theorem no_decomp_of_obstruction (G : Type) [Group G] [Fintype G] (h : ∏ g : G, Abelianization.of g ≠ 1) :
    numDecomp (fun x y : G => x * y) = 0 := by
  unfold numDecomp
  rw [Nat.card_eq_zero]
  refine Or.inl ⟨fun P => ?_⟩
  obtain ⟨T, ⟨hT, -⟩, -⟩ := P.2.2 ((1 : G), (1 : G))
  exact theoremObstruction G h T (P.2.1 T hT)

theorem abelian_of_group (h : TheoremGroup) : TheoremAbelian := by
  obtain ⟨c, c0, C, n₀, h⟩ := h
  refine ⟨c, c0, C, n₀, fun G _ _ hn hs => ?_⟩
  refine h (Multiplicative G) (by rwa [Fintype.card_multiplicative]) ?_
  rw [← map_prod]
  have : ∏ g : Multiplicative G, g = Multiplicative.ofAdd (∑ g : G, g) := by
    rw [ofAdd_sum]
    exact Fintype.prod_equiv Multiplicative.toAdd _ _ fun _ => rfl
  rw [this, hs, ofAdd_zero, map_one]

theorem sum_zmod_odd {n : ℕ} [NeZero n] (hn : Odd n) : ∑ x : ZMod n, x = 0 := by
  by_contra h
  refine ZMod.ne_neg_self hn h ?_
  rw [← sum_neg_distrib]
  exact (Equiv.sum_comp (Equiv.neg (ZMod n)) fun x => x).symm

theorem cyclic_of_abelian (h : TheoremAbelian) : TheoremCyclic := by
  obtain ⟨c, c0, C, n₀, h⟩ := h
  refine ⟨c, c0, C, n₀, fun n hn odd => ?_⟩
  have : NeZero n := ⟨fun e => by rw [e] at odd; exact absurd odd (by decide)⟩
  exact h (ZMod n) (by rw [ZMod.card]; exact hn) (sum_zmod_odd odd)

end Groups
