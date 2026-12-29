module

public import Decomp.Graphs.Law
public import Decomp.Graphs.Numbers

@[expose] public section

/-!
# Copies of the commutator in `J(v,k,s)` with large mutual distances

The commutator is a graph of subsets of `1701` points of sizes `850` and `851`. Repeating these subsets, or their complements, in `r` blocks, all the
distances between different vertices of a copy lie between `r` and `v - k - r`. So the image of a second vertex, given the first one, takes at least
`w ^ T` values. When `s` or `v - k - s` is bounded, `v` is larger than a power of `w`, and the previous copies are sufficient.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Decomp.Graphs Decomp.Commutator

/-- The properties used of the subsets representing a pattern. -/
structure Rep {P : Type} (A : P → P → Prop) (e : P → Finset (Fin 1701)) (ev : P → Prop) : Prop where
  inj : Function.Injective e
  card_even : ∀ p, ev p → #(e p) = 850
  card_odd : ∀ p, ¬ ev p → #(e p) = 851
  arc : ∀ p q, A p q → (ev p ∧ ¬ ev q ∧ e p ⊆ e q) ∨ (¬ ev p ∧ ev q ∧ e q ⊆ e p)

lemma commutator_rep : ∃ (e : Vertex → Finset (Fin 1701)) (ev : Vertex → Prop), Rep commutator.Arc e ev := by
  refine ⟨commutatorEmbedding.toSet, fun p => commutator.stage p % 2 = 0, commutatorEmbedding.injective, fun p h => ?_, fun p h => ?_, fun p q h => ?_⟩
  · have := commutatorEmbedding.card p; rwa [if_pos h] at this
  · have := commutatorEmbedding.card p; rwa [if_neg h] at this
  · have hst := h.stage_succ
    have hp := commutatorEmbedding.card p
    have hq := commutatorEmbedding.card q
    by_cases h0 : commutator.stage p % 2 = 0
    · have h1 : ¬ commutator.stage q % 2 = 0 := by omega
      rw [if_pos h0] at hp
      rw [if_neg h1] at hq
      refine .inl ⟨h0, h1, (commutatorEmbedding.arc p q h).resolve_right fun h' => ?_⟩
      have := card_le_card h'
      omega
    · have h1 : commutator.stage q % 2 = 0 := by omega
      rw [if_neg h0] at hp
      rw [if_pos h1] at hq
      refine .inr ⟨h0, h1, (commutatorEmbedding.arc p q h).resolve_left fun h' => ?_⟩
      have := card_le_card h'
      omega

section Blocks

variable {β : Type} [Fintype β] [DecidableEq β] {r n v k : ℕ} (ψ : (Fin r × β) ⊕ Fin n ≃ Fin v)

/-- `r` equal blocks and a remainder. -/
def blockSet (D : Finset β) (R : Finset (Fin n)) : Finset (Fin v) := (((univ : Finset (Fin r)) ×ˢ D).disjSum R).map ψ.toEmbedding

lemma blockSet_card (D : Finset β) (R : Finset (Fin n)) : #(blockSet ψ D R) = r * #D + #R := by
  rw [blockSet, card_map, card_disjSum, card_product, card_univ, Fintype.card_fin]

lemma blockSet_sdiff (D D' : Finset β) (R R' : Finset (Fin n)) : blockSet ψ D R \ blockSet ψ D' R' = blockSet ψ (D \ D') (R \ R') := by
  rw [blockSet, blockSet, ← Finset.map_sdiff, blockSet]
  congr 1
  ext x
  rcases x with x | x <;> simp

end Blocks

lemma sdiff_pos_of_ne {A B : Finset (Fin 1701)} (h : A ≠ B) (hc : #A = #B) : 1 ≤ #(A \ B) := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero, sdiff_eq_empty_iff_subset]
  exact fun hs => h (eq_of_subset_of_card_le hs hc.ge)

/-- **Copies with large distances.** -/
theorem exists_far {P : Type} {A : P → P → Prop} {e : P → Finset (Fin 1701)} {ev : P → Prop} (H : Rep A e ev) {v k s r : ℕ} (hr : 1 ≤ r) (h1 : 2553 * r ≤ s) (h2 : 852 * r ≤ v - k - s)
    (hsk : s ≤ k) (hv : 2 * k ≤ v) (hks : k + s < v) :
    ∃ φ : P → Subsets v k, (∀ p q, A p q → dis (φ p) (φ q) = s) ∧ ∀ p q, p ≠ q → r ≤ dis (φ p) (φ q) ∧ dis (φ p) (φ q) + r ≤ v - k := by
  classical
  have subc : ∀ p, #(e p) ≤ 851 := fun p => by by_cases h : ev p; exacts [(H.card_even p h).le.trans (by norm_num), (H.card_odd p h).le]
  have dle : ∀ p q, #(e p \ e q) ≤ 851 := fun p q => (card_le_card sdiff_subset).trans (subc p)
  have dle' : ∀ p q, ev p → #(e p \ e q) ≤ 850 := fun p q h => (card_le_card sdiff_subset).trans (H.card_even p h).le
  have csum : ∀ p q, #(e p) + #(e q \ e p) = #(e q) + #(e p \ e q) := fun p q => by
    have a := card_sdiff_add_card_inter (e p) (e q)
    have b := card_sdiff_add_card_inter (e q) (e p)
    rw [inter_comm] at b; omega
  have zero : ∀ p q, e p ⊆ e q → #(e p \ e q) = 0 := fun p q h => by rw [card_eq_zero, sdiff_eq_empty_iff_subset]; exact h
  by_cases hcase : s + 1701 * r ≤ k
  · -- inclusions in `r` blocks, reversed inclusions in `r` other blocks
    obtain ⟨U, U', hU, hU', hUU⟩ := exists_two (n := v - 3402 * r) (a := k - 1701 * r) (b := k - 1701 * r) (c := k - 1700 * r - s) (by omega) (by omega) (by omega)
    obtain ⟨ψ⟩ : Nonempty ((Fin r × (Fin 1701 ⊕ Fin 1701)) ⊕ Fin (v - 3402 * r) ≃ Fin v) := Fintype.card_eq.1 (by simp; omega)
    have u1 := card_sdiff_add_card_inter U U'
    have u2 := card_sdiff_add_card_inter U' U
    rw [inter_comm] at u2
    let D : P → Finset (Fin 1701 ⊕ Fin 1701) := fun p => (e p).disjSum (e p)ᶜ
    let R : P → Finset (Fin (v - 3402 * r)) := fun p => if ev p then U else U'
    have Dc : ∀ p, #(D p) = 1701 := fun p => by
      have := subc p
      rw [card_disjSum, card_compl, Fintype.card_fin]; omega
    have Rc : ∀ p, #(R p) = k - 1701 * r := fun p => by simp only [R]; split_ifs; exacts [hU, hU']
    have Dd : ∀ p q, #(D p \ D q) = #(e p \ e q) + #(e q \ e p) := fun p q => by
      have : D p \ D q = (e p \ e q).disjSum (e q \ e p) := by
        ext x; rcases x with x | x <;> simp [D, and_comm]
      rw [this, card_disjSum]
    let φ : P → Subsets v k := fun p => ⟨blockSet ψ (D p) (R p), by rw [blockSet_card, Dc, Rc]; omega⟩
    have hd : ∀ p q, dis (φ p) (φ q) = r * (#(e p \ e q) + #(e q \ e p)) + #(R p \ R q) := fun p q => by
      change #(blockSet ψ (D p) (R p) \ blockSet ψ (D q) (R q)) = _
      rw [blockSet_sdiff, blockSet_card, Dd]
    have Rsame : ∀ p q, (ev p ↔ ev q) → #(R p \ R q) = 0 := fun p q h => by simp only [R, h, Finset.sdiff_self, card_empty]
    have Rdiff : ∀ p q, ¬ (ev p ↔ ev q) → #(R p \ R q) = s - r := fun p q h => by
      simp only [R]
      by_cases h1 : ev p <;> by_cases h2 : ev q <;> simp only [h1, h2, if_true, if_false]
      · exact absurd (iff_of_true h1 h2) h
      · omega
      · omega
      · exact absurd (iff_of_false h1 h2) h
    refine ⟨φ, fun p q h => ?_, fun p q hpq => ?_⟩
    · rw [hd]
      rcases H.arc p q h with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · have := csum p q
        rw [H.card_even p a, H.card_odd q b, zero p q c] at this
        rw [Rdiff p q fun h => b (h.1 a), zero p q c, show #(e q \ e p) = 1 by omega]; omega
      · have := csum p q
        rw [H.card_odd p a, H.card_even q b, zero q p c] at this
        rw [Rdiff p q fun h => a (h.2 b), zero q p c, show #(e p \ e q) = 1 by omega]; omega
    · rw [hd]
      have pos : 1 ≤ #(e p \ e q) + #(e q \ e p) := by
        by_contra c
        have c1 : e p \ e q = ∅ := card_eq_zero.1 (by omega)
        have c2 : e q \ e p = ∅ := card_eq_zero.1 (by omega)
        exact hpq (H.inj (Subset.antisymm (sdiff_eq_empty_iff_subset.1 c1) (sdiff_eq_empty_iff_subset.1 c2)))
      have up : #(e p \ e q) + #(e q \ e p) ≤ 1701 := by
        rw [← card_union_of_disjoint disjoint_sdiff_sdiff]
        exact (card_le_univ _).trans (by simp)
      have m1 := Nat.mul_le_mul_left r pos
      have m2 := Nat.mul_le_mul_left r up
      by_cases h : ev p ↔ ev q
      · rw [Rsame p q h]; omega
      · rw [Rdiff p q h]; omega
  · -- complements at the odd stages
    obtain ⟨U, U', hU, hU', hUU⟩ := exists_two (n := v - 1701 * r) (a := k - 850 * r) (b := k - 850 * r) (c := k - s) (by omega) (by omega) (by omega)
    obtain ⟨ψ⟩ : Nonempty ((Fin r × Fin 1701) ⊕ Fin (v - 1701 * r) ≃ Fin v) := Fintype.card_eq.1 (by simp; omega)
    have u1 := card_sdiff_add_card_inter U U'
    have u2 := card_sdiff_add_card_inter U' U
    rw [inter_comm] at u2
    let D : P → Finset (Fin 1701) := fun p => if ev p then e p else (e p)ᶜ
    let R : P → Finset (Fin (v - 1701 * r)) := fun p => if ev p then U else U'
    have Dc : ∀ p, #(D p) = 850 := fun p => by
      simp only [D]; split_ifs with h
      · exact H.card_even p h
      · rw [card_compl, Fintype.card_fin, H.card_odd p h]
    have Rc : ∀ p, #(R p) = k - 850 * r := fun p => by simp only [R]; split_ifs; exacts [hU, hU']
    let φ : P → Subsets v k := fun p => ⟨blockSet ψ (D p) (R p), by rw [blockSet_card, Dc, Rc]; omega⟩
    have hd : ∀ p q, dis (φ p) (φ q) = r * #(D p \ D q) + #(R p \ R q) := fun p q => by
      change #(blockSet ψ (D p) (R p) \ blockSet ψ (D q) (R q)) = _
      rw [blockSet_sdiff, blockSet_card]
    have cc : ∀ X Y : Finset (Fin 1701), Xᶜ \ Yᶜ = Y \ X := fun X Y => by ext x; simp [and_comm]
    -- same parity
    have same : ∀ p q, p ≠ q → (ev p ↔ ev q) → 1 ≤ #(D p \ D q) ∧ #(R p \ R q) = 0 := fun p q hpq h => by
      refine ⟨?_, by simp only [R, h, Finset.sdiff_self, card_empty]⟩
      simp only [D]
      by_cases h1 : ev p
      · rw [if_pos h1, if_pos (h.1 h1)]
        exact sdiff_pos_of_ne (fun c => hpq (H.inj c)) (by rw [H.card_even p h1, H.card_even q (h.1 h1)])
      · have h2 : ¬ ev q := fun c => h1 (h.2 c)
        rw [if_neg h1, if_neg h2, cc]
        exact sdiff_pos_of_ne (fun c => hpq (H.inj c).symm) (by rw [H.card_odd p h1, H.card_odd q h2])
    have Rdiff : ∀ p q, ¬ (ev p ↔ ev q) → #(R p \ R q) = s - 850 * r := fun p q h => by
      simp only [R]
      by_cases h1 : ev p <;> by_cases h2 : ev q <;> simp only [h1, h2, if_true, if_false]
      · exact absurd (iff_of_true h1 h2) h
      · omega
      · omega
      · exact absurd (iff_of_false h1 h2) h
    have Dle : ∀ p q, #(D p \ D q) ≤ 850 := fun p q => (card_le_card sdiff_subset).trans (Dc p).le
    have full : ∀ p q, Disjoint (D p) (D q) → #(D p \ D q) = 850 := fun p q h => by rw [sdiff_eq_self_of_disjoint h, Dc]
    refine ⟨φ, fun p q h => ?_, fun p q hpq => ?_⟩
    · rw [hd]
      rcases H.arc p q h with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · rw [Rdiff p q fun h => b (h.1 a), full p q]
        · omega
        · simp only [D, if_pos a, if_neg b]
          exact disjoint_left.2 fun x hx hx' => mem_compl.1 hx' (c hx)
      · rw [Rdiff p q fun h => a (h.2 b), full p q]
        · omega
        · simp only [D, if_pos b, if_neg a]
          exact disjoint_left.2 fun x hx hx' => mem_compl.1 hx (c hx')
    · rw [hd]
      have m2 := Nat.mul_le_mul_left r (Dle p q)
      by_cases h : ev p ↔ ev q
      · obtain ⟨a, b⟩ := same p q hpq h
        have m1 := Nat.mul_le_mul_left r a
        rw [b]; omega
      · rw [Rdiff p q h]; omega

/-- **Copies for bounded `k`**: disjoint sets. -/
theorem exists_small {P : Type} [Fintype P] (hP : Nonempty P) {v k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hv : k + Fintype.card P * s + s < v) :
    ∃ φ : P → Subsets v k, ∀ p q, p ≠ q → dis (φ p) (φ q) = s := by
  classical
  obtain ⟨ψ⟩ : Nonempty ((Fin (k - s) ⊕ (P × Fin s)) ⊕ Fin (v - (k - s) - Fintype.card P * s) ≃ Fin v) := Fintype.card_eq.1 (by simp; omega)
  let F : P → Finset ((Fin (k - s) ⊕ (P × Fin s)) ⊕ Fin (v - (k - s) - Fintype.card P * s)) := fun p =>
    ((univ : Finset (Fin (k - s))).disjSum (({p} : Finset P) ×ˢ (univ : Finset (Fin s)))).disjSum ∅
  have Fc : ∀ p, #((F p).map ψ.toEmbedding) = k := fun p => by
    rw [card_map, card_disjSum, card_disjSum, card_product, card_singleton]; simp; omega
  refine ⟨fun p => ⟨(F p).map ψ.toEmbedding, Fc p⟩, fun p q hpq => ?_⟩
  change #((F p).map ψ.toEmbedding \ (F q).map ψ.toEmbedding) = s
  rw [← Finset.map_sdiff, card_map]
  have : F p \ F q = ((∅ : Finset (Fin (k - s))).disjSum (({p} : Finset P) ×ˢ (univ : Finset (Fin s)))).disjSum ∅ := by
    ext x
    rcases x with (x | ⟨p', x⟩) | x
    · simp [F]
    · simp only [F, mem_sdiff, inl_mem_disjSum, inr_mem_disjSum, mem_product, mem_singleton, mem_univ, and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hpq (h.symm.trans h')⟩⟩
    · simp [F]
  rw [this, card_disjSum, card_disjSum, card_product, card_singleton]; simp

end Decomp.Large
