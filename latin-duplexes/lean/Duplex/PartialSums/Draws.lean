module

public import Mathlib

@[expose] public section

/-!
# Independent draws, as counts of functions

`ρ` is the set of positions and `κ` the set of entries; a draw is a function `ρ → κ`.
-/

namespace Duplex.Sums
open Finset
open scoped Classical

variable {ρ κ V G : Type*} [Fintype ρ] [Fintype κ]

/-- One position `k` is free: the condition `P` does not depend on it, and for every draw at most `L` values of it satisfy `R`. -/
theorem free_position (k : ρ) (P R : (ρ → κ) → Prop) {L : ℕ} (hP : ∀ y a, P (Function.update y k a) ↔ P y)
    (hR : ∀ y, #{a | R (Function.update y k a)} ≤ L) :
    Fintype.card κ * #{y | P y ∧ R y} ≤ L * #{y | P y} := by
  have h1 : #{z : (ρ → κ) × κ | P z.1 ∧ R z.1} = #{z : (ρ → κ) × κ | P z.1 ∧ R (Function.update z.1 k z.2)} := by
    refine card_bij' (fun z _ => (Function.update z.1 k z.2, z.1 k)) (fun z _ => (Function.update z.1 k z.2, z.1 k))
      ?_ ?_ ?_ ?_
    · rintro ⟨y, a⟩ hz
      simpa [hP] using hz
    · rintro ⟨y, a⟩ hz
      simpa [hP] using hz
    · rintro ⟨y, a⟩ _
      simp
    · rintro ⟨y, a⟩ _
      simp
  have h2 : #{z : (ρ → κ) × κ | P z.1 ∧ R z.1} = Fintype.card κ * #{y | P y ∧ R y} := by
    rw [show ({z : (ρ → κ) × κ | P z.1 ∧ R z.1} : Finset _) = ({y | P y ∧ R y} : Finset (ρ → κ)) ×ˢ univ by ext; simp,
      card_product, card_univ, mul_comm]
  rw [← h2, h1, card_filter, ← univ_product_univ, sum_product, mul_comm L, ← smul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun y _ => ?_
  split
  · next h => simpa [h] using hR y
  · next h => simp [h]

theorem one_position (k : ρ) (R : (ρ → κ) → Prop) {L : ℕ} (hR : ∀ y, #{a | R (Function.update y k a)} ≤ L) :
    Fintype.card κ * #{y | R y} ≤ L * Fintype.card (ρ → κ) := by
  simpa using free_position k (fun _ => True) R (fun _ _ => Iff.rfl) hR

/-- Among the points of `α`, at least `#α ^ 2 / M` ordered pairs fall in the same box. -/
theorem card_sq_le {α : Type*} [Fintype α] {M : ℕ} (f : α → Fin M) :
    Fintype.card α ^ 2 ≤ M * #{z : α × α | f z.1 = f z.2} := by
  have h1 : Fintype.card α = ∑ m, #{a | f a = m} := by
    rw [← card_univ]; exact card_eq_sum_card_fiberwise fun _ _ => mem_coe.mpr (mem_univ _)
  have h2 : #{z : α × α | f z.1 = f z.2} = ∑ m, #{a | f a = m} ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun z => f z.1) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)]
    refine sum_congr rfl fun m _ => ?_
    rw [pow_two, ← card_product]
    congr 1
    ext ⟨a, a'⟩
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h', h ▸ h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h.trans h'.symm, h⟩
  rw [h1, h2]
  simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun m : Fin M => #{a | f a = m})

/-! ### The sum of several draws comes near a given value -/

variable [AddCommGroup G] {letters : κ → Finset V} {b : κ → G} {near : Set G} {L D w : ℕ}

/-- The sum of the draws at the positions of `P` is near `g`. -/
def Hits (b : κ → G) (near : Set G) (P : Finset ρ) (g : G) (y : ρ → κ) : Prop := ∑ j ∈ P, b (y j) - g ∈ near

theorem hits_free (hL : ∀ g, #{i | b i - g ∈ near} ≤ L) {P : Finset ρ} {k : ρ} (hk : k ∈ P) (g : G) (y : ρ → κ) :
    #{a | Hits b near P g (Function.update y k a)} ≤ L := by
  refine (card_le_card fun a ha => ?_).trans (hL (g - ∑ j ∈ P.erase k, b (y j)))
  replace ha : ∑ j ∈ P, b (Function.update y k a j) - g ∈ near := (mem_filter.mp ha).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← add_sum_erase _ _ hk, Function.update_self, sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (ne_of_mem_erase hj)]] at ha
  convert ha using 1
  abel

theorem card_touch_le (hD : ∀ v, #{i | v ∈ letters i} ≤ D) (Z : Finset V) :
    #{i | ¬ Disjoint (letters i) Z} ≤ #Z * D := by
  refine (card_le_card (t := Z.biUnion fun v => {i | v ∈ letters i}) fun i hi => ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun v _ => hD v)
  simp only [mem_filter, mem_univ, true_and, not_disjoint_iff, mem_biUnion] at hi ⊢
  obtain ⟨v, h1, h2⟩ := hi
  exact ⟨v, h2, h1⟩

/-- A third position is left free by a test on two positions. -/
theorem exists_free {P : Finset ρ} (hP : 3 ≤ #P) (j j' : ρ) : ∃ k ∈ P, k ≠ j ∧ k ≠ j' := by
  obtain ⟨k, hk, hn⟩ := exists_mem_notMem_of_card_lt_card (s := {j, j'}) (t := P) (card_le_two.trans_lt hP)
  simp only [mem_insert, mem_singleton, not_or] at hn
  exact ⟨k, hk, hn⟩

theorem chain {N x y F L D : ℕ} (h1 : N * x ≤ L * y) (h2 : N * y ≤ D * F) : N ^ 2 * x ≤ L * D * F := by
  calc N ^ 2 * x = N * (N * x) := by ring
    _ ≤ N * (L * y) := Nat.mul_le_mul_left _ h1
    _ = L * (N * y) := by ring
    _ ≤ L * (D * F) := Nat.mul_le_mul_left _ h2
    _ = L * D * F := by ring

theorem first_test (hL : ∀ g, #{i | b i - g ∈ near} ≤ L) (hD : ∀ v, #{i | v ∈ letters i} ≤ D)
    {P : Finset ρ} (hP : 3 ≤ #P) (g : G) {W : Finset V} (hW : #W ≤ w) (j : ρ) :
    Fintype.card κ ^ 2 * #{y : ρ → κ | ¬ Disjoint (letters (y j)) W ∧ Hits b near P g y} ≤
      L * (D * w) * Fintype.card (ρ → κ) := by
  obtain ⟨k, hk, hkj, -⟩ := exists_free hP j j
  have h1 := free_position k (fun y : ρ → κ => ¬ Disjoint (letters (y j)) W) (Hits b near P g)
    (fun y a => by rw [Function.update_of_ne hkj.symm]) (hits_free hL hk g)
  have h2 := one_position j (fun y : ρ → κ => ¬ Disjoint (letters (y j)) W) (L := D * w)
    (fun y => by
      simp only [Function.update_self]
      exact (card_touch_le hD W).trans (by rw [mul_comm]; gcongr))
  convert chain h1 h2

theorem second_test (h3 : ∀ i, #(letters i) ≤ 3) (hL : ∀ g, #{i | b i - g ∈ near} ≤ L)
    (hD : ∀ v, #{i | v ∈ letters i} ≤ D) {P : Finset ρ} (hP : 3 ≤ #P) (g : G) {j j' : ρ} (hj : j ≠ j') :
    Fintype.card κ ^ 2 * #{y : ρ → κ | ¬ Disjoint (letters (y j)) (letters (y j')) ∧ Hits b near P g y} ≤
      L * (D * 3) * Fintype.card (ρ → κ) := by
  obtain ⟨k, hk, hkj, hkj'⟩ := exists_free hP j j'
  have h1 := free_position k (fun y : ρ → κ => ¬ Disjoint (letters (y j)) (letters (y j'))) (Hits b near P g)
    (fun y a => by rw [Function.update_of_ne hkj.symm, Function.update_of_ne hkj'.symm]) (hits_free hL hk g)
  have h2 := one_position j (fun y : ρ → κ => ¬ Disjoint (letters (y j)) (letters (y j'))) (L := D * 3)
    (fun y => by
      simp only [Function.update_self, Function.update_of_ne hj.symm]
      exact (card_touch_le hD _).trans (by rw [mul_comm]; gcongr; exact h3 _))
  convert chain h1 h2

/-- If the sum of at least three draws comes near `g`, and disjoint entries off `W` never do, then one of the two tests holds.
The number of such draws is bounded. -/
theorem card_hits_le (h0 : ∀ i, (letters i).Nonempty) (h3 : ∀ i, #(letters i) ≤ 3)
    (hL : ∀ g, #{i | b i - g ∈ near} ≤ L) (hD : ∀ v, #{i | v ∈ letters i} ≤ D) {P : Finset ρ} (hP : 3 ≤ #P)
    {m : ℕ} (hm : #P ≤ m) (g : G) {W : Finset V} (hW : #W ≤ w)
    (bad : ∀ J : Finset κ, J.Nonempty → #J ≤ m → (∀ j ∈ J, Disjoint (letters j) W) →
      (J : Set κ).PairwiseDisjoint letters → ∑ j ∈ J, b j - g ∉ near) :
    Fintype.card κ ^ 2 * #{y : ρ → κ | Hits b near P g y} ≤
      L * D * (m * w + 3 * m.choose 2) * Fintype.card (ρ → κ) := by
  let A (j : ρ) : Finset (ρ → κ) := {y | ¬ Disjoint (letters (y j)) W ∧ Hits b near P g y}
  let B (s : Finset ρ) : Finset (ρ → κ) :=
    {y | (∃ j ∈ s, ∃ j' ∈ s, j ≠ j' ∧ ¬ Disjoint (letters (y j)) (letters (y j'))) ∧ Hits b near P g y}
  have hsub : ({y : ρ → κ | Hits b near P g y} : Finset _) ⊆ P.biUnion A ∪ (P.powersetCard 2).biUnion B := by
    intro y hy
    have hy' := (mem_filter.mp hy).2
    by_contra hn
    simp only [mem_union, mem_biUnion, not_or, not_exists, not_and, A, B, mem_filter, mem_univ, true_and,
      mem_powersetCard] at hn
    have hA : ∀ j ∈ P, Disjoint (letters (y j)) W := fun j hj => by
      by_contra hd; exact hn.1 j hj hd hy'
    have hB : ∀ j ∈ P, ∀ j' ∈ P, j ≠ j' → Disjoint (letters (y j)) (letters (y j')) := fun j hj j' hj' hne => by
      by_contra hd
      exact hn.2 {j, j'} ⟨insert_subset hj (singleton_subset_iff.mpr hj'), card_pair hne⟩
        ⟨j, by simp, j', by simp, hne, hd⟩ hy'
    have hinj : Set.InjOn y P := fun j hj j' hj' he => by
      by_contra hne
      have h := hB j hj j' hj' hne
      rw [← he, disjoint_self] at h
      exact (h0 (y j)).ne_empty h
    refine bad (P.image y) ?_ (card_image_le.trans hm) ?_ ?_ ?_
    · exact (card_pos.mp (by omega)).image y
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact hA j hj
    · intro i hi i' hi' hne
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_coe.mp hi)
      obtain ⟨j', hj', rfl⟩ := mem_image.mp (mem_coe.mp hi')
      exact hB j hj j' hj' fun h => hne (h ▸ rfl)
    · rw [sum_image hinj]; exact hy'
  set F := Fintype.card (ρ → κ)
  have hA : ∀ j ∈ P, Fintype.card κ ^ 2 * #(A j) ≤ L * (D * w) * F := fun j _ => first_test hL hD hP g hW j
  have hB : ∀ s ∈ P.powersetCard 2, Fintype.card κ ^ 2 * #(B s) ≤ L * (D * 3) * F := fun s hs => by
    obtain ⟨j, j', hne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
    refine (Nat.mul_le_mul_left _ (card_le_card fun y hy => ?_)).trans (second_test h3 hL hD hP g hne)
    simp only [B, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hy ⊢
    obtain ⟨⟨i, hi, i', hi', hii, hd⟩, hh⟩ := hy
    refine ⟨?_, hh⟩
    rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
    · exact absurd rfl hii
    · exact hd
    · exact fun h => hd h.symm
    · exact absurd rfl hii
  calc _ ≤ Fintype.card κ ^ 2 * (∑ j ∈ P, #(A j) + ∑ s ∈ P.powersetCard 2, #(B s)) :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add card_biUnion_le card_biUnion_le)))
    _ = ∑ j ∈ P, Fintype.card κ ^ 2 * #(A j) + ∑ s ∈ P.powersetCard 2, Fintype.card κ ^ 2 * #(B s) := by
        rw [mul_add, mul_sum, mul_sum]
    _ ≤ #P * (L * (D * w) * F) + (#P).choose 2 * (L * (D * 3) * F) := by
        refine Nat.add_le_add ((sum_le_sum hA).trans_eq (by simp)) ((sum_le_sum hB).trans_eq ?_)
        rw [sum_const, card_powersetCard, smul_eq_mul]
    _ ≤ m * (L * (D * w) * F) + m.choose 2 * (L * (D * 3) * F) := by
        gcongr
    _ = _ := by ring

end Duplex.Sums
