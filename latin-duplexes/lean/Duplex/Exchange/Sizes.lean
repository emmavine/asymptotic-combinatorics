module

public import Duplex.Exchange.Demands
public import Duplex.Scales.Counting

@[expose] public section

/-!
# Counting centres, and the sizes of the sets of marks and of removed cells

A pair of cells is hit at two distinct letters by at most nine centres. All the bounds on excluded centres follow from this
and from the double counts of `Duplex.Scales.Counting`.
-/

namespace Duplex.Exchange
open Finset Scales Patch
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Table V Cell n} {E : Exps} {S : Selection B E}
  {η Q : ℝ}

namespace Table
variable (B)

theorem card_two {x y : V} (h : x ≠ y) : #{f | x ∈ B.A f ∧ y ∈ B.A f} ≤ 1 :=
  card_le_one.mpr fun f hf f' hf' => B.linear _ _ x y h (mem_filter.mp hf).2.1 (mem_filter.mp hf).2.2
    (mem_filter.mp hf').2.1 (mem_filter.mp hf').2.2

theorem card_hit (e e' : Cell) : #{f | B.Hit f e e'} ≤ 9 := by
  have h1 : ({f | B.Hit f e e'} : Finset Cell) ⊆ ({p ∈ B.A e ×ˢ B.A e' | p.1 ≠ p.2} : Finset (V × V)).biUnion
      fun p => {f | p.1 ∈ B.A f ∧ p.2 ∈ B.A f} := fun f hf => by
    obtain ⟨-, x, hx, y, hy, hne, h2, h3⟩ := mem_filter.mp hf
    exact mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hne⟩, mem_filter.mpr ⟨mem_univ _, h2, h3⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ 1 fun p hp => B.card_two (mem_filter.mp hp).2).trans ?_)
  rw [mul_one]
  refine (card_filter_le _ _).trans ?_
  rw [card_product, B.three, B.three]

/-- Centres which hit one pair of a list. -/
theorem card_hit_exists (T : Finset (V × Cell × Cell)) (Z : Finset Cell) (hZ : ∀ f ∈ Z, ∃ t ∈ T, B.Hit f t.2.1 t.2.2) :
    #Z ≤ 9 * #T := by
  have h1 : Z ⊆ T.biUnion fun t => {f | B.Hit f t.2.1 t.2.2} := fun f hf => by
    obtain ⟨t, ht, h⟩ := hZ f hf
    exact mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  rw [mul_comm]
  exact (card_le_card h1).trans (card_biUnion_le_card_mul _ _ 9 fun t _ => B.card_hit _ _)

/-- Centres which hit the pairs of many letters of a list. -/
theorem card_hit_many (T : Finset (V × Cell × Cell)) {a : ℝ} (ha : 0 < a) (U : Cell → Finset V)
    (hU : ∀ f, ∀ v ∈ U f, ∃ t ∈ T, t.1 = v ∧ B.Hit f t.2.1 t.2.2) : (#{f | a ≤ #(U f)} : ℝ) ≤ 9 * #T / a := by
  refine card_large_le (fun f => Nat.cast_nonneg _) ha ?_
  have h1 : ∀ f, #(U f) ≤ #{t ∈ T | B.Hit f t.2.1 t.2.2} := fun f => by
    refine (card_le_card fun v hv => ?_).trans (card_image_le (f := Prod.fst))
    obtain ⟨t, ht, h2, h3⟩ := hU f v hv
    exact mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, h3⟩, h2⟩
  have h2 : ∑ f, #{t ∈ T | B.Hit f t.2.1 t.2.2} ≤ 9 * #T := by
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun t _ => ?_
    rw [← card_filter]
    exact B.card_hit _ _
  exact_mod_cast (sum_le_sum fun f _ => h1 f).trans h2

theorem sum_star (T : Finset Cell) : ∑ v, #{e ∈ T | v ∈ B.A e} = 3 * #T := by
  simp only [card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e _ => ?_
  rw [← card_filter, filter_mem_eq_inter, univ_inter, B.three]

/-- Pairs of cells with a common letter, one of them in a small set which depends on the letter. -/
theorem card_triples (P : Finset (V × Cell × Cell)) (W : Finset Cell) (T : V → Finset Cell) {N : ℝ}
    (hT : ∀ v, (#(T v) : ℝ) ≤ N) (hP : ∀ t ∈ P, t.2.1 ∈ T t.1 ∧ t.2.2 ∈ W ∧ t.1 ∈ B.A t.2.2) : (#P : ℝ) ≤ 3 * #W * N := by
  have h1 : P ⊆ univ.biUnion fun v => ({v} : Finset V) ×ˢ (T v ×ˢ ({e ∈ W | v ∈ B.A e} : Finset Cell)) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hP t ht
    exact mem_biUnion.mpr ⟨t.1, mem_univ _, mem_product.mpr ⟨mem_singleton_self _, mem_product.mpr
      ⟨h1, mem_filter.mpr ⟨h2, h3⟩⟩⟩⟩
  have h2 : #P ≤ ∑ v, #(T v) * #{e ∈ W | v ∈ B.A e} := by
    refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun v _ => ?_))
    rw [card_product, card_product, card_singleton, one_mul]
  have h3 : (#P : ℝ) ≤ ∑ v, (#(T v) : ℝ) * #{e ∈ W | v ∈ B.A e} := by exact_mod_cast h2
  refine h3.trans ((sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hT v) (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_sum, ← Nat.cast_sum, B.sum_star, mul_comm]
  push_cast
  exact le_rfl

theorem star_le (v : V) : #{e | v ∈ B.A e} ≤ n := (B.card_star v).le

/-- The cells at a letter with another letter in a set. -/
theorem card_star_touch (v : V) (W : Finset V) (hv : v ∉ W) : #{e | v ∈ B.A e ∧ ¬ Disjoint (B.A e) W} ≤ #W := by
  refine (card_le_card (t := W.image (B.join v)) fun e he => ?_).trans card_image_le
  obtain ⟨-, h1, h2⟩ := mem_filter.mp he
  obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.mp h2
  exact mem_image.mpr ⟨w, hw', (B.eq_join h1 hw (B.ty_ne h1 hw fun h => hv (h ▸ hw'))).symm⟩

theorem card_touch_set (W : Finset Cell) : (#{f | ∃ e ∈ W, ¬ Disjoint (B.A f) (B.A e)} : ℝ) ≤ 3 * (#W * n) := by
  have h1 := card_touch (A := B.A) (k := 3) (d := n) (fun e => (B.three e).le) B.star_le W
  calc _ ≤ ((#W * (3 * n) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = _ := by push_cast; ring

end Table

/-! ### Sizes -/

theorem s_pos (E : Exps) (i : ℕ) : 0 < E.s i := by have := E.le_s i; expo E

theorem levels (S : Selection B E) (hQ : E.top + 1000 ≤ Q) : ((S.m + 1 : ℕ) : ℝ) ≤ Q := by
  have : (S.m : ℝ) ≤ E.top := by exact_mod_cast S.m_le
  push_cast
  linarith

/-- A union over the layers. -/
theorem card_layers {α : Type*} (h : Large η Q n) (hQ : E.top + 1000 ≤ Q) (S : Selection B E) (W : ℕ → Finset α) {a c : ℝ}
    (hW : ∀ i ≤ S.m, (#(W i) : ℝ) ≤ n ^ᵣ a) (hc : a + η ≤ c) : (#((range (S.m + 1)).biUnion W) : ℝ) ≤ n ^ᵣ c :=
  calc (#((range (S.m + 1)).biUnion W) : ℝ) ≤ ∑ i ∈ range (S.m + 1), (#(W i) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ n ^ᵣ c := h.le_sum_const (by rw [card_range]; exact levels S hQ)
      (fun i hi => hW i (Nat.lt_succ_iff.mp (mem_range.mp hi))) hc

namespace Selection
variable (S) (h : Large η Q n) (hη : 1000 * η ≤ E.p) (hQ : E.top + 1000 ≤ Q)
include h hη

theorem card_X_le {i : ℕ} (hi : i ≤ S.m) : (#(S.X i) : ℝ) ≤ n ^ᵣ 0.345 := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact S.card_X₀.trans (h.mono (by expo E))
  · have := E.s_le i
    exact (S.card_X i hi h0).trans (h.mono (by expo E))

include hQ

theorem card_Xs : (#S.Xs : ℝ) ≤ n ^ᵣ 0.35 := card_layers h hQ S _ (fun _ hi => S.card_X_le h hη hi) (by expo E)

theorem card_marks : (#S.marks : ℝ) ≤ n ^ᵣ (0.5 - 1.8 * E.b) := by
  have hQ0 : (0 : ℝ) ≤ E.top := Nat.cast_nonneg _
  have h1 : ∀ i ≤ S.m, (#{v | n ^ᵣ (0.50 + E.s i + 2 * E.b) ≤ #{e ∈ S.R i | v ∈ B.A e}} : ℝ) ≤
      n ^ᵣ (0.5 - 2 * E.b + E.ε + η) := fun i hi => by
    have h2 := card_large_le (f := fun v => (#{e ∈ S.R i | v ∈ B.A e} : ℝ)) (fun v => Nat.cast_nonneg _)
      (h.pos (0.50 + E.s i + 2 * E.b)) (M := 3 * #(S.R i)) (by exact_mod_cast (B.sum_star (S.R i)).le)
    refine h2.trans (h.le_div (h.le_const_mul (by linarith) (S.card_R i hi) (Nat.cast_nonneg _) le_rfl) le_rfl ?_)
    linarith
  have h2 : S.marks ⊆ S.Xs ∪ (range (S.m + 1)).biUnion fun i =>
      {v | n ^ᵣ (0.50 + E.s i + 2 * E.b) ≤ #{e ∈ S.R i | v ∈ B.A e}} := fun v hv => by
    rcases mem_union.mp hv with hv | hv
    · exact mem_union_left _ hv
    · obtain ⟨-, i, hi, h3⟩ := mem_filter.mp hv
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), mem_filter.mpr ⟨mem_univ _, h3⟩⟩)
  have h3 : (#S.marks : ℝ) ≤ #S.Xs + #((range (S.m + 1)).biUnion fun i =>
      ({v | n ^ᵣ (0.50 + E.s i + 2 * E.b) ≤ #{e ∈ S.R i | v ∈ B.A e}} : Finset V)) := by
    exact_mod_cast (card_le_card h2).trans (card_union_le _ _)
  exact h3.trans (h.le_add (S.card_Xs h hη hQ) (card_layers h hQ S _ h1 le_rfl) (by expo E) (by expo E))

theorem card_single : (#S.single : ℝ) ≤ n ^ᵣ (1 + E.s S.m + 2 * E.ε) :=
  card_layers h hQ S _ (fun i hi => (S.card_R i hi).trans (h.mono (by have := E.s_mono hi; expo E))) (a := 1 + E.s S.m + E.ε) (by expo E)

/-- The candidates of a layer, off the letters of `X 0`. -/
theorem card_cand {i : ℕ} (hi : i ≤ S.m) :
    (#{e ∈ S.cand i | Disjoint (B.A e) (S.X 0)} : ℝ) ≤ n ^ᵣ (1 + E.s i + E.b + 2 * E.ε) := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have h1 : ({e ∈ S.cand 0 | Disjoint (B.A e) (S.X 0)} : Finset Cell) ⊆ S.R 0 := fun e he =>
      cand_R (mem_filter.mp he).1 (mem_filter.mp he).2
    exact (by exact_mod_cast card_le_card h1 : _ ≤ (#(S.R 0) : ℝ)).trans ((S.card_R 0 hi).trans (h.mono (by expo E)))
  · have h1 : ({e ∈ S.cand i | Disjoint (B.A e) (S.X 0)} : Finset Cell) ⊆ S.R i ∪ univ.filter fun e => ∃ v ∈ S.X i, v ∈ B.A e :=
      fun e he => by
        obtain ⟨-, h2, -⟩ := mem_filter.mp (mem_filter.mp he).1
        refine mem_union.mpr (h2.imp id fun h3 => ?_)
        obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp h3
        exact mem_filter.mpr ⟨mem_univ _, v, hv', hv⟩
    have h2 : #{e ∈ S.cand i | Disjoint (B.A e) (S.X 0)} ≤ #(S.R i) + #(S.X i) * n :=
      (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_touch_letters B.star_le _) _))
    have h3 : (#{e ∈ S.cand i | Disjoint (B.A e) (S.X 0)} : ℝ) ≤ #(S.R i) + #(S.X i) * (n : ℝ) := by exact_mod_cast h2
    exact h3.trans (h.le_add (S.card_R i hi) (h.le_mul (S.card_X i hi h0) h.self.le (Nat.cast_nonneg _) le_rfl)
      (by expo E) (by expo E))

theorem card_lost : (#S.lost : ℝ) ≤ n ^ᵣ 1.36 := by
  refine card_layers h hQ S _ (a := 1.35) (fun i hi => ?_) (by expo E)
  have h1 : S.cand i ⊆ S.R i ∪ univ.filter fun e => ∃ v ∈ S.X i, v ∈ B.A e := fun e he => by
    obtain ⟨-, h2, -⟩ := mem_filter.mp he
    refine mem_union.mpr (h2.imp id fun h3 => ?_)
    obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp h3
    exact mem_filter.mpr ⟨mem_univ _, v, hv', hv⟩
  have h2 : #(S.cand i) ≤ #(S.R i) + #(S.X i) * n :=
    (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_touch_letters B.star_le _) _))
  have h3 : (#(S.cand i) : ℝ) ≤ #(S.R i) + #(S.X i) * (n : ℝ) := by exact_mod_cast h2
  have h4 := E.s_le i
  exact h3.trans (h.le_add (S.card_R i hi) (h.le_mul (S.card_X_le h hη hi) h.self.le (Nat.cast_nonneg _) le_rfl)
    (by expo E) (by expo E))

/-- Degrees in the set of all removed cells, off the removed letters. -/
theorem deg_lost {v : V} (hv : v ∉ S.Xs) : (#{e ∈ S.lost | v ∈ B.A e} : ℝ) ≤ n ^ᵣ (1 - E.b + η) := by
  have h1 : ({e ∈ S.lost | v ∈ B.A e} : Finset Cell) ⊆ ({e | (∃ i ≤ S.m, e ∈ S.R i) ∧ v ∈ B.A e} : Finset Cell) ∪
      univ.filter fun e => v ∈ B.A e ∧ ¬ Disjoint (B.A e) S.Xs := fun e he => by
    obtain ⟨he, hve⟩ := mem_filter.mp he
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
    obtain ⟨-, h2, -⟩ := mem_filter.mp he
    exact mem_union.mpr (h2.imp (fun h3 => mem_filter.mpr ⟨mem_univ _, ⟨i, hi, h3⟩, hve⟩)
      fun h3 => mem_filter.mpr ⟨mem_univ _, hve, fun h4 => h3 (h4.mono_right (X_sub hi))⟩)
  have h2 : (#{e ∈ S.lost | v ∈ B.A e} : ℝ) ≤ #{e | (∃ i ≤ S.m, e ∈ S.R i) ∧ v ∈ B.A e} + #S.Xs := by
    exact_mod_cast (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (B.card_star_touch v _ hv) _))
  exact h2.trans (h.le_add (S.deg_R v fun i hi hX => hv (X_sub hi hX)) (S.card_Xs h hη hQ) le_rfl (by expo E))

end Selection

end

end Duplex.Exchange
