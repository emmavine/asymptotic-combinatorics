module

public import RuskeySavage.Tools.Dispersion

@[expose] public section

/-!
# The dispersion lemma (ii): products of different transition matrices

As in the article: between two consecutive sets of reachable states, the bipartite graph of the nonzero
entries has degeneracy `O(log n)` by the edge isoperimetric inequality (`EdgeIso`).
The matrix splits into a part with few entries per row and a part with few entries per column
(`exists_split`), and each part has a small quadratic norm (`schur_sq_le`). Everything is written with
squares, so no operator norm is needed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage Filter Topology

variable {n : ℕ} {α : Type*} [Fintype α]

/-! ## Splitting a sparse relation -/

/-- If every nonempty sub-rectangle has a row or a column with at most `k` related pairs, the relation
splits into a part with at most `k` pairs per row and a part with at most `k` pairs per column. -/
lemma exists_split {β : Type*} [DecidableEq α] [DecidableEq β] (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] {k : ℝ} (N : ℕ) (A : Finset α) (B : Finset β)
    (hN : A.card + B.card = N)
    (h : ∀ A' ⊆ A, ∀ B' ⊆ B, 0 < A'.card + B'.card →
      (∃ a ∈ A', ((B'.filter fun b => R a b).card : ℝ) ≤ k) ∨
        ∃ b ∈ B', ((A'.filter fun a => R a b).card : ℝ) ≤ k) :
    ∃ T : α → β → Bool, (∀ a ∈ A, ((B.filter fun b => R a b ∧ T a b = true).card : ℝ) ≤ k) ∧
      ∀ b ∈ B, ((A.filter fun a => R a b ∧ T a b = false).card : ℝ) ≤ k := by
  induction N generalizing A B with
  | zero =>
    have hA : A = ∅ := card_eq_zero.1 (by omega)
    have hB : B = ∅ := card_eq_zero.1 (by omega)
    subst hA; subst hB
    exact ⟨fun _ _ => true, by simp, by simp⟩
  | succ N ih =>
    rcases h A (Finset.Subset.refl _) B (Finset.Subset.refl _) (by omega) with ⟨a₀, ha₀, hk⟩ | ⟨b₀, hb₀, hk⟩
    · have hc := card_erase_of_mem ha₀
      have hpos := card_pos.2 ⟨a₀, ha₀⟩
      obtain ⟨T, h1, h2⟩ := ih (A.erase a₀) B (by omega) fun A' hA' B' hB' =>
        h A' (hA'.trans (erase_subset _ _)) B' hB'
      refine ⟨fun a b => if a = a₀ then true else T a b, fun a ha => ?_, fun b hb => ?_⟩
      · by_cases haa : a = a₀
        · subst haa; simpa using hk
        · simpa [haa] using h1 a (mem_erase.2 ⟨haa, ha⟩)
      · refine le_trans ?_ (h2 b hb)
        refine Nat.cast_le.2 (card_le_card fun a ha => ?_)
        obtain ⟨hA, hR, hT⟩ := mem_filter.1 ha
        by_cases haa : a = a₀
        · simp [haa] at hT
        · simp only [haa, if_false] at hT
          exact mem_filter.2 ⟨mem_erase.2 ⟨haa, hA⟩, hR, hT⟩
    · have hc := card_erase_of_mem hb₀
      have hpos := card_pos.2 ⟨b₀, hb₀⟩
      obtain ⟨T, h1, h2⟩ := ih A (B.erase b₀) (by omega) fun A' hA' B' hB' =>
        h A' hA' B' (hB'.trans (erase_subset _ _))
      refine ⟨fun a b => if b = b₀ then false else T a b, fun a ha => ?_, fun b hb => ?_⟩
      · refine le_trans ?_ (h1 a ha)
        refine Nat.cast_le.2 (card_le_card fun b hb => ?_)
        obtain ⟨hB, hR, hT⟩ := mem_filter.1 hb
        by_cases hbb : b = b₀
        · simp [hbb] at hT
        · simp only [hbb, if_false] at hT
          exact mem_filter.2 ⟨mem_erase.2 ⟨hbb, hB⟩, hR, hT⟩
      · by_cases hbb : b = b₀
        · subst hbb; simpa using hk
        · simpa [hbb] using h2 b (mem_erase.2 ⟨hbb, hb⟩)

/-- Schur's test, with squares. -/
lemma schur_sq_le {M : α → α → ℝ} (hM : ∀ u v, 0 ≤ M u v) {r c : ℝ} (hr : ∀ u, ∑ v, M u v ≤ r)
    (hc : ∀ v, ∑ u, M u v ≤ c) (hc0 : 0 ≤ c) (x : α → ℝ) :
    ∑ v, (∑ u, x u * M u v) ^ 2 ≤ r * c * ∑ u, x u ^ 2 := by
  have h1 : ∀ v, (∑ u, x u * M u v) ^ 2 ≤ c * ∑ u, x u ^ 2 * M u v := fun v => by
    have h2 := sum_mul_sq_le_sq_mul_sq univ (fun u => x u * Real.sqrt (M u v))
      (fun u => Real.sqrt (M u v))
    have e1 : ∀ u, x u * Real.sqrt (M u v) * Real.sqrt (M u v) = x u * M u v := fun u => by
      rw [mul_assoc, Real.mul_self_sqrt (hM u v)]
    have e2 : ∀ u, (x u * Real.sqrt (M u v)) ^ 2 = x u ^ 2 * M u v := fun u => by
      rw [mul_pow, Real.sq_sqrt (hM u v)]
    have e3 : ∀ u, Real.sqrt (M u v) ^ 2 = M u v := fun u => Real.sq_sqrt (hM u v)
    simp only [e1, e2, e3] at h2
    refine h2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hc v)
      (sum_nonneg fun u _ => mul_nonneg (sq_nonneg _) (hM u v))
  calc ∑ v, (∑ u, x u * M u v) ^ 2 ≤ ∑ v, c * ∑ u, x u ^ 2 * M u v := sum_le_sum fun v _ => h1 v
    _ = c * ∑ u, x u ^ 2 * ∑ v, M u v := by
        rw [← mul_sum, sum_comm]
        congr 1; exact sum_congr rfl fun u _ => by rw [mul_sum]
    _ ≤ c * ∑ u, x u ^ 2 * r := mul_le_mul_of_nonneg_left
        (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hr u) (sq_nonneg _)) hc0
    _ = r * c * ∑ u, x u ^ 2 := by rw [← sum_mul]; ring

/-! ## Edges between few places -/

/-- Ordered adjacent pairs inside a set of positions: at most `|S| log₂ |S|`. -/
lemma card_adj_inside_le (S : Finset (V n)) :
    ((univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∈ S ∧ (Q n).Adj q.1 q.2).card : ℝ) ≤
      S.card * Real.logb 2 S.card := by
  classical
  have h1 := edgeIso_proved n S
  have h2 : (univ.filter fun q : V n × V n => q.1 ∈ S ∧ (Q n).Adj q.1 q.2).card ≤ S.card * n := by
    have h3 : (univ.filter fun q : V n × V n => q.1 ∈ S ∧ (Q n).Adj q.1 q.2) ⊆
        (S ×ˢ (univ : Finset (Fin n))).image fun q => (q.1, fl q.2 q.1) := by
      rintro ⟨u, v⟩ hq
      obtain ⟨hu, huv⟩ := (mem_filter.1 hq).2
      obtain ⟨i, hi⟩ := adj_iff_flip.1 huv
      exact mem_image.2 ⟨(u, i), mem_product.2 ⟨hu, mem_univ _⟩, Prod.ext rfl hi.symm⟩
    refine (card_le_card h3).trans (card_image_le.trans_eq ?_)
    rw [card_product, card_univ, Fintype.card_fin]
  have h4 : (univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∈ S ∧ (Q n).Adj q.1 q.2).card +
      (univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∉ S ∧ (Q n).Adj q.1 q.2).card =
      (univ.filter fun q : V n × V n => q.1 ∈ S ∧ (Q n).Adj q.1 q.2).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext q; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]
      intro q hq hq'
      exact (mem_filter.1 hq').2.2.1 (mem_filter.1 hq).2.2.1
  have h5 : ((univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∈ S ∧ (Q n).Adj q.1 q.2).card : ℝ) +
      ((univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∉ S ∧ (Q n).Adj q.1 q.2).card : ℝ) ≤
      S.card * n := by exact_mod_cast h4.le.trans h2
  have h6 : (S.card : ℝ) * (n - Real.logb 2 S.card) =
      S.card * n - S.card * Real.logb 2 S.card := by ring
  rw [h6] at h1
  have h7 : ((univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∉ S ∧ (Q n).Adj q.1 q.2).card : ℝ) ≥
      S.card * n - S.card * Real.logb 2 S.card := by convert h1
  linarith

open Classical in
/-- Nonzero entries of a transition matrix between a set `A` of departures and a set `B` of arrivals. -/
lemma card_entries_le {P : α → α → ℝ} {pd pa : α → V n} {c₀ : ℝ}
    (hadj : ∀ u v, P u v ≠ 0 → (Q n).Adj (pd u) (pa v))
    (hd : ∀ x, ((univ.filter fun u => pd u = x).card : ℝ) ≤ c₀)
    (ha : ∀ x, ((univ.filter fun u => pa u = x).card : ℝ) ≤ c₀) (A B : Finset α) {N₀ : ℝ}
    (hN : (A.card : ℝ) + B.card ≤ N₀) (hpos : 0 < A.card + B.card) :
    (((A ×ˢ B).filter fun q => P q.1 q.2 ≠ 0).card : ℝ) ≤
      c₀ ^ 2 * Real.logb 2 N₀ * (A.card + B.card) := by
  set S := A.image pd ∪ B.image pa with hS
  have hScard : (S.card : ℝ) ≤ A.card + B.card := by
    have := (card_union_le (A.image pd) (B.image pa)).trans
      (add_le_add card_image_le card_image_le)
    exact_mod_cast this
  have hS1 : 1 ≤ S.card := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos, hS, union_nonempty,
      image_nonempty, image_nonempty, ← card_pos, ← card_pos]
    omega
  have hc0 : 0 ≤ c₀ := (Nat.cast_nonneg _).trans (hd (fun _ => false))
  set G := univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∈ S ∧ (Q n).Adj q.1 q.2
  have h1 : (((A ×ˢ B).filter fun q => P q.1 q.2 ≠ 0).card : ℝ) ≤ c₀ ^ 2 * G.card := by
    have h2 : (((A ×ˢ B).filter fun q => P q.1 q.2 ≠ 0).card : ℝ) =
        ∑ g ∈ G, ((((A ×ˢ B).filter fun q => P q.1 q.2 ≠ 0).filter
          fun q => (pd q.1, pa q.2) = g).card : ℝ) := by
      rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise]
      intro q hq
      obtain ⟨hq, hP⟩ := mem_filter.1 (mem_coe.1 hq)
      obtain ⟨hA, hB⟩ := mem_product.1 hq
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_union_left _ (mem_image_of_mem _ hA),
        mem_union_right _ (mem_image_of_mem _ hB), hadj _ _ hP⟩)
    have h3 : ∀ g ∈ G, ((((A ×ˢ B).filter fun q => P q.1 q.2 ≠ 0).filter
        fun q => (pd q.1, pa q.2) = g).card : ℝ) ≤ c₀ ^ 2 := fun g _ => by
      have h4 : (((A ×ˢ B).filter fun q => P q.1 q.2 ≠ 0).filter fun q => (pd q.1, pa q.2) = g) ⊆
          (univ.filter fun u => pd u = g.1) ×ˢ (univ.filter fun u => pa u = g.2) := by
        intro q hq
        have := (mem_filter.1 hq).2
        rw [Prod.ext_iff] at this
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, this.1⟩, mem_filter.2 ⟨mem_univ _, this.2⟩⟩
      have h5 : ((((A ×ˢ B).filter fun q => P q.1 q.2 ≠ 0).filter
          fun q => (pd q.1, pa q.2) = g).card : ℝ) ≤
          (univ.filter fun u => pd u = g.1).card * (univ.filter fun u => pa u = g.2).card := by
        exact_mod_cast (card_le_card h4).trans_eq (card_product _ _)
      refine h5.trans ?_
      rw [sq]
      exact mul_le_mul (hd _) (ha _) (Nat.cast_nonneg _) hc0
    rw [h2]
    refine (sum_le_sum h3).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have h6 := card_adj_inside_le S
  have hS1' : (1 : ℝ) ≤ S.card := by exact_mod_cast hS1
  have hlog : Real.logb 2 S.card ≤ Real.logb 2 N₀ :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (hScard.trans hN)
  have hlog0 : 0 ≤ Real.logb 2 S.card := Real.logb_nonneg (by norm_num) hS1'
  calc _ ≤ c₀ ^ 2 * G.card := h1
    _ ≤ c₀ ^ 2 * (S.card * Real.logb 2 S.card) :=
        mul_le_mul_of_nonneg_left (by convert h6) (by positivity)
    _ ≤ c₀ ^ 2 * ((A.card + B.card) * Real.logb 2 N₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hScard hlog hlog0 (by positivity)) (by positivity)
    _ = _ := by ring

/-! ## One step -/

/-- Hypotheses on one transition matrix. -/
structure StepHyp (n : ℕ) (c₀ η : ℝ) (P : α → α → ℝ) (pd pa : α → V n) : Prop where
  nonneg : ∀ u v, 0 ≤ P u v
  small : ∀ u v, P u v ≤ η
  row : ∀ u, ∑ v, P u v ≤ 1
  col : ∀ v, ∑ u, P u v ≤ 1
  adj : ∀ u v, P u v ≠ 0 → (Q n).Adj (pd u) (pa v)
  fib_d : ∀ x, ((univ.filter fun u => pd u = x).card : ℝ) ≤ c₀
  fib_a : ∀ x, ((univ.filter fun u => pa u = x).card : ℝ) ≤ c₀

open Classical in
/-- One step, starting from a vector carried by `A` and arriving in `B`. -/
lemma step_sq_le {c₀ η : ℝ} {P : α → α → ℝ} {pd pa : α → V n} (h : StepHyp n c₀ η P pd pa)
    (hη : 0 ≤ η) {A B : Finset α} (hB : ∀ u ∈ A, ∀ v, P u v ≠ 0 → v ∈ B) {N₀ : ℝ} (hN1 : 1 ≤ N₀)
    (hN : (A.card : ℝ) + B.card ≤ N₀) {x : α → ℝ} (hx : ∀ u ∉ A, x u = 0) :
    ∑ v, (∑ u, x u * P u v) ^ 2 ≤ 8 * c₀ ^ 2 * Real.logb 2 N₀ * η * ∑ u, x u ^ 2 := by
  set k : ℝ := 2 * (c₀ ^ 2 * Real.logb 2 N₀) with hk
  have hlog : 0 ≤ Real.logb 2 N₀ := Real.logb_nonneg (by norm_num) hN1
  have hk0 : 0 ≤ k := by positivity
  obtain ⟨T, hT1, hT2⟩ := exists_split (fun u v => P u v ≠ 0) (k := k) _ A B rfl
    (fun A' hA' B' hB' hpos => by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨c1, c2⟩ := hcon
      push Not at c1 c2
      have e1 := card_entries_le h.adj h.fib_d h.fib_a A' B' (N₀ := N₀)
        (le_trans (add_le_add (Nat.cast_le.2 (card_le_card hA'))
          (Nat.cast_le.2 (card_le_card hB'))) hN) hpos
      have e2 : (((A' ×ˢ B').filter fun q => P q.1 q.2 ≠ 0).card : ℝ) =
          ∑ a ∈ A', ((B'.filter fun b => P a b ≠ 0).card : ℝ) := by
        rw [card_filter, sum_product]
        push_cast
        exact sum_congr rfl fun a _ => by rw [card_filter]; push_cast; rfl
      have e3 : (((A' ×ˢ B').filter fun q => P q.1 q.2 ≠ 0).card : ℝ) =
          ∑ b ∈ B', ((A'.filter fun a => P a b ≠ 0).card : ℝ) := by
        rw [card_filter, sum_product_right]
        push_cast
        exact sum_congr rfl fun a _ => by rw [card_filter]; push_cast; rfl
      have e4 : (A'.card : ℝ) * k ≤ ∑ a ∈ A', ((B'.filter fun b => P a b ≠ 0).card : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun a ha => (c1 a ha).le
      have e5 : (B'.card : ℝ) * k ≤ ∑ b ∈ B', ((A'.filter fun a => P a b ≠ 0).card : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun a ha => (c2 a ha).le
      have e6 : ((A'.card : ℝ) + B'.card) * k ≤ 2 * (c₀ ^ 2 * Real.logb 2 N₀ * (A'.card + B'.card)) := by
        rw [← e2] at e4; rw [← e3] at e5; linarith
      -- one of the two sets is nonempty, so one of the inequalities is strict
      have e7 : ((A'.card : ℝ) + B'.card) * k < 2 * (c₀ ^ 2 * Real.logb 2 N₀ * (A'.card + B'.card)) := by
        rcases Nat.eq_zero_or_pos A'.card with hA0 | hA0
        · have hB0 : B'.Nonempty := card_pos.1 (by omega)
          have : (B'.card : ℝ) * k < ∑ b ∈ B', ((A'.filter fun a => P a b ≠ 0).card : ℝ) := by
            rw [← nsmul_eq_mul, ← sum_const]; exact sum_lt_sum_of_nonempty hB0 fun a ha => c2 a ha
          rw [← e2] at e4; rw [← e3] at this; linarith
        · have : (A'.card : ℝ) * k < ∑ a ∈ A', ((B'.filter fun b => P a b ≠ 0).card : ℝ) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_lt_sum_of_nonempty (card_pos.1 hA0) fun a ha => c1 a ha
          rw [← e3] at e5; rw [← e2] at this; linarith
      rw [hk] at e7
      linarith)
  -- the two parts of the matrix
  set M₁ : α → α → ℝ := fun u v => if u ∈ A ∧ T u v = true then P u v else 0 with hM₁
  set M₂ : α → α → ℝ := fun u v => if u ∈ A ∧ T u v = false then P u v else 0 with hM₂
  have hsplit : ∀ v, ∑ u, x u * P u v = ∑ u, x u * M₁ u v + ∑ u, x u * M₂ u v := fun v => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ A
    · simp only [hM₁, hM₂, hu, true_and]
      cases T u v <;> simp
    · rw [hx u hu]; simp
  have hM₁0 : ∀ u v, 0 ≤ M₁ u v := fun u v => by
    simp only [hM₁]; split_ifs <;> [exact h.nonneg u v; exact le_rfl]
  have hM₂0 : ∀ u v, 0 ≤ M₂ u v := fun u v => by
    simp only [hM₂]; split_ifs <;> [exact h.nonneg u v; exact le_rfl]
  have hM₁P : ∀ u v, M₁ u v ≤ P u v := fun u v => by
    simp only [hM₁]; split_ifs <;> [exact le_rfl; exact h.nonneg u v]
  have hM₂P : ∀ u v, M₂ u v ≤ P u v := fun u v => by
    simp only [hM₂]; split_ifs <;> [exact le_rfl; exact h.nonneg u v]
  have r1 : ∀ u, ∑ v, M₁ u v ≤ k * η := fun u => by
    by_cases hu : u ∈ A
    · calc ∑ v, M₁ u v ≤ ∑ v, (if v ∈ B.filter (fun b => P u b ≠ 0 ∧ T u b = true) then η else 0) :=
            sum_le_sum fun v _ => by
              simp only [hM₁]
              by_cases hv : P u v = 0
              · rw [hv, ite_self]; split_ifs <;> [exact hη; exact le_rfl]
              · by_cases hT : T u v = true
                · rw [if_pos ⟨hu, hT⟩, if_pos (mem_filter.2 ⟨hB u hu v hv, hv, hT⟩)]
                  exact h.small u v
                · rw [if_neg fun h' => hT h'.2]; split_ifs <;> [exact hη; exact le_rfl]
        _ = (B.filter fun b => P u b ≠ 0 ∧ T u b = true).card * η := by
            rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
        _ ≤ k * η := mul_le_mul_of_nonneg_right (hT1 u hu) hη
    · simp only [hM₁, hu, false_and, if_false, sum_const_zero]; positivity
  have c2 : ∀ v, ∑ u, M₂ u v ≤ k * η := fun v => by
    calc ∑ u, M₂ u v ≤ ∑ u, (if u ∈ A.filter (fun a => P a v ≠ 0 ∧ T a v = false) then η else 0) :=
          sum_le_sum fun u _ => by
            simp only [hM₂]
            by_cases hP : P u v = 0
            · rw [hP, ite_self]; split_ifs <;> [exact hη; exact le_rfl]
            · by_cases hT : u ∈ A ∧ T u v = false
              · rw [if_pos hT, if_pos (mem_filter.2 ⟨hT.1, hP, hT.2⟩)]
                exact h.small u v
              · rw [if_neg hT]; split_ifs <;> [exact hη; exact le_rfl]
      _ = (A.filter fun a => P a v ≠ 0 ∧ T a v = false).card * η := by
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      _ ≤ k * η := by
          refine mul_le_mul_of_nonneg_right ?_ hη
          by_cases hv : v ∈ B
          · exact hT2 v hv
          · have : (A.filter fun a => P a v ≠ 0 ∧ T a v = false) = ∅ :=
              filter_eq_empty_iff.2 fun u hu h' => hv (hB u hu v h'.1)
            rw [this]; simpa using hk0
  have s1 := schur_sq_le hM₁0 r1
    (fun v => (sum_le_sum fun u _ => hM₁P u v).trans (h.col v)) zero_le_one x
  have s2 := schur_sq_le hM₂0 (fun u => (sum_le_sum fun v _ => hM₂P u v).trans (h.row u)) c2
    (by positivity) x
  calc ∑ v, (∑ u, x u * P u v) ^ 2
      ≤ ∑ v, (2 * (∑ u, x u * M₁ u v) ^ 2 + 2 * (∑ u, x u * M₂ u v) ^ 2) :=
        sum_le_sum fun v _ => by
          rw [hsplit v]
          nlinarith [sq_nonneg (∑ u, x u * M₁ u v - ∑ u, x u * M₂ u v)]
    _ = 2 * ∑ v, (∑ u, x u * M₁ u v) ^ 2 + 2 * ∑ v, (∑ u, x u * M₂ u v) ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (k * η * 1 * ∑ u, x u ^ 2) + 2 * (1 * (k * η) * ∑ u, x u ^ 2) := by linarith
    _ = _ := by rw [hk]; ring

/-! ## Several steps -/

lemma seqP_succ (P : ℕ → α → α → ℝ) (m : ℕ) (f : α → ℝ) (u : α) :
    seqP P (m + 1) f u = ∑ v, P 0 u v * seqP (fun s => P (s + 1)) m f v := rfl

lemma seqP_nonneg {P : ℕ → α → α → ℝ} (hP : ∀ s u v, 0 ≤ P s u v) {f : α → ℝ} (hf : ∀ v, 0 ≤ f v)
    (m : ℕ) (u : α) : 0 ≤ seqP P m f u := by
  induction m generalizing P u with
  | zero => exact hf u
  | succ m ih =>
    rw [seqP_succ]
    exact sum_nonneg fun v _ => mul_nonneg (hP 0 u v) (ih (fun s => hP (s + 1)) v)

/-- Column sums at most one: the total mass of a column vector does not increase. -/
lemma sum_seqP_le {P : ℕ → α → α → ℝ} (hP : ∀ s u v, 0 ≤ P s u v) (hc : ∀ s v, ∑ u, P s u v ≤ 1)
    {f : α → ℝ} (hf : ∀ v, 0 ≤ f v) (m : ℕ) : ∑ u, seqP P m f u ≤ ∑ v, f v := by
  induction m generalizing P with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [seqP_succ]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun v _ => ?_) (ih (fun s => hP (s + 1)) fun s => hc (s + 1))
    rw [← sum_mul]
    exact mul_le_of_le_one_left (seqP_nonneg (fun s => hP (s + 1)) hf m v) (hc 0 v)

/-- `j` steps from a vector `x` carried by `A`. `D` bounds the number of nonzero entries of a row. -/
lemma seq_forward {c₀ η D : ℝ} (hη : 0 ≤ η) (hD : 1 ≤ D) {N₁ : ℝ} (hN₁ : 1 ≤ N₁) (j : ℕ)
    (P : ℕ → α → α → ℝ) (pd pa : ℕ → α → V n) (hP : ∀ s, StepHyp n c₀ η (P s) (pd s) (pa s))
    (hout : ∀ s u, (Nat.card {v // P s u v ≠ 0} : ℝ) ≤ D) (A : Finset α)
    (hA : (A.card : ℝ) * D ^ j ≤ N₁) (x : α → ℝ) (hx0 : ∀ u, 0 ≤ x u) (hx : ∀ u ∉ A, x u = 0) :
    ∃ y : α → ℝ, (∀ v, 0 ≤ y v) ∧ (∀ (m : ℕ) (f : α → ℝ), ∑ u, x u * seqP P (j + m) f u =
        ∑ v, y v * seqP (fun s => P (s + j)) m f v) ∧
      ∑ v, y v ^ 2 ≤ (8 * c₀ ^ 2 * Real.logb 2 (2 * N₁) * η) ^ j * ∑ u, x u ^ 2 := by
  classical
  induction j generalizing P pd pa A x with
  | zero => exact ⟨x, hx0, fun m f => by simp, by simp⟩
  | succ j ih =>
    set B := A.biUnion fun u => univ.filter fun v => P 0 u v ≠ 0 with hB
    have hBc : (B.card : ℝ) ≤ A.card * D := by
      calc (B.card : ℝ) ≤ ∑ u ∈ A, ((univ.filter fun v => P 0 u v ≠ 0).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _u ∈ A, D := sum_le_sum fun u _ => by
            have := hout 0 u
            rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
        _ = A.card * D := by rw [sum_const, nsmul_eq_mul]
    have hDj : 1 ≤ D ^ j := one_le_pow₀ hD
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have hAD : (A.card : ℝ) * D ≤ N₁ := by
      refine le_trans ?_ hA
      rw [pow_succ, ← mul_assoc, mul_right_comm]
      exact le_mul_of_one_le_right (by positivity) hDj
    have hAN : (A.card : ℝ) + B.card ≤ 2 * N₁ := by
      have : (A.card : ℝ) ≤ A.card * D := le_mul_of_one_le_right hA0 hD
      linarith
    set y₁ : α → ℝ := fun v => ∑ u, x u * P 0 u v with hy₁
    have hy₁0 : ∀ v, 0 ≤ y₁ v := fun v =>
      sum_nonneg fun u _ => mul_nonneg (hx0 u) ((hP 0).nonneg u v)
    have hy₁B : ∀ v ∉ B, y₁ v = 0 := fun v hv => sum_eq_zero fun u _ => by
      by_cases hu : u ∈ A
      · by_cases hPu : P 0 u v = 0
        · rw [hPu, mul_zero]
        · exact absurd (show v ∈ B from mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ v, hPu⟩⟩) hv
      · rw [hx u hu, zero_mul]
    have hstep := step_sq_le (hP 0) hη (A := A) (B := B)
      (fun u hu v hv => mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, hv⟩⟩)
      (N₀ := 2 * N₁) (by linarith) hAN hx
    obtain ⟨y, hy0, hy, hyn⟩ := ih (fun s => P (s + 1)) (fun s => pd (s + 1)) (fun s => pa (s + 1))
      (fun s => hP (s + 1)) (fun s => hout (s + 1)) B
      ((mul_le_mul_of_nonneg_right hBc (by positivity)).trans (by
        refine le_of_eq_of_le ?_ hA; rw [pow_succ]; ring)) y₁ hy₁0 hy₁B
    refine ⟨y, hy0, fun m f => ?_, ?_⟩
    · rw [show j + 1 + m = (j + m) + 1 by omega]
      have h1 : ∑ u, x u * seqP P (j + m + 1) f u =
          ∑ v, y₁ v * seqP (fun s => P (s + 1)) (j + m) f v := by
        simp only [seqP_succ, hy₁, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
      rw [h1, hy m f]
      rfl
    · set θ := 8 * c₀ ^ 2 * Real.logb 2 (2 * N₁) * η with hθ
      have hθ0 : 0 ≤ θ := by
        have : 0 ≤ Real.logb 2 (2 * N₁) := Real.logb_nonneg (by norm_num) (by linarith)
        positivity
      calc ∑ v, y v ^ 2 ≤ θ ^ j * ∑ v, y₁ v ^ 2 := hyn
        _ ≤ θ ^ j * (θ * ∑ u, x u ^ 2) := mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = θ ^ (j + 1) * ∑ u, x u ^ 2 := by rw [pow_succ]; ring

end Combined.Proofs

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology Proofs

/-- **The dispersion lemma (ii)** as stated in `RuskeySavage/Statements/Tools`, with `j = ⌊2(p+1)/a⌋ + 1`. -/
theorem toolDispersionSeq : ToolDispersionSeq := by
  intro a p ha hp
  set j := ⌊2 * (p + 1) / a⌋₊ + 1 with hj
  refine ⟨j, fun c₀ hc => ?_⟩
  have haj : 2 * p + 1 ≤ a * j := by
    have := Nat.lt_floor_add_one (2 * (p + 1) / a)
    rw [div_lt_iff₀ ha] at this
    rw [hj]; push_cast; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- `θ ≤ κ (log n) n^{-a}`
  set κ : ℝ := 8 * c₀ ^ 3 * (1 + j * Real.logb 2 c₀ + j / Real.log 2) with hκ
  have hlogc : 0 ≤ Real.logb 2 c₀ := Real.logb_nonneg (by norm_num) hc
  have hκ0 : 0 < κ := by positivity
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlittle := (Real.isLittleO_pow_log_id_atTop (n := j)).def
    (show (0 : ℝ) < (κ ^ j)⁻¹ by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hcast.eventually hlittle).and
    (hcast.eventually_ge_atTop (Real.exp 1)))
  refine ⟨n₀, fun n hn α _ pd pa P h0 hr hcol hadj hfib hdeg m hm u w => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  classical
  have hn1 : (1 : ℝ) ≤ n := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn0 : (0 : ℝ) < n := by linarith
  have hL1 : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 h2
  have hsmall : (κ * Real.log n) ^ j ≤ n := by
    rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg hn0.le,
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    rw [mul_pow, mul_comm]; exact h1
  set η : ℝ := c₀ * (n : ℝ) ^ (-a) with hη
  have hη0 : 0 ≤ η := by positivity
  set D : ℝ := c₀ * n with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hc hn1
  have hstep : ∀ s, StepHyp n c₀ η (P s) (pd s) (pa s) := fun s =>
    ⟨fun u v => (h0 s u v).1, fun u v => (h0 s u v).2, hr s, hcol s, hadj s,
      fun x => by convert (hfib s x).1, fun x => by convert (hfib s x).2⟩
  obtain ⟨y, hy0, hy, hyn⟩ := seq_forward (n := n) hη0 hD1 (N₁ := D ^ j) (one_le_pow₀ hD1) j P pd pa
    hstep (fun s u => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; convert (hdeg s u).1) {u} (by simp)
    (fun v => if v = u then 1 else 0) (fun v => by split_ifs <;> norm_num)
    (fun v hv => if_neg (by simpa using hv))
  have e1 : ∑ v, (if v = u then (1 : ℝ) else 0) ^ 2 = 1 := by simp
  rw [e1, mul_one] at hyn
  -- the numerical bound `θ^j ≤ n^{-2p}`
  set θ := 8 * c₀ ^ 2 * Real.logb 2 (2 * D ^ j) * η with hθ
  have hθ0 : 0 ≤ θ := by
    have : 0 ≤ Real.logb 2 (2 * D ^ j) :=
      Real.logb_nonneg (by norm_num) (by linarith [one_le_pow₀ hD1 (n := j)])
    positivity
  have hθle : θ ≤ κ * Real.log n * (n : ℝ) ^ (-a) := by
    have g1 : Real.logb 2 (2 * D ^ j) = 1 + j * (Real.logb 2 c₀ + Real.log n / Real.log 2) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
        Real.logb_pow, hD, Real.logb_mul (by positivity) hn0.ne']
      rfl
    have g2 : Real.logb 2 (2 * D ^ j) ≤ (1 + j * Real.logb 2 c₀ + j / Real.log 2) * Real.log n := by
      rw [g1]
      have g3 : 1 + j * Real.logb 2 c₀ ≤ (1 + j * Real.logb 2 c₀) * Real.log n :=
        le_mul_of_one_le_right (by positivity) hL1
      have g4 : (j : ℝ) * (Real.log n / Real.log 2) = j / Real.log 2 * Real.log n := by ring
      rw [mul_add, g4]; linarith
    calc θ = 8 * c₀ ^ 3 * (n : ℝ) ^ (-a) * Real.logb 2 (2 * D ^ j) := by rw [hθ, hη]; ring
      _ ≤ 8 * c₀ ^ 3 * (n : ℝ) ^ (-a) *
          ((1 + j * Real.logb 2 c₀ + j / Real.log 2) * Real.log n) :=
          mul_le_mul_of_nonneg_left g2 (by positivity)
      _ = _ := by rw [hκ]; ring
  have hθj : θ ^ j ≤ ((n : ℝ) ^ (-p)) ^ 2 := by
    calc θ ^ j ≤ (κ * Real.log n * (n : ℝ) ^ (-a)) ^ j := pow_le_pow_left₀ hθ0 hθle j
      _ = (κ * Real.log n) ^ j * ((n : ℝ) ^ (-a)) ^ j := mul_pow _ _ _
      _ ≤ n * ((n : ℝ) ^ (-a)) ^ j := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = (n : ℝ) ^ (1 + -a * j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, Real.rpow_add hn0, Real.rpow_one]
      _ ≤ (n : ℝ) ^ (-p * 2) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = ((n : ℝ) ^ (-p)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hyle : ∀ v, y v ≤ (n : ℝ) ^ (-p) := fun v => by
    refine le_of_sq_le_sq ?_ (by positivity)
    exact ((single_le_sum (f := fun v => y v ^ 2) (fun v _ => sq_nonneg _) (mem_univ v)).trans
      hyn).trans hθj
  -- the remaining steps
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  have e2 : seqP P (j + m') (fun v => if v = w then 1 else 0) u =
      ∑ v, y v * seqP (fun s => P (s + j)) m' (fun v => if v = w then 1 else 0) v := by
    rw [← hy]; simp
  have hf0 : ∀ v, (0 : ℝ) ≤ if v = w then 1 else 0 := fun v => by split_ifs <;> norm_num
  have e3 : seqP P (j + m') (fun v => if v = w then 1 else 0) u ≤ (n : ℝ) ^ (-p) := by
    rw [e2]
    calc _ ≤ ∑ v, (n : ℝ) ^ (-p) *
          seqP (fun s => P (s + j)) m' (fun v => if v = w then 1 else 0) v :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hyle v)
            (seqP_nonneg (fun s u v => (h0 (s + j) u v).1) hf0 m' v)
      _ = (n : ℝ) ^ (-p) * ∑ v, seqP (fun s => P (s + j)) m' (fun v => if v = w then 1 else 0) v := by
          rw [mul_sum]
      _ ≤ (n : ℝ) ^ (-p) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (sum_seqP_le (fun s u v => (h0 (s + j) u v).1) (fun s => hcol (s + j)) hf0
            m').trans_eq (by simp)
      _ = _ := mul_one _
  convert e3

end Combined
