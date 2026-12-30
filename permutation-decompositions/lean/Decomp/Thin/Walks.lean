module

public import Mathlib

@[expose] public section

/-!
# Walks instead of connected sets

In a graph with degrees at most `d`, given by a symmetric relation `R`, a walk is a list of vertices in which consecutive elements are
related. There are few walks through a given vertex, and every finite set is a union of vertex sets of walks `w` with
`|w| ≤ 2 |set of w|`, without edges between different ones.
-/

namespace Decomp.Thin

open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {R : Ω → Ω → Prop}

lemma sum_cons {l : ℕ} (φ : List Ω → ℕ) : ∑ w : Fin (l + 1) → Ω, φ (List.ofFn w) = ∑ v, ∑ w : Fin l → Ω, φ (v :: List.ofFn w) := by
  rw [← (Fin.consEquiv fun _ : Fin (l + 1) => Ω).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  congr 1
  exact List.ofFn_cons v w

open Classical in
/-- Walks of length `l` after a given vertex. -/
lemma walks_from {d : ℕ} (hd : ∀ u, #(univ.filter fun v => R u v) ≤ d) (l : ℕ) (x : Ω) :
    ∑ w : Fin l → Ω, (if (x :: List.ofFn w).IsChain R then 1 else 0) ≤ d ^ l := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [sum_cons fun w => if (x :: w).IsChain R then 1 else 0]
    calc _ ≤ ∑ v, if R x v then d ^ l else 0 := sum_le_sum fun v _ => by
          split_ifs with h
          · refine le_trans (sum_le_sum fun w _ => ?_) (ih v)
            simp only [List.isChain_cons_cons, h, true_and, le_refl]
          · exact (sum_eq_zero fun w _ => if_neg fun c => h (List.isChain_cons_cons.1 c).1).le
      _ ≤ d ^ (l + 1) := by
          rw [← sum_filter, sum_const, smul_eq_mul, pow_succ']
          exact Nat.mul_le_mul_right _ (hd x)

open Classical in
/-- Walks of length `l` through a given vertex. -/
lemma walks_through (hR : ∀ u v, R u v → R v u) {d : ℕ} (d1 : 1 ≤ d) (hd : ∀ u, #(univ.filter fun v => R u v) ≤ d) (l : ℕ) (x : Ω) :
    ∑ w : Fin l → Ω, (if (List.ofFn w).IsChain R ∧ x ∈ List.ofFn w then 1 else 0) ≤ l * d ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_cons fun w => if w.IsChain R ∧ x ∈ w then 1 else 0]
    have step : ∀ (v : Ω) (w : Fin l → Ω), (if (v :: List.ofFn w).IsChain R ∧ x ∈ v :: List.ofFn w then 1 else 0)
        ≤ (if v = x then (if (x :: List.ofFn w).IsChain R then 1 else 0) else 0)
          + if (v :: List.ofFn w).IsChain R ∧ x ∈ List.ofFn w then 1 else 0 := by
      intro v w
      by_cases hv : v = x
      · subst hv; by_cases c : (v :: List.ofFn w).IsChain R <;> simp [c]
      · by_cases c : (v :: List.ofFn w).IsChain R <;> simp [c, hv, Ne.symm hv]
    have one : ∑ v, ∑ w : Fin l → Ω, (if v = x then (if (x :: List.ofFn w).IsChain R then 1 else 0) else 0) ≤ d ^ l := by
      rw [sum_eq_single x (fun v _ hv => sum_eq_zero fun w _ => if_neg hv) (by simp)]
      simp only [if_true]
      exact walks_from hd l x
    have two : ∑ v, ∑ w : Fin l → Ω, (if (v :: List.ofFn w).IsChain R ∧ x ∈ List.ofFn w then 1 else 0) ≤ d * (l * d ^ l) := by
      rw [sum_comm]
      refine le_trans (sum_le_sum fun w _ => ?_) ((mul_sum _ _ _).symm.trans_le (Nat.mul_le_mul_left d ih))
      by_cases c : (List.ofFn w).IsChain R ∧ x ∈ List.ofFn w
      · rw [if_pos c, mul_one]
        obtain ⟨c1, c2⟩ := c
        obtain ⟨u, t, e⟩ : ∃ u t, List.ofFn w = u :: t := List.exists_cons_of_ne_nil fun h => by rw [h] at c2; simp at c2
        refine le_trans ?_ (hd u)
        rw [← card_filter]
        refine card_le_card fun v hv => ?_
        have := (mem_filter.1 hv).2.1
        rw [e] at this
        exact mem_filter.2 ⟨mem_univ _, hR _ _ (List.isChain_cons_cons.1 this).1⟩
      · rw [if_neg c, mul_zero]
        refine (sum_eq_zero fun v _ => if_neg fun h => c ⟨?_, h.2⟩).le
        exact h.1.tail
    calc _ ≤ _ := sum_le_sum fun v _ => sum_le_sum fun w _ => step v w
      _ ≤ d ^ l + d * (l * d ^ l) := by simp only [sum_add_distrib]; exact Nat.add_le_add one two
      _ ≤ (l + 1) * d ^ (l + 1) := by
          have : d ^ l ≤ d ^ (l + 1) := Nat.pow_le_pow_right d1 (Nat.le_succ l)
          rw [add_mul, one_mul, add_comm]
          refine Nat.add_le_add (le_of_eq ?_) this
          rw [pow_succ]; ring

open Classical in
/-- All walks of length `l + 1`. -/
lemma walks_all {d : ℕ} (hd : ∀ u, #(univ.filter fun v => R u v) ≤ d) (l : ℕ) :
    ∑ w : Fin (l + 1) → Ω, (if (List.ofFn w).IsChain R then 1 else 0) ≤ Fintype.card Ω * d ^ l := by
  rw [sum_cons fun w => if w.IsChain R then 1 else 0]
  exact (sum_le_sum fun v _ => walks_from hd l v).trans_eq (by rw [sum_const, card_univ, smul_eq_mul])

/-- **Decomposition into walks.** `Φ` is subadditive on sets without edges between them. -/
theorem sets_of_walks (hR : ∀ u v, R u v → R v u) {Φ : Finset Ω → ℝ} {τ : ℝ} (h0 : Φ ∅ ≤ 0)
    (hadd : ∀ W U, Disjoint W U → (∀ u ∈ W, ∀ v ∈ U, ¬ R u v) → Φ (W ∪ U) ≤ Φ W + Φ U)
    (hw : ∀ w : List Ω, w ≠ [] → w.IsChain R → w.length ≤ 2 * #w.toFinset → Φ w.toFinset ≤ τ * #w.toFinset) (U : Finset Ω) :
    Φ U ≤ τ * #U := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simpa using h0
    set C : Finset (Finset Ω) := U.powerset.filter fun W => ∃ w : List Ω, w ≠ [] ∧ w.IsChain R ∧ w.length ≤ 2 * #W ∧ w.toFinset = W with hC
    have hne : C.Nonempty := ⟨{x}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hx), [x], by simp, by simp, by simp, by simp⟩⟩
    obtain ⟨W, hW, hmax⟩ := exists_max_image C card hne
    obtain ⟨hWU, w, w0, w1, w2, w3⟩ := mem_filter.1 hW
    rw [mem_powerset] at hWU
    have sep : ∀ u ∈ W, ∀ v ∈ U \ W, ¬ R u v := by
      intro u hu v hv huv
      obtain ⟨hvU, hvW⟩ := mem_sdiff.1 hv
      have hu' : u ∈ w := by rw [← List.mem_toFinset, w3]; exact hu
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu'
      have mem : insert v W ∈ C := by
        refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hvU hWU), l₁ ++ u :: v :: u :: l₂, by simp, ?_, ?_, ?_⟩
        · rw [List.isChain_split] at w1 ⊢
          exact ⟨w1.1, List.isChain_cons_cons.2 ⟨huv, List.isChain_cons_cons.2 ⟨hR _ _ huv, w1.2⟩⟩⟩
        · rw [card_insert_of_notMem hvW]
          simp only [List.length_append, List.length_cons] at w2 ⊢
          omega
        · rw [← w3]; ext z; simp only [List.mem_toFinset, List.mem_append, List.mem_cons, mem_insert]; tauto
      have := hmax _ mem
      rw [card_insert_of_notMem hvW] at this
      omega
    have Wne : W.Nonempty := by
      rw [← w3, List.toFinset_nonempty_iff]; exact w0
    have lt : U \ W ⊂ U := sdiff_ssubset hWU Wne
    have h1 := hadd W (U \ W) disjoint_sdiff sep
    rw [union_sdiff_of_subset hWU] at h1
    have h2 := ih _ lt
    have h3 := hw w w0 w1 (by rw [w3]; exact w2)
    rw [w3] at h3
    have h4 : (#U : ℝ) = #W + #(U \ W) := by
      have := card_sdiff_add_card_eq_card hWU
      rw [← this]; push_cast; ring
    rw [h4, mul_add]
    linarith

end Decomp.Thin
