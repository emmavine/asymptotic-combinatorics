module

public import SpanningTree.Components

/-!
# Kruskal's formula

For costs in `[0,1]`, the minimum cost of a spanning tree is the integral over `[0,1]` of the
number of components of the graph of the edges of cost at most `t`, minus one.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace SpanningTree

/-- Edges of cost at most `t`. -/
noncomputable def lev {E : Type*} [Fintype E] (c : E → ℝ) (t : ℝ) : Finset E :=
  univ.filter fun e => c e ≤ t

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] {M : MGraph V E}

/-- `F` is the edge set of a spanning tree: it connects all vertices and has `|V| - 1` edges. -/
def IsSpanningTree (M : MGraph V E) (F : Finset E) : Prop :=
  M.cc F = 1 ∧ F.card + 1 = Fintype.card V

/-- The cost given by Kruskal's formula. -/
noncomputable def L (M : MGraph V E) (c : E → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ((M.cc (lev c t) : ℝ) - 1)

lemma conn_insert_congr {S T : Finset E} (h : M.conn S = M.conn T) (e : E) :
    M.conn (insert e S) = M.conn (insert e T) := by
  ext v w; rw [conn_insert_iff, conn_insert_iff, h]

lemma exists_greedy (c : E → ℝ) (S : Finset E) :
    ∃ F ⊆ S, ∀ t, M.conn (F.filter fun e => c e ≤ t) = M.conn (S.filter fun e => c e ≤ t) ∧
      (F.filter fun e => c e ≤ t).card + M.cc (S.filter fun e => c e ≤ t) = Fintype.card V := by
  induction S using Finset.induction_on_max_value c with
  | empty => exact ⟨∅, subset_rfl, fun t => by simp [cc_empty]⟩
  | insert a s ha hmax ih =>
    obtain ⟨F, hF, h⟩ := ih
    have hs : ∀ t, c a ≤ t → s.filter (fun e => c e ≤ t) = s := fun t ht =>
      Finset.filter_true_of_mem fun x hx => (hmax x hx).trans ht
    have hFs : ∀ t, c a ≤ t → F.filter (fun e => c e ≤ t) = F := fun t ht =>
      Finset.filter_true_of_mem fun x hx => (hmax x (hF hx)).trans ht
    by_cases hc : M.conn s (M.src a) (M.tgt a)
    · refine ⟨F, hF.trans (subset_insert _ _), fun t => ?_⟩
      by_cases ht : c a ≤ t
      · rw [Finset.filter_insert, if_pos ht, hs t ht]
        have := h t
        rw [hs t ht] at this
        rw [conn_insert_of_conn hc, cc_insert_of_conn hc]; exact this
      · rw [Finset.filter_insert, if_neg ht]; exact h t
    · refine ⟨insert a F, insert_subset_insert _ hF, fun t => ?_⟩
      by_cases ht : c a ≤ t
      · rw [Finset.filter_insert, if_pos ht, Finset.filter_insert, if_pos ht, hs t ht, hFs t ht]
        have := h t
        rw [hs t ht, hFs t ht] at this
        refine ⟨conn_insert_congr this.1 a, ?_⟩
        rw [Finset.card_insert_of_notMem fun h' => ha (hF h')]
        have := cc_insert_of_not_conn hc
        omega
      · rw [Finset.filter_insert, if_neg ht, Finset.filter_insert, if_neg ht]; exact h t

lemma lev_mono (c : E → ℝ) {s t : ℝ} (h : s ≤ t) : lev c s ⊆ lev c t := by
  intro e he; simp only [lev, mem_filter, mem_univ, true_and] at *; exact he.trans h

lemma cc_lev_antitone (c : E → ℝ) : Antitone fun t => (M.cc (lev c t) : ℝ) :=
  fun _ _ h => Nat.cast_le.2 (cc_anti (lev_mono c h))

lemma intervalIntegrable_lev (c : E → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => (M.cc (lev c t) : ℝ) - 1) volume a b :=
  ((cc_lev_antitone c).intervalIntegrable).sub intervalIntegrable_const

/-- `∑ c e` as an integral over levels. -/
lemma sum_eq_integral {c : E → ℝ} (h0 : ∀ e, 0 ≤ c e) (h1 : ∀ e, c e ≤ 1) (F : Finset E) :
    IntervalIntegrable (fun t => ((F.filter fun e => t < c e).card : ℝ)) volume 0 1 ∧
    ∑ e ∈ F, c e = ∫ t in (0 : ℝ)..1, ((F.filter fun e => t < c e).card : ℝ) := by
  have key : ∀ e, IntervalIntegrable (fun t => if t < c e then (1 : ℝ) else 0) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (if t < c e then (1 : ℝ) else 0) = c e := by
    intro e
    have hanti : Antitone fun t => if t < c e then (1 : ℝ) else 0 := by
      intro s t hst
      dsimp only
      split_ifs <;> first | linarith | norm_num
    refine ⟨hanti.intervalIntegrable, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := c e)
      hanti.intervalIntegrable hanti.intervalIntegrable]
    have a1 : ∫ t in (0 : ℝ)..(c e), (if t < c e then (1 : ℝ) else 0) = ∫ t in (0 : ℝ)..(c e), 1 := by
      apply intervalIntegral.integral_congr_ae
      have : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c e := by simp [ae_iff]
      filter_upwards [this] with t ht hmem
      rw [Set.uIoc_of_le (h0 e)] at hmem
      rw [if_pos (lt_of_le_of_ne hmem.2 ht)]
    have a2 : ∫ t in (c e)..1, (if t < c e then (1 : ℝ) else 0) = ∫ t in (c e)..1, 0 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (h1 e)] at ht
      exact if_neg (not_lt.2 ht.1)
    rw [a1, a2]; simp
  have e1 : (fun t => ((F.filter fun e => t < c e).card : ℝ))
      = fun t => ∑ e ∈ F, if t < c e then (1 : ℝ) else 0 := by
    funext t; rw [Finset.card_filter]; push_cast; rfl
  rw [e1]
  refine ⟨by simpa [Finset.sum_fn] using IntervalIntegrable.sum F fun e _ => (key e).1, ?_⟩
  rw [intervalIntegral.integral_finsetSum fun e _ => (key e).1]
  exact Finset.sum_congr rfl fun e _ => (key e).2.symm

lemma L_le_of_connects [Nonempty V] {c : E → ℝ} (h0 : ∀ e, 0 ≤ c e) (h1 : ∀ e, c e ≤ 1)
    {F : Finset E} (hF : M.cc F = 1) : M.L c ≤ ∑ e ∈ F, c e := by
  rw [(sum_eq_integral h0 h1 F).2]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_lev c 0 1)
    (sum_eq_integral h0 h1 F).1 fun t _ => ?_
  have a1 := cc_le_union_add (M := M) (lev c t) (F.filter fun e => t < c e)
  have a2 : M.cc (lev c t ∪ F.filter fun e => t < c e) ≤ M.cc F := cc_anti fun e he => by
    simp only [lev, mem_union, mem_filter, mem_univ, true_and]
    rcases le_or_gt (c e) t with h | h
    · exact Or.inl h
    · exact Or.inr ⟨he, h⟩
  have a3 : M.cc (lev c t) ≤ 1 + (F.filter fun e => t < c e).card := by omega
  have : (M.cc (lev c t) : ℝ) ≤ 1 + (F.filter fun e => t < c e).card := by exact_mod_cast a3
  linarith

lemma exists_tree_cost_eq {c : E → ℝ} (h0 : ∀ e, 0 ≤ c e) (h1 : ∀ e, c e ≤ 1)
    (hM : M.cc univ = 1) : ∃ F, M.IsSpanningTree F ∧ ∑ e ∈ F, c e = M.L c := by
  obtain ⟨F, -, hF⟩ := exists_greedy (M := M) c univ
  have f1 := hF 1
  rw [Finset.filter_true_of_mem fun e _ => h1 e, Finset.filter_true_of_mem fun e _ => h1 e, hM] at f1
  refine ⟨F, ⟨?_, f1.2⟩, ?_⟩
  · rw [← hM]; unfold cc; rw [f1.1]
  · rw [(sum_eq_integral h0 h1 F).2]
    unfold L
    refine intervalIntegral.integral_congr fun t _ => ?_
    have a1 := (hF t).2
    have a2 := Finset.card_filter_add_card_filter_not (s := F) (fun e => c e ≤ t)
    simp only [not_le] at a2
    have a3 : (F.filter fun e => t < c e).card + 1 = M.cc (lev c t) := by
      unfold lev; have := f1.2; omega
    rw [← a3]; push_cast; ring

/-- Kruskal's formula: `M.L c` is the least cost of a spanning tree. -/
theorem isLeast_L [Nonempty V] {c : E → ℝ} (h0 : ∀ e, 0 ≤ c e) (h1 : ∀ e, c e ≤ 1)
    (hM : M.cc univ = 1) :
    IsLeast {x | ∃ F, M.IsSpanningTree F ∧ x = ∑ e ∈ F, c e} (M.L c) := by
  constructor
  · obtain ⟨F, hF, h⟩ := exists_tree_cost_eq h0 h1 hM
    exact ⟨F, hF, h.symm⟩
  · rintro x ⟨F, hF, rfl⟩
    exact L_le_of_connects h0 h1 hF.1

lemma exists_spanningTree (hM : M.cc univ = 1) : ∃ F, M.IsSpanningTree F :=
  let ⟨F, h, _⟩ := exists_tree_cost_eq (M := M) (c := fun _ => 0) (by simp) (by simp) hM
  ⟨F, h⟩

end MGraph
end SpanningTree
