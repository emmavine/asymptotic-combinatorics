module

public import RuskeySavage.Ordering.ActivatingSquares
public import RuskeySavage.Foundations.Components

@[expose] public section

/-!
# Removing the cycles of the support of `f`

If the support of a nonnegative weight `f` on the free edges contains a cycle, the alternating sum along the
cycle (of even length) is a nonzero direction with zero degrees.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Ranks

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- Alternating sum of the indicators of a list of edges. -/
def alt : List (Sym2 (V n)) → Sym2 (V n) → ℝ
  | [], _ => 0
  | a :: l, e => (if e = a then 1 else 0) - alt l e

lemma alt_eq_zero {l : List (Sym2 (V n))} {e : Sym2 (V n)} (h : e ∉ l) : alt l e = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at h
    simp [alt, h.1, ih h.2]

lemma wdeg_ind (a : Sym2 (V n)) (v : V n) :
    wdeg (fun e => if e = a then (1 : ℝ) else 0) v = if v ∈ a then 1 else 0 := by
  rw [wdeg_eq_sum, sum_eq_single a]
  · rw [if_pos rfl]
  · intro e _ he
    rw [if_neg he, ite_self]
  · simp

lemma wdeg_alt_cons (a : Sym2 (V n)) (l : List (Sym2 (V n))) (v : V n) :
    wdeg (alt (a :: l)) v = (if v ∈ a then 1 else 0) - wdeg (alt l) v := by
  rw [← wdeg_ind a v]
  exact sum_sub_distrib _ _

lemma wdeg_alt_walk {G : SimpleGraph (V n)} {x y : V n} (p : G.Walk x y) (v : V n) :
    wdeg (alt p.edges) v =
      (if v = x then 1 else 0) - (-1) ^ p.length * (if v = y then 1 else 0) := by
  induction p with
  | nil => simp [alt, wdeg]
  | @cons a b c h p ih =>
    have hne : a ≠ b := h.ne
    rw [Walk.edges_cons, wdeg_alt_cons, ih, Walk.length_cons, pow_succ]
    have : (if v ∈ s(a, b) then (1 : ℝ) else 0) =
        (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      simp only [Sym2.mem_iff]
      by_cases h1 : v = a
      · subst h1; simp [hne]
      · simp [h1]
    rw [this]
    ring

/-- The cube is bipartite. -/
lemma walk_parity {G : SimpleGraph (V n)} (hG : G ≤ Q n) {x y : V n} (p : G.Walk x y) :
    (IsEvenV x ↔ IsEvenV y) ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hab : IsEvenV a ↔ ¬ IsEvenV b := by
      obtain ⟨i, rfl⟩ := adj_dir (hG h)
      have h := CubeParity.even_flip i a
      unfold fl
      tauto
    rw [Walk.length_cons, Nat.even_add_one, ← ih]
    tauto

/-- A cycle in the support of `f` gives a direction with zero degrees. -/
lemma exists_circulation {M : Finset (Sym2 (V n))} {f : Sym2 (V n) → ℝ}
    (hf : ∀ e, e ∉ freeE M → f e = 0) (h : ¬ IsAcyc (wsupp f)) :
    ∃ g : Sym2 (V n) → ℝ, (∀ e, g e ≠ 0 → f e ≠ 0) ∧ (∀ v, wdeg g v = 0) ∧ ∃ e, 0 < g e := by
  classical
  have hmem : ∀ e : Sym2 (V n), e ∈ wsupp f ↔ f e ≠ 0 := fun e => by
    unfold wsupp; rw [mem_filter]; simp
  have hcube : ∀ e ∈ wsupp f, e ∈ (Q n).edgeSet := fun e he => by
    by_contra hc
    exact (hmem e).1 he (hf e fun h => hc (mem_freeE.1 h).1)
  have hloop : IsLoopless (wsupp f) := fun e he =>
    (Q n).not_isDiag_of_mem_edgeSet (hcube e he)
  rw [RuskeySavage.isAcyc_iff_isAcyclic hloop] at h
  unfold SimpleGraph.IsAcyclic at h
  push Not at h
  obtain ⟨u, p, hp⟩ := h
  have hle : edgeGraph (wsupp f) ≤ Q n := fun a b hab =>
    hcube _ (by exact_mod_cast ((fromEdgeSet_adj _).1 hab).1)
  have heven : Even p.length := (walk_parity hle p).1 Iff.rfl
  have hedges : ∀ e ∈ p.edges, f e ≠ 0 := fun e he => by
    have h1 := p.edges_subset_edgeSet he
    rw [edgeGraph, edgeSet_fromEdgeSet] at h1
    exact (hmem e).1 (by exact_mod_cast h1.1)
  refine ⟨alt p.edges, fun e he => hedges e ?_, fun v => ?_, ?_⟩
  · by_contra hc
    exact he (alt_eq_zero hc)
  · rw [wdeg_alt_walk, heven.neg_one_pow, one_mul, sub_self]
  · have hnd := hp.isCircuit.isTrail.edges_nodup
    have hnil : p.edges ≠ [] := fun h => hp.not_nil (Walk.edges_eq_nil.1 h)
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hnil
    rw [hl] at hnd ⊢
    refine ⟨a, ?_⟩
    rw [alt, if_pos rfl, alt_eq_zero (List.nodup_cons.1 hnd).1]
    norm_num

/-- The set of weights with the same degrees as `f`, up to the cycles: a forest can be chosen. -/
theorem exists_forest {M : Finset (Sym2 (V n))} (f : Sym2 (V n) → ℝ) (h0 : ∀ e, 0 ≤ f e)
    (hf : ∀ e, e ∉ freeE M → f e = 0) :
    ∃ f' : Sym2 (V n) → ℝ, (∀ e, 0 ≤ f' e) ∧ (∀ e, e ∉ freeE M → f' e = 0) ∧
      (∀ v, wdeg f' v = wdeg f v) ∧ IsAcyc (wsupp f') := by
  classical
  have hmem : ∀ (f : Sym2 (V n) → ℝ) e, e ∈ wsupp f ↔ f e ≠ 0 := fun f e => by
    unfold wsupp; rw [mem_filter]; simp
  induction hk : (wsupp f).card using Nat.strong_induction_on generalizing f with
  | _ k ih =>
    by_cases hA : IsAcyc (wsupp f)
    · exact ⟨f, h0, hf, fun _ => rfl, hA⟩
    obtain ⟨g, hg, hdeg, e0, he0⟩ := exists_circulation hf hA
    have hne : (univ.filter fun e => 0 < g e).Nonempty := ⟨e0, mem_filter.2 ⟨mem_univ _, he0⟩⟩
    obtain ⟨b, hb, hmin⟩ := exists_min_image _ (fun e => f e / g e) hne
    have hgb := (mem_filter.1 hb).2
    set t := f b / g b with ht
    have ht0 : 0 ≤ t := div_nonneg (h0 b) hgb.le
    set f1 : Sym2 (V n) → ℝ := fun e => f e - t * g e with hf1
    have hzero : ∀ e, f e = 0 → f1 e = 0 := fun e he => by
      have : g e = 0 := by
        by_contra hc
        exact hg e hc he
      simp [hf1, he, this]
    have h10 : ∀ e, 0 ≤ f1 e := fun e => by
      simp only [hf1]
      rcases le_or_gt (g e) 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos ht0 h
        linarith [h0 e]
      · have := (le_div_iff₀ h).1 (hmin e (mem_filter.2 ⟨mem_univ _, h⟩))
        linarith
    have h1b : f1 b = 0 := by
      simp only [hf1, ht]
      rw [div_mul_cancel₀ _ hgb.ne', sub_self]
    have hlt : (wsupp f1).card < k := by
      rw [← hk]
      refine card_lt_card ((ssubset_iff_of_subset fun e he => ?_).2 ⟨b, ?_, ?_⟩)
      · exact (hmem f e).2 fun h => (hmem f1 e).1 he (hzero e h)
      · exact (hmem f b).2 (hg b hgb.ne')
      · exact fun h => (hmem f1 b).1 h h1b
    obtain ⟨f', a1, a2, a3, a4⟩ := ih _ hlt f1 h10 (fun e he => hzero e (hf e he)) rfl
    refine ⟨f', a1, a2, fun v => ?_, a4⟩
    rw [a3 v]
    have : wdeg f1 v = wdeg f v - t * wdeg g v := by
      unfold wdeg
      rw [mul_sum, ← sum_sub_distrib]
    rw [this, hdeg, mul_zero, sub_zero]

end Combined.Ranks
