module

public import RuskeySavage.Tools.SpectralGap

@[expose] public section

/-!
# The grid theorem: a forest is a union of edge-disjoint paths

Between an odd vertex and another odd vertex of the same component there is a path; removing its edges makes
both ends even and changes no other parity. Repeating this exhausts a forest, and every odd vertex is
the end of exactly one path (`path_decomposition`). Each path comes with its alternating function
`± 1`, whose degrees vanish except at the two ends.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ## The alternating function of a walk -/

/-- Indicator of one edge. -/
def oneEdge (e₀ : Sym2 α) : Sym2 α → ℝ := fun e => if e = e₀ then 1 else 0

lemma wdeg_oneEdge {a b : α} (hab : a ≠ b) (v : α) :
    wdeg (oneEdge s(a, b)) v = (if v = a then 1 else 0) + if v = b then 1 else 0 := by
  unfold wdeg oneEdge
  by_cases ha : v = a
  · subst ha
    have : ∀ u, (s(v, u) = s(v, b)) = (u = b) := fun u => propext Sym2.congr_right
    simp only [this, sum_ite_eq', mem_univ, if_true, if_neg hab, add_zero]
  by_cases hb : v = b
  · subst hb
    have : ∀ u, (s(v, u) = s(a, v)) = (u = a) := fun u => by
      rw [Sym2.eq_swap (a := a)]; exact propext Sym2.congr_right
    simp only [this, sum_ite_eq', mem_univ, if_true, if_neg ha, zero_add]
  rw [if_neg ha, if_neg hb, add_zero]
  refine sum_eq_zero fun u _ => if_neg fun h => ?_
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
  exacts [ha h1, hb h1]

/-- Alternating function `+1, -1, +1, …` along a walk. -/
def altOf {G : SimpleGraph α} : ∀ {u v : α}, G.Walk u v → Sym2 α → ℝ
  | _, _, .nil => fun _ => 0
  | u, _, .cons (v := w) _ p => fun e => oneEdge s(u, w) e - altOf p e

/-- Sign of the last edge. -/
def altSign {G : SimpleGraph α} : ∀ {u v : α}, G.Walk u v → ℝ
  | _, _, .nil => -1
  | _, _, .cons _ p => -altSign p

lemma altSign_eq {G : SimpleGraph α} {u v : α} (p : G.Walk u v) :
    altSign p = 1 ∨ altSign p = -1 := by
  induction p with
  | nil => right; rfl
  | cons h p ih => rcases ih with h | h <;> simp [altSign, h]

lemma wdeg_altOf {G : SimpleGraph α} {u v : α} (p : G.Walk u v) (x : α) :
    wdeg (altOf p) x = (if x = u then 1 else 0) + altSign p * if x = v then 1 else 0 := by
  induction p with
  | nil => unfold wdeg; simp only [altOf, altSign, sum_const_zero]; ring
  | @cons a b c h p ih =>
    have h1 : wdeg (altOf (Walk.cons h p)) x = wdeg (oneEdge s(a, b)) x - wdeg (altOf p) x := by
      unfold wdeg; simp only [altOf]; rw [sum_sub_distrib]
    rw [h1, ih, wdeg_oneEdge h.ne]
    simp only [altSign]; ring

lemma altOf_off {G : SimpleGraph α} {u v : α} (p : G.Walk u v) {e : Sym2 α} (he : e ∉ p.edges) :
    altOf p e = 0 := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    simp only [altOf, oneEdge]
    rw [if_neg he.1, ih he.2, sub_zero]

lemma altOf_on {G : SimpleGraph α} {u v : α} (p : G.Walk u v) (hp : p.edges.Nodup) {e : Sym2 α}
    (he : e ∈ p.edges) : altOf p e = 1 ∨ altOf p e = -1 := by
  induction p with
  | nil => simp at he
  | cons h p ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hp
    rw [Walk.edges_cons, List.mem_cons] at he
    simp only [altOf, oneEdge]
    rcases he with rfl | he
    · rw [if_pos rfl, altOf_off p hp.1]; left; ring
    · rw [if_neg fun h' => hp.1 (by rw [← h']; exact he)]
      rcases ih hp.2 he with h' | h' <;> rw [h'] <;> norm_num

/-! ## A second odd vertex in the component -/

lemma exists_odd_reach {O : Finset (Sym2 α)} (hO : IsLoopless O) {u : α} (hu : Odd (deg O u)) :
    ∃ v, v ≠ u ∧ Odd (deg O v) ∧ Reach O u v := by
  classical
  by_contra hcon
  push Not at hcon
  -- the edges of the component of `u`
  set O' := O.filter fun e => ∀ w ∈ e, Reach O u w with hO'
  have hin : ∀ w, Reach O u w → deg O' w = deg O w := fun w hw => by
    unfold deg
    congr 1
    ext e
    simp only [hO', mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun x hx => ?_⟩, h.2⟩⟩
    by_cases hxw : x = w
    · rw [hxw]; exact hw
    · have he : e = s(w, x) := ((Sym2.mem_and_mem_iff (Ne.symm hxw)).1 ⟨h.2, hx⟩)
      refine hw.trans (Adj.reachable ?_)
      rw [edgeGraph, fromEdgeSet_adj]
      exact ⟨by rw [← he]; exact h.1, Ne.symm hxw⟩
  have hout : ∀ w, ¬ Reach O u w → deg O' w = 0 := fun w hw => by
    rw [deg_eq_zero_iff]
    exact fun e he hwe => hw ((mem_filter.1 he).2 w hwe)
  have hodd : univ.filter (fun w => Odd (deg O' w)) = {u} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      by_cases hw : Reach O u w
      · rw [hin w hw] at h
        by_contra hne
        exact hcon w hne h hw
      · rw [hout w hw] at h; simp at h
    · rintro rfl
      rw [hin w (Reachable.refl w)]; exact hu
  have hsum : ∑ w, deg O' w = 2 * O'.card :=
    ForestPieces.sum_deg_eq fun e he => hO e (mem_filter.1 he).1
  have h1 : Odd (∑ w, deg O' w) := by
    rw [Finset.odd_sum_iff_odd_card_odd, hodd, card_singleton]; exact odd_one
  rw [hsum] at h1
  exact (Nat.not_odd_iff_even.2 ⟨O'.card, by ring⟩) h1

/-! ## The decomposition -/

/-- A family of edge-disjoint paths covering `O`, given by their ends and alternating functions. -/
structure PathFamily (O : Finset (Sym2 α)) (ι : Type) [Fintype ι] (a b : ι → α)
    (A : ι → Sym2 α → ℝ) (τ : ι → ℝ) : Prop where
  val : ∀ i e, A i e = 0 ∨ A i e = 1 ∨ A i e = -1
  cover : ∀ e, ∑ i, |A i e| = if e ∈ O then 1 else 0
  sign : ∀ i, τ i = 1 ∨ τ i = -1
  deg_eq : ∀ i x, wdeg (A i) x = (if x = a i then 1 else 0) + τ i * if x = b i then 1 else 0
  odd_a : ∀ i, Odd (deg O (a i))
  odd_b : ∀ i, Odd (deg O (b i))
  ab : ∀ i, a i ≠ b i
  aa : ∀ i j, a i = a j → i = j
  bb : ∀ i j, b i = b j → i = j
  ab' : ∀ i j, a i ≠ b j

/-- **Decomposition of a forest** into edge-disjoint paths, every vertex being the end of at most one
path. -/
theorem path_decomposition (O : Finset (Sym2 α)) (hO : IsLoopless O) (hac : IsAcyc O) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (a b : ι → α) (A : ι → Sym2 α → ℝ) (τ : ι → ℝ),
      PathFamily O ι a b A τ := by
  classical
  induction hN : O.card using Nat.strong_induction_on generalizing O with
  | _ N ih =>
    by_cases hempty : O = ∅
    · subst hempty
      exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, fun i => i.elim,
        fun i => i.elim, by constructor <;> simp⟩
    obtain ⟨u, hu1⟩ := hac O (Finset.Subset.refl _) (nonempty_iff_ne_empty.2 hempty)
    have hu : Odd (deg O u) := by rw [hu1]; exact odd_one
    obtain ⟨v, hvu, hv, ⟨w⟩⟩ := exists_odd_reach hO hu
    set p := w.bypass with hp
    have hpath : p.IsPath := w.bypass_isPath
    have hnd : p.edges.Nodup := Walk.edges_nodup_of_support_nodup hpath.support_nodup
    set P := p.edges.toFinset with hP
    have hPO : P ⊆ O := fun e he => by
      have := Walk.edges_subset_edgeSet p (List.mem_toFinset.1 he)
      rw [edgeGraph, edgeSet_fromEdgeSet] at this
      exact this.1
    have hPne : P.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      have h1 : p.edges = [] := by rwa [hP, List.toFinset_eq_empty_iff] at h0
      have h2 : p.length = 0 := by rw [← Walk.length_edges, h1]; rfl
      exact hvu (Walk.eq_of_length_eq_zero h2).symm
    -- parity of the degrees in `P`
    have hPdeg : ∀ x, Even (deg P x) ↔ (x ≠ u ∧ x ≠ v) := fun x => by
      have h1 : deg P x = p.edges.countP fun e => x ∈ e := by
        unfold deg
        rw [hP, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
        congr 1; ext e; simp
      rw [h1, hpath.isTrail.even_countP_edges_iff x]
      exact ⟨fun h => h (Ne.symm hvu), fun h _ => h⟩
    set O' := O \ P with hO'
    have hdegO : ∀ x, deg O x = deg O' x + deg P x := fun x => by
      unfold deg
      rw [← card_union_of_disjoint, ← filter_union, hO', sdiff_union_of_subset hPO]
      exact disjoint_filter_filter disjoint_sdiff_self_left
    have hO'odd : ∀ x, Odd (deg O' x) → Odd (deg O x) ∧ x ≠ u ∧ x ≠ v := fun x hx => by
      have h1 : x ≠ u ∧ x ≠ v := by
        by_contra hc
        have h2 : Odd (deg P x) := by
          rw [← Nat.not_even_iff_odd, hPdeg]; exact hc
        have h3 : Odd (deg O x) := by
          rw [not_and_or, not_not, not_not] at hc
          rcases hc with rfl | rfl <;> assumption
        have h4 := hdegO x
        have h5 : Even (deg O x) := by rw [h4]; exact hx.add_odd h2
        exact (Nat.not_even_iff_odd.2 h3) h5
      refine ⟨?_, h1⟩
      rw [hdegO x]; exact hx.add_even ((hPdeg x).2 h1)
    obtain ⟨ι, _, _, a, b, A, τ, hF⟩ := ih O'.card (by
      rw [← hN]
      exact card_lt_card (sdiff_ssubset hPO hPne)) O' (fun e he => hO e (mem_sdiff.1 he).1)
      (fun S hS => hac S (hS.trans sdiff_subset)) rfl
    refine ⟨Option ι, inferInstance, inferInstance, fun i => i.elim u a, fun i => i.elim v b,
      fun i => i.elim (altOf p) A, fun i => i.elim (altSign p) τ, ?_⟩
    have habs : ∀ e, |altOf p e| = if e ∈ P then 1 else 0 := fun e => by
      by_cases he : e ∈ P
      · rw [if_pos he]
        rcases altOf_on p hnd (List.mem_toFinset.1 he) with h | h <;> rw [h] <;> norm_num
      · rw [if_neg he, altOf_off p fun h => he (List.mem_toFinset.2 h), abs_zero]
    constructor
    · rintro (_ | i) e
      · by_cases he : e ∈ p.edges
        · exact Or.inr (altOf_on p hnd he)
        · exact Or.inl (altOf_off p he)
      · exact hF.val i e
    · intro e
      rw [Fintype.sum_option]
      change |altOf p e| + ∑ i, |A i e| = _
      rw [hF.cover, habs]
      by_cases h1 : e ∈ P
      · rw [if_pos h1, if_neg fun h => (mem_sdiff.1 h).2 h1, if_pos (hPO h1), add_zero]
      · by_cases h2 : e ∈ O
        · rw [if_neg h1, if_pos (mem_sdiff.2 ⟨h2, h1⟩), if_pos h2, zero_add]
        · rw [if_neg h1, if_neg fun h => h2 (mem_sdiff.1 h).1, if_neg h2, zero_add]
    · rintro (_ | i)
      · exact altSign_eq p
      · exact hF.sign i
    · rintro (_ | i) x
      · exact wdeg_altOf p x
      · exact hF.deg_eq i x
    · rintro (_ | i)
      · exact hu
      · exact (hO'odd _ (hF.odd_a i)).1
    · rintro (_ | i)
      · exact hv
      · exact (hO'odd _ (hF.odd_b i)).1
    · rintro (_ | i)
      · exact Ne.symm hvu
      · exact hF.ab i
    · rintro (_ | i) (_ | j) h
      · rfl
      · exact absurd h.symm (hO'odd _ (hF.odd_a j)).2.1
      · exact absurd h (hO'odd _ (hF.odd_a i)).2.1
      · rw [hF.aa i j h]
    · rintro (_ | i) (_ | j) h
      · rfl
      · exact absurd h.symm (hO'odd _ (hF.odd_b j)).2.2
      · exact absurd h (hO'odd _ (hF.odd_b i)).2.2
      · rw [hF.bb i j h]
    · rintro (_ | i) (_ | j) h
      · exact hvu h.symm
      · exact (hO'odd _ (hF.odd_b j)).2.1 h.symm
      · exact (hO'odd _ (hF.odd_a i)).2.2 h
      · exact hF.ab' i j h

end Combined.Proofs
