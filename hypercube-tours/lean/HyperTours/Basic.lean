module

public import HyperTours.Statement
public import Tours.Main

/-!
# The hypercube: degree, existence of a tour, least costs
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace HyperTours

open Tours

variable {n : ℕ}

/-! ## Degree -/

lemma adj_iff_update (x y : Cube n) :
    (Q n).Adj x y ↔ ∃ i, y = Function.update x i (!x i) := by
  change #{i | x i ≠ y i} = 1 ↔ _
  rw [card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have h : ∀ j, x j ≠ y j ↔ j = i := fun j => by
      have := Finset.ext_iff.1 hi j; simpa using this
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      have := (h j).2 rfl
      revert this; cases x j <;> cases y j <;> simp
    · rw [Function.update_of_ne hj]
      by_contra hc
      exact hj ((h j).1 (Ne.symm hc))
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

lemma regular_cube (n : ℕ) : (Q n).IsRegularOfDegree n := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (Q n).neighborFinset x = univ.image fun i => Function.update x i (!x i) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, adj_iff_update]
    simp [eq_comm]
  rw [h, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  by_contra hne
  have := congrFun hij i
  simp only at this
  rw [Function.update_self, Function.update_of_ne hne] at this
  revert this; cases x i <;> simp

/-! ## The Gray code: the hypercube has a tour -/

lemma cons_eq {m : ℕ} {b c : Bool} {x y : Cube m}
    (h : (Fin.cons b x : Cube (m+1)) = Fin.cons c y) : b = c ∧ x = y :=
  ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h i.succ⟩

/-- The inclusion of `Q n` in the half `b` of `Q (n+1)`. -/
def half (b : Bool) : Q n →g Q (n+1) where
  toFun x := Fin.cons b x
  map_rel' {x y} h := by
    obtain ⟨i, rfl⟩ := (adj_iff_update x y).1 h
    refine (adj_iff_update _ _).2 ⟨i.succ, ?_⟩
    rw [Fin.cons_succ, Fin.cons_update]

@[simp] lemma half_apply (b : Bool) (x : Cube n) : half b x = Fin.cons b x := rfl

lemma half_injective (b : Bool) : Function.Injective (half (n := n) b) :=
  fun _ _ h => (cons_eq h).2

lemma adj_cons (x : Cube n) (b : Bool) :
    (Q (n+1)).Adj (Fin.cons b x) (Fin.cons (!b) x) :=
  (adj_iff_update _ _).2 ⟨0, by rw [Fin.cons_zero, Fin.update_cons_zero]⟩

/-- A Hamiltonian path of `Q (n+1)` whose ends are adjacent and differ outside letter `0`
for `n ≥ 1`. -/
lemma exists_hamPath (n : ℕ) : ∃ (a b : Cube (n+1)) (p : (Q (n+1)).Walk a b),
    (∀ v, p.support.count v = 1) ∧ (Q (n+1)).Adj a b := by
  have step : ∀ (m : ℕ) (a b : Cube m) (p : (Q m).Walk a b), (∀ v, p.support.count v = 1) →
      ∃ (q : (Q (m+1)).Walk (half false a) (half true a)),
        (∀ v, q.support.count v = 1) ∧
        q.edges = p.edges.map (Sym2.map (half false)) ++
          s(half false b, half true b) :: p.reverse.edges.map (Sym2.map (half true)) := by
    intro m a b p hp
    have h : (Q (m+1)).Adj (half false b) (half true b) := adj_cons b false
    refine ⟨(p.map (half false)).append (.cons h (p.reverse.map (half true))), fun v => ?_, ?_⟩
    · have hs : ((p.map (half false)).append (.cons h (p.reverse.map (half true)))).support
          = p.support.map (half false) ++ p.support.reverse.map (half true) := by
        rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
          SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map,
          SimpleGraph.Walk.support_reverse]
      have key : ∀ (l : List (Cube m)) (c : Bool) (x : Cube m) (c' : Bool),
          (l.map (half c)).count (Fin.cons c' x) = if c = c' then l.count x else 0 := by
        intro l c x c'
        split_ifs with hc
        · subst hc
          exact List.count_map_of_injective l _ (half_injective c) x
        · refine List.count_eq_zero.2 fun hm => ?_
          obtain ⟨y, -, hy⟩ := List.mem_map.1 hm
          exact hc (cons_eq hy).1
      rw [hs, List.count_append]
      conv_lhs => rw [← Fin.cons_self_tail v]
      rw [key, key, List.count_reverse]
      cases v 0 <;> simp [hp]
    · rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_map]
  induction n with
  | zero =>
    let e : Cube 0 := Fin.elim0
    obtain ⟨q, hq, -⟩ := step 0 e e .nil (fun v => by
      rw [Subsingleton.elim v e]; simp)
    exact ⟨_, _, q, hq, adj_cons e false⟩
  | succ n ih =>
    obtain ⟨a, b, p, hp, -⟩ := ih
    obtain ⟨q, hq, -⟩ := step _ a b p hp
    exact ⟨_, _, q, hq, adj_cons a false⟩

/-- The hypercube of dimension at least two has a tour: the statement is not about the
default value of `leastCost`. -/
theorem exists_tour_cube (hn : 2 ≤ n) : ∃ M : Finset (Sym2 (Cube n)), IsTour (Q n) M := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨a, b, p, hp, hab⟩ := exists_hamPath m
  have hne : a ≠ b := hab.ne
  have h : (Q (m+2)).Adj (half false b) (half true b) := adj_cons b false
  set q := (p.map (half false)).append (.cons h (p.reverse.map (half true))) with hq
  have hs : q.support = p.support.map (half false) ++ p.support.reverse.map (half true) := by
    rw [hq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
      SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map,
      SimpleGraph.Walk.support_reverse]
  have key : ∀ (l : List (Cube (m+1))) (c : Bool) (x : Cube (m+1)) (c' : Bool),
      (l.map (half c)).count (Fin.cons c' x) = if c = c' then l.count x else 0 := by
    intro l c x c'
    split_ifs with hc
    · subst hc
      exact List.count_map_of_injective l _ (half_injective c) x
    · refine List.count_eq_zero.2 fun hm => ?_
      obtain ⟨y, -, hy⟩ := List.mem_map.1 hm
      exact hc (cons_eq hy).1
  have hc : ∀ v, q.support.count v = 1 := by
    intro v
    rw [hs, List.count_append]
    conv_lhs => rw [← Fin.cons_self_tail v]
    rw [key, key, List.count_reverse]
    cases v 0 <;> simp [hp]
  have hpath : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_count_le_one]
    exact fun v => (hc v).le
  have h' : (Q (m+2)).Adj (half true a) (half false a) := (adj_cons a false).symm
  have hcyc : (SimpleGraph.Walk.cons h' q).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hpath, fun hm => ?_⟩
    rw [hq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_map] at hm
    have hsame : ∀ (c : Bool) (e : Sym2 (Cube (m+1))),
        Sym2.map (half c) e ≠ s(half true a, half false a) := by
      intro c e
      induction e using Sym2.ind with
      | _ x y =>
        intro he
        rw [Sym2.map_mk, Sym2.eq_iff] at he
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Bool.false_ne_true ((cons_eq h2).1.symm.trans (cons_eq h1).1)
        · exact Bool.false_ne_true ((cons_eq h1).1.symm.trans (cons_eq h2).1)
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨e, -, he⟩ := List.mem_map.1 hm
      exact hsame _ _ he
    rcases List.mem_cons.1 hm with hm | hm
    · rw [Sym2.eq_iff] at hm
      rcases hm with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Bool.false_ne_true (cons_eq h1).1.symm
      · exact hne (cons_eq h2).2
    · obtain ⟨e, -, he⟩ := List.mem_map.1 hm
      exact hsame _ _ he
  refine ⟨_, half true a, SimpleGraph.Walk.cons h' q, ?_, rfl⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  exact ⟨hcyc, fun v => by rw [SimpleGraph.Walk.support_cons, List.tail_cons]; exact hc v⟩

/-! ## A tour is a `2`-factor -/

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma IsTour.isTwoFactor {M : Finset (Sym2 V)} (h : IsTour G M) : IsTwoFactor G M := by
  classical
  obtain ⟨v, p, hp, rfl⟩ := h
  refine ⟨fun e he => p.edges_subset_edgeSet (by simpa using he), fun w => ?_⟩
  have h1 : (p.toSubgraph.neighborSet w).ncard = 2 :=
    hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support w)
  have h2 : {e ∈ p.edges.toFinset | w ∈ e}
      = (p.toSubgraph.neighborSet w).toFinset.image fun u => s(w, u) := by
    ext e
    simp only [mem_filter, List.mem_toFinset, mem_image, Set.mem_toFinset,
      SimpleGraph.Subgraph.mem_neighborSet]
    constructor
    · rintro ⟨he, hw⟩
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hw
      refine ⟨u, ?_, rfl⟩
      exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.2 he
    · rintro ⟨u, hu, rfl⟩
      exact ⟨SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.1 hu, Sym2.mem_mk_left _ _⟩
  rw [h2, card_image_of_injective _ fun a b h => Sym2.congr_right.1 h,
    ← Set.ncard_eq_toFinset_card', h1]

/-! ## The least cost -/

variable {P : Finset (Sym2 V) → Prop}

lemma leastCost_le {M : Finset (Sym2 V)} (h : P M) {z : Sym2 V → ℝ} :
    leastCost P z ≤ ∑ e ∈ M, z e := by
  classical
  have hm : M ∈ ({M | P M} : Finset (Finset (Sym2 V))) := by simp [h]
  unfold leastCost
  rw [dite_eq_left ⟨M, hm⟩]
  exact inf'_le _ hm

lemma exists_leastCost (h : ∃ M, P M) (z : Sym2 V → ℝ) :
    ∃ M, P M ∧ leastCost P z = ∑ e ∈ M, z e := by
  classical
  obtain ⟨M, hM⟩ := h
  have hne : ({M | P M} : Finset (Finset (Sym2 V))).Nonempty := ⟨M, by simp [hM]⟩
  obtain ⟨M', hM', he⟩ := exists_mem_eq_inf' hne fun M => ∑ e ∈ M, z e
  refine ⟨M', (mem_filter.1 hM').2, ?_⟩
  unfold leastCost
  rw [dite_eq_left hne]; exact he

lemma measurable_leastCost : Measurable (leastCost P) := by
  classical
  unfold leastCost
  split_ifs with h
  · have h2 := Finset.inf'_induction (s := ({M | P M} : Finset (Finset (Sym2 V)))) h
      (fun M (z : Sym2 V → ℝ) => ∑ e ∈ M, z e) (p := fun g => Measurable g)
      (fun a ha b hb => ha.min hb)
      (fun M _ => Finset.measurable_sum _ fun e _ => measurable_pi_apply e)
    convert h2 using 1
    ext z
    rw [Finset.inf'_apply]
  · exact measurable_const

lemma leastCost_nonneg {z : Sym2 V → ℝ} (hz : ∀ e, 0 ≤ z e) : 0 ≤ leastCost P z := by
  classical
  unfold leastCost
  split_ifs with h
  · exact le_inf' _ _ fun M _ => sum_nonneg fun e _ => hz e
  · exact le_rfl

end

lemma factorCost_le_tourCost (hn : 2 ≤ n) (z : Sym2 (Cube n) → ℝ) :
    factorCost n z ≤ tourCost n z := by
  obtain ⟨M, hM, he⟩ := exists_leastCost (exists_tour_cube hn) z
  unfold tourCost
  rw [he]
  exact leastCost_le (IsTour.isTwoFactor hM)

/-! ## Costs -/

instance isProb_cubeCosts (n : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (cubeCosts n ρ) := by
  unfold cubeCosts; infer_instance

lemma cubeCosts_ae_nonneg {s : ℝ} {ρ : Measure ℝ} (hρ : IsCostLaw s ρ) (n : ℕ) :
    ∀ᵐ z ∂cubeCosts n ρ, ∀ e, 0 ≤ z e := by
  have := hρ.prob
  refine ae_all_iff.2 fun e => ?_
  exact (measurePreserving_eval (fun _ : Sym2 (Cube n) => ρ) e).quasiMeasurePreserving.ae
    hρ.ae_nonneg

end HyperTours
