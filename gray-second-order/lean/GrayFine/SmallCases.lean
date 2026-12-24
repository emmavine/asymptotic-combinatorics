module

public import GrayFine.Statement

/-!
# Small cases: `H 2 = 1` and `H 3 = 6`

These tests of the definition `Statement.H` use an exhaustive search, checked by the kernel with `decide`. They use nothing from
the proof.
-/

@[expose] public section

namespace GrayFine.Statement

open SimpleGraph Finset

section Enum

variable {V : Type*} [DecidableEq V] (nbrs : V → List V) (a : V)

/-- Edge lists of all paths of `k` steps from `v` to `a` whose new vertices avoid `seen`. -/
def cand : ℕ → V → List V → List (List (Sym2 V))
  | 0, v, _ => if v = a then [[]] else []
  | k + 1, v, seen => ((nbrs v).filter fun w => w ∉ seen).flatMap fun w =>
      (cand k w (w :: seen)).map (s(v, w) :: ·)

lemma edges_mem_cand {G : SimpleGraph V} (hn : ∀ v w, G.Adj v w → w ∈ nbrs v) {v : V}
    (p : G.Walk v a) (seen : List V) (h1 : p.support.tail.Nodup)
    (h2 : ∀ x ∈ p.support.tail, x ∉ seen) : p.edges ∈ cand nbrs a p.length v seen := by
  induction p generalizing seen with
  | nil => simp [cand]
  | @cons u w a h q ih =>
    rw [Walk.support_cons, List.tail_cons] at h1 h2
    have hw : w ∈ q.support := q.start_mem_support
    have hs : q.support = w :: q.support.tail := q.cons_tail_support.symm
    rw [hs, List.nodup_cons] at h1
    simp only [Walk.length_cons, cand, Walk.edges_cons, List.mem_flatMap, List.mem_filter,
      List.mem_map, decide_eq_true_eq]
    refine ⟨w, ⟨hn _ _ h, h2 w hw⟩, q.edges, ih (w :: seen) h1.2 (fun x hx => ?_), rfl⟩
    rw [List.mem_cons, not_or]
    exact ⟨fun e => h1.1 (e ▸ hx), h2 x (List.mem_of_mem_tail hx)⟩

/-- Upper bound: every Hamiltonian cycle is found by the search started at `a`. -/
lemma hamCycleEdgeSets_subset [Fintype V] {G : SimpleGraph V} (hn : ∀ v w, G.Adj v w → w ∈ nbrs v) :
    hamCycleEdgeSets G ⊆
      ↑((cand nbrs a (Fintype.card V) a []).map List.toFinset).toFinset := by
  rintro E ⟨b, p, hp, rfl⟩
  have hq := hp.rotate (hp.mem_support a)
  have hE : (p.rotate a (hp.mem_support a)).edges.toFinset = p.edges.toFinset := by
    ext e
    simpa using (p.rotate_edges a (hp.mem_support a)).mem_iff
  have h := edges_mem_cand nbrs a hn (p.rotate a (hp.mem_support a)) []
    hq.isCycle.support_nodup (by simp)
  rw [hq.length_eq] at h
  rw [mem_coe, List.mem_toFinset, ← hE]
  exact List.mem_map.2 ⟨_, h, rfl⟩

end Enum

def flipAt {n : ℕ} (i : Fin n) (v : Fin n → Bool) : Fin n → Bool := Function.update v i (!v i)

def cubeNbrs (n : ℕ) (v : Fin n → Bool) : List (Fin n → Bool) :=
  (List.finRange n).map fun i => flipAt i v

lemma cube_adj_flip {n : ℕ} (i : Fin n) (v : Fin n → Bool) : (cube n).Adj v (flipAt i v) := by
  show (univ.filter fun j => v j ≠ flipAt i v j).card = 1
  rw [card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases h : j = i
  · subst h; cases hv : v j <;> simp [flipAt, hv]
  · rw [mem_filter, mem_singleton]
    unfold flipAt
    rw [Function.update_of_ne h]
    exact iff_of_false (fun c => c.2 rfl) h

/-- The walk from `v` following the directions `d`. -/
def dirWalk {n : ℕ} : (d : List (Fin n)) → (v : Fin n → Bool) →
    (cube n).Walk v (d.foldl (fun x i => flipAt i x) v)
  | [], _ => .nil
  | i :: d, v => .cons (cube_adj_flip i v) (dirWalk d (flipAt i v))

lemma mem_of_dirWalk {n : ℕ} (d : List (Fin n)) (z : Fin n → Bool)
    (e : d.foldl (fun x i => flipAt i x) z = z)
    (h1 : (dirWalk d z).edges.Nodup) (h2 : d ≠ []) (h3 : (dirWalk d z).support.tail.Nodup)
    (h4 : (dirWalk d z).length = Fintype.card (Fin n → Bool)) :
    (dirWalk d z).edges.toFinset ∈ hamCycleEdgeSets (cube n) := by
  refine ⟨z, (dirWalk d z).copy rfl e, ?_, by rw [Walk.edges_copy]⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.2 ⟨?_, by rwa [Walk.length_copy]⟩
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_copy, Walk.support_copy]
  refine ⟨h1, fun hc => ?_, h3⟩
  have := congrArg Walk.length hc
  rw [Walk.length_copy, Walk.length_nil] at this
  cases d with
  | nil => exact h2 rfl
  | cons => simp [dirWalk] at this

lemma H_eq_of_words {n k : ℕ} (z : Fin n → Bool) (words : List (List (Fin n)))
    (hn : ∀ v w, (cube n).Adj v w → w ∈ cubeNbrs n v)
    (hw : ∀ d ∈ words, d.foldl (fun x i => flipAt i x) z = z ∧ (dirWalk d z).edges.Nodup ∧ d ≠ [] ∧
      (dirWalk d z).support.tail.Nodup ∧ (dirWalk d z).length = Fintype.card (Fin n → Bool))
    (hsearch : ((cand (cubeNbrs n) z (Fintype.card (Fin n → Bool)) z []).map List.toFinset).toFinset
      = (words.map fun d => (dirWalk d z).edges.toFinset).toFinset)
    (hcard : (words.map fun d => (dirWalk d z).edges.toFinset).toFinset.card = k) : H n = k := by
  have h : hamCycleEdgeSets (cube n) =
      ↑(words.map fun d => (dirWalk d z).edges.toFinset).toFinset := by
    refine Set.Subset.antisymm ?_ fun E hE => ?_
    · rw [← hsearch]
      exact hamCycleEdgeSets_subset (cubeNbrs n) z hn
    · rw [mem_coe, List.mem_toFinset, List.mem_map] at hE
      obtain ⟨d, hd, rfl⟩ := hE
      obtain ⟨a, b, c, e, f⟩ := hw d hd
      exact mem_of_dirWalk d z a b c e f
  rw [H, h, Set.ncard_coe_finset, hcard]

set_option maxRecDepth 100000 in
theorem H_two : H 2 = 1 :=
  H_eq_of_words (fun _ => false) [[0, 1, 0, 1]] (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem H_three : H 3 = 6 :=
  H_eq_of_words (fun _ => false)
    [[0, 1, 0, 2, 0, 1, 0, 2], [1, 0, 2, 0, 1, 0, 2, 0], [1, 0, 1, 2, 1, 0, 1, 2],
     [0, 1, 2, 1, 0, 1, 2, 1], [2, 0, 2, 1, 2, 0, 2, 1], [0, 2, 1, 2, 0, 2, 1, 2]]
    (by decide) (by decide) (by decide) (by decide)

end GrayFine.Statement
