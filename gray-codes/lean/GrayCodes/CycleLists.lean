module

public import Mathlib

@[expose] public section

/-!
# Cycles and paths represented by lists

A cycle is a list without repetition, read cyclically: the last vertex is joined to the first. Its edges are `cE l`. A path is a
list without repetition; its edges are `pE l`.
-/

namespace CycleLists

variable {W : Type*}

/-- Edges of a list read as a path. -/
def pE : List W → List (Sym2 W)
  | a :: b :: l => s(a, b) :: pE (b :: l)
  | _ => []

@[simp] lemma pE_nil : pE ([] : List W) = [] := rfl
@[simp] lemma pE_single (a : W) : pE [a] = [] := rfl
@[simp] lemma pE_cons_cons (a b : W) (l : List W) :
    pE (a :: b :: l) = s(a, b) :: pE (b :: l) := rfl

/-- Cut a list at a shared vertex. -/
lemma pE_append_cons (x : List W) (a : W) (y : List W) :
    pE (x ++ a :: y) = pE (x ++ [a]) ++ pE (a :: y) := by
  induction x with
  | nil => simp
  | cons c x ih =>
    cases x with
    | nil => simp
    | cons d x => simp only [List.cons_append, pE_cons_cons] at ih ⊢; rw [ih]

lemma pE_append_two (x : List W) (a b : W) (y : List W) :
    pE (x ++ a :: b :: y) = pE (x ++ [a]) ++ s(a, b) :: pE (b :: y) := by
  rw [pE_append_cons x a (b :: y)]
  simp

lemma pE_map {W' : Type*} (f : W → W') (l : List W) :
    pE (l.map f) = (pE l).map (Sym2.map f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp only [List.map_cons, pE_cons_cons] at ih ⊢; rw [ih]; simp

lemma pE_reverse (l : List W) : pE l.reverse = (pE l).reverse := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        pE_append_two, ← List.reverse_cons, ih]
      simp [Sym2.eq_swap]

lemma mem_of_mem_pE {l : List W} {e : Sym2 W} (he : e ∈ pE l) {v : W} (hv : v ∈ e) :
    v ∈ l := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    cases l with
    | nil => simp at he
    | cons b l =>
      simp only [pE_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih he)

/-- An edge of a path comes from two consecutive vertices. -/
lemma exists_split_of_mem_pE {l : List W} {a b : W} (h : s(a, b) ∈ pE l) :
    ∃ x y, l = x ++ a :: b :: y ∨ l = x ++ b :: a :: y := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    cases l with
    | nil => simp at h
    | cons d l =>
      simp only [pE_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨[], l, Or.inl rfl⟩
        · exact ⟨[], l, Or.inr rfl⟩
      · obtain ⟨x, y, hxy | hxy⟩ := ih h
        · exact ⟨c :: x, y, Or.inl (by rw [hxy]; rfl)⟩
        · exact ⟨c :: x, y, Or.inr (by rw [hxy]; rfl)⟩

lemma mem_pE_of_split (x y : List W) (a b : W) : s(a, b) ∈ pE (x ++ a :: b :: y) := by
  rw [pE_append_two]; simp

/-- Edges of a list read as a cycle: it is closed on its first vertex. -/
def cE (l : List W) : List (Sym2 W) := pE (l ++ l.take 1)

/-- A cycle of `G` with vertex set `S`. -/
structure IsCycOn (G : SimpleGraph W) (S : Set W) (l : List W) : Prop where
  nodup : l.Nodup
  mem : ∀ w, w ∈ l ↔ w ∈ S
  chain : (l ++ l.take 1).IsChain G.Adj
  len : 3 ≤ l.length

/-- A path of `G` with vertex set `S`. -/
structure IsPathOn (G : SimpleGraph W) (S : Set W) (l : List W) : Prop where
  nodup : l.Nodup
  mem : ∀ w, w ∈ l ↔ w ∈ S
  chain : l.IsChain G.Adj

/-- Edges of a cycle written in the form `b :: r ++ [a]`. -/
lemma cE_cons_append (b : W) (r : List W) (a : W) :
    cE (b :: (r ++ [a])) = pE (b :: (r ++ [a])) ++ [s(a, b)] := by
  unfold cE
  simp only [List.take_succ_cons, List.take_zero]
  have : b :: (r ++ [a]) ++ [b] = (b :: r) ++ a :: b :: [] := by simp
  rw [this, pE_append_two]
  simp

/-- Rotation of a cycle. -/
lemma cE_rotate (x y : List W) (hx : x ≠ []) (hy : y ≠ []) :
    (cE (x ++ y)).Perm (cE (y ++ x)) := by
  obtain ⟨a, x, rfl⟩ := List.exists_cons_of_ne_nil hx
  obtain ⟨b, y, rfl⟩ := List.exists_cons_of_ne_nil hy
  unfold cE
  rw [show (a :: x ++ b :: y) ++ List.take 1 (a :: x ++ b :: y) = (a :: x) ++ b :: (y ++ [a]) by simp,
    show (b :: y ++ a :: x) ++ List.take 1 (b :: y ++ a :: x) = (b :: y) ++ a :: (x ++ [b]) by simp,
    pE_append_cons (a :: x) b (y ++ [a]), pE_append_cons (b :: y) a (x ++ [b])]
  exact List.perm_append_comm

lemma IsCycOn.rotate {G : SimpleGraph W} {S : Set W} {x y : List W} (hx : x ≠ []) (hy : y ≠ [])
    (h : IsCycOn G S (x ++ y)) : IsCycOn G S (y ++ x) := by
  obtain ⟨a, x, rfl⟩ := List.exists_cons_of_ne_nil hx
  obtain ⟨b, y, rfl⟩ := List.exists_cons_of_ne_nil hy
  refine ⟨List.nodup_append_comm.mp h.nodup, fun w => ?_, ?_, ?_⟩
  · rw [← h.mem w]; simp only [List.mem_append]; exact or_comm
  · have hc := h.chain
    rw [show (a :: x ++ b :: y) ++ List.take 1 (a :: x ++ b :: y) = (a :: x) ++ b :: (y ++ [a]) by simp,
      List.isChain_split] at hc
    rw [show (b :: y ++ a :: x) ++ List.take 1 (b :: y ++ a :: x) = (b :: y) ++ a :: (x ++ [b]) by simp,
      List.isChain_split]
    exact ⟨by simpa using hc.2, by simpa using hc.1⟩
  · have := h.len; simp only [List.length_append, List.length_cons] at this ⊢; omega

/-- Every edge of a cycle can be brought to the closing position by a rotation, in one direction or the other. -/
lemma exists_rotation {G : SimpleGraph W} {S : Set W} {l : List W} {a b : W}
    (hl : IsCycOn G S l) (hab : s(a, b) ∈ cE l) :
    ∃ l₁ r, IsCycOn G S l₁ ∧ (∀ e, e ∈ cE l₁ ↔ e ∈ cE l) ∧
      (l₁ = b :: (r ++ [a]) ∨ l₁ = a :: (r ++ [b])) := by
  have hlen := hl.len
  obtain ⟨c, m, rfl⟩ : ∃ c m, l = c :: m := by
    cases l with
    | nil => simp at hlen
    | cons c m => exact ⟨c, m, rfl⟩
  obtain ⟨m', z, rfl⟩ : ∃ m' z, m = m' ++ [z] := by
    cases m using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton m' z => exact ⟨m', z, rfl⟩
  rw [cE_cons_append, List.mem_append, List.mem_singleton] at hab
  rcases hab with hab | hab
  · obtain ⟨x, y, hxy | hxy⟩ := exists_split_of_mem_pE hab
    · have h1 : c :: (m' ++ [z]) = (x ++ [a]) ++ (b :: y) := by rw [hxy]; simp
      refine ⟨(b :: y) ++ (x ++ [a]), y ++ x, ?_, ?_, Or.inl (by simp)⟩
      · exact IsCycOn.rotate (by simp) (by simp) (h1 ▸ hl)
      · intro e; rw [h1]; exact (cE_rotate _ _ (by simp) (by simp)).symm.mem_iff
    · have h1 : c :: (m' ++ [z]) = (x ++ [b]) ++ (a :: y) := by rw [hxy]; simp
      refine ⟨(a :: y) ++ (x ++ [b]), y ++ x, ?_, ?_, Or.inr (by simp)⟩
      · exact IsCycOn.rotate (by simp) (by simp) (h1 ▸ hl)
      · intro e; rw [h1]; exact (cE_rotate _ _ (by simp) (by simp)).symm.mem_iff
  · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, m', hl, fun e => Iff.rfl, Or.inl rfl⟩
    · exact ⟨_, m', hl, fun e => Iff.rfl, Or.inr rfl⟩

/-- Insertion of a path in place of the closing edge `a → b`. -/
lemma insert_wrap {G : SimpleGraph W} {S T : Set W} {b a p q : W} {r P : List W}
    (hl : IsCycOn G S (b :: (r ++ [a]))) (hP : IsPathOn G T P)
    (hp : P.head? = some p) (hq : P.getLast? = some q) (hdisj : Disjoint S T)
    (hap : G.Adj a p) (hqb : G.Adj q b) :
    IsCycOn G (S ∪ T) (b :: (r ++ [a]) ++ P) ∧
      (∀ e, e ∈ cE (b :: (r ++ [a]) ++ P) ↔
        e ∈ pE (b :: (r ++ [a])) ∨ e = s(a, p) ∨ e ∈ pE P ∨ e = s(q, b)) := by
  obtain ⟨P', rfl⟩ := List.head?_eq_some_iff.mp hp
  obtain ⟨P₀, hP₀⟩ := List.getLast?_eq_some_iff.mp hq
  have hsplit : (b :: (r ++ [a]) ++ p :: P') ++ List.take 1 (b :: (r ++ [a]) ++ p :: P') =
      (b :: r) ++ a :: (p :: P' ++ [b]) := by simp
  have hlast : p :: P' ++ [b] = P₀ ++ q :: [b] := by rw [hP₀]; simp
  constructor
  · refine ⟨?_, fun w => ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hl.nodup, hP.nodup, fun x hx y hy hxy => ?_⟩
      subst hxy
      exact Set.disjoint_left.mp hdisj ((hl.mem x).mp hx) ((hP.mem x).mp hy)
    · rw [List.mem_append, hl.mem, hP.mem]; rfl
    · rw [hsplit, List.isChain_split]
      have hc := hl.chain
      simp only [List.take_succ_cons, List.take_zero] at hc
      refine ⟨?_, ?_⟩
      · exact hc.left_of_append
      · rw [List.cons_append, List.isChain_cons_cons]
        refine ⟨hap, ?_⟩
        rw [← List.cons_append, List.isChain_append]
        refine ⟨hP.chain, by simp, ?_⟩
        intro x hx y hy
        rw [hq] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        exact hqb
    · have := hl.len; simp only [List.length_append, List.length_cons] at this ⊢; omega
  · intro e
    unfold cE
    rw [hsplit, pE_append_cons, List.mem_append]
    have h2 : pE (a :: (p :: P' ++ [b])) = s(a, p) :: pE (p :: P' ++ [b]) := by
      simp [pE_cons_cons]
    have h3 : pE (p :: P' ++ [b]) = pE (p :: P') ++ [s(q, b)] := by
      rw [hlast, pE_append_cons, hP₀]; simp
    rw [h2, h3]
    simp only [List.mem_cons, List.mem_append]
    have h4 : (b :: r ++ [a]) = b :: (r ++ [a]) := rfl
    rw [h4]
    tauto

lemma IsPathOn.reverse {G : SimpleGraph W} {T : Set W} {P : List W} (h : IsPathOn G T P) :
    IsPathOn G T P.reverse := by
  refine ⟨List.nodup_reverse.mpr h.nodup, fun w => by rw [List.mem_reverse, h.mem], ?_⟩
  rw [List.isChain_reverse]
  exact h.chain.imp fun x y hxy => hxy.symm

/-- **Insertion of a path into a cycle.** The edge `s(a, b)` of the cycle is replaced by the detour `a → p … q → b`. -/
theorem insert_path {G : SimpleGraph W} {S T : Set W} {l P : List W} {a b p q : W}
    (hl : IsCycOn G S l) (hab : s(a, b) ∈ cE l) (hP : IsPathOn G T P)
    (hp : P.head? = some p) (hq : P.getLast? = some q) (hdisj : Disjoint S T)
    (hap : G.Adj a p) (hqb : G.Adj q b) :
    ∃ l', IsCycOn G (S ∪ T) l' ∧
      (∀ e ∈ cE l', e ∈ cE l ∨ e = s(a, p) ∨ e = s(q, b) ∨ e ∈ pE P) ∧
      (∀ e ∈ cE l, e ≠ s(a, b) → e ∈ cE l') ∧
      (∀ e ∈ pE P, e ∈ cE l') := by
  obtain ⟨l₁, r, hl₁, hE, hform | hform⟩ := exists_rotation hl hab
  · subst hform
    have hcl := cE_cons_append b r a
    obtain ⟨hc, hEe⟩ := insert_wrap hl₁ hP hp hq hdisj hap hqb
    refine ⟨_, hc, fun e he => ?_, fun e he hne => ?_, fun e he => ?_⟩
    · rcases (hEe e).mp he with h | h | h | h
      · left; rw [← hE e, hcl]; exact List.mem_append_left _ h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    · rw [← hE e, hcl, List.mem_append, List.mem_singleton] at he
      rcases he with h | h
      · exact (hEe e).mpr (Or.inl h)
      · exact absurd h hne
    · exact (hEe e).mpr (Or.inr (Or.inr (Or.inl he)))
  · subst hform
    have hcl := cE_cons_append a r b
    have hp' : P.reverse.head? = some q := by rw [List.head?_reverse, hq]
    have hq' : P.reverse.getLast? = some p := by rw [List.getLast?_reverse, hp]
    obtain ⟨hc, hEe⟩ := insert_wrap hl₁ hP.reverse hp' hq' hdisj hqb.symm hap.symm
    refine ⟨_, hc, fun e he => ?_, fun e he hne => ?_, fun e he => ?_⟩
    · rcases (hEe e).mp he with h | h | h | h
      · left; rw [← hE e, hcl]; exact List.mem_append_left _ h
      · right; right; left; rw [h, Sym2.eq_swap]
      · rw [pE_reverse, List.mem_reverse] at h; exact Or.inr (Or.inr (Or.inr h))
      · right; left; rw [h, Sym2.eq_swap]
    · rw [← hE e, hcl, List.mem_append, List.mem_singleton] at he
      rcases he with h | h
      · exact (hEe e).mpr (Or.inl h)
      · exact absurd (h.trans Sym2.eq_swap) hne
    · refine (hEe e).mpr (Or.inr (Or.inr (Or.inl ?_)))
      rw [pE_reverse, List.mem_reverse]; exact he

end CycleLists
