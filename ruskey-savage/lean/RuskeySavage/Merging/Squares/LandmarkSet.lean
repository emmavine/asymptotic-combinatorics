module

public import RuskeySavage.Merging.Squares.Demands
public import RuskeySavage.Merging.Squares.AfterRemoval

@[expose] public section

/-!
# The landmarks: designated sides and paths

`SysOK` gathers what is known about the squares `Sq`, the demands (labels `stL`, `glL`) and the paths. `RS` is the
set of landmarks: the two designated sides of every square and all the steps of the paths. We prove that it has no
conflict, that its links go from one level to the next, and that the squares connect all the landmarks.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined

variable {n : ℕ} {ι κ Δ : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {Lk : Finset (Sym2 (Place n))}
  {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ}

/-- First piece of a demand. -/
def stP (Sq : κ → SkelSquare ι) (stL : Δ → κ × Bool) (i : Δ) : ι := tgt (Sq (stL i).1) (stL i).2

/-- Last piece of a demand. -/
def glP (Sq : κ → SkelSquare ι) (glL : Δ → κ × Bool) (i : Δ) : ι := src (Sq (glL i).1) (glL i).2

/-- Squares, demands and paths. -/
structure SysOK (Lk : Finset (Sym2 (Place n))) (inn out : ι → Place n) (lev : ι → ZMod k)
    (W : Sym2 (Place n) → ℝ) (Sq : κ → SkelSquare ι) (stL glL : Δ → κ × Bool) (path : Δ → List ι) :
    Prop where
  cand : ∀ j, IsCand Lk inn out lev (Sq j)
  disj : ∀ j j', j ≠ j' → Disjoint (Sq j).pieces (Sq j').pieces
  st_inj : Function.Injective stL
  gl_inj : Function.Injective glL
  conn : ∀ j j', Relation.EqvGen (fun u v => ∃ i, (stL i).1 = u ∧ (glL i).1 = v) j j'
  head : ∀ i, (path i).head? = some (stP Sq stL i)
  last : ∀ i, (path i).getLast? = some (glP Sq glL i)
  nodup : ∀ i, (path i).Nodup
  chain : ∀ i, (path i).IsChain fun x y => W s(out x, inn y) ≠ 0
  pdisj : ∀ i i', i ≠ i' → List.Disjoint (path i) (path i')
  inter : ∀ i, ∀ x ∈ path i, (∃ j, x ∈ (Sq j).pieces) → x = stP Sq stL i ∨ x = glP Sq glL i

/-- `(x, y)` is a step of the path `i`. -/
def IsStep (path : Δ → List ι) (i : Δ) (m : ℕ) (x y : ι) : Prop :=
  (path i)[m]? = some x ∧ (path i)[m + 1]? = some y

open Classical in
/-- The landmarks. -/
noncomputable def RS (Sq : κ → SkelSquare ι) (path : Δ → List ι) : Finset (ι × ι) :=
  univ.filter fun p => (∃ j b, p = (src (Sq j) b, tgt (Sq j) b)) ∨ ∃ i m, IsStep path i m p.1 p.2

variable {Sq : κ → SkelSquare ι} {stL glL : Δ → κ × Bool} {path : Δ → List ι}

lemma mem_RS {x y : ι} : (x, y) ∈ RS Sq path ↔
    (∃ j b, x = src (Sq j) b ∧ y = tgt (Sq j) b) ∨ ∃ i m, IsStep path i m x y := by
  classical
  unfold RS; rw [mem_filter]; simp [Prod.mk.injEq]

namespace SysOK

variable (h : SysOK Lk inn out lev W Sq stL glL path)
include h

lemma same_sq {j j' : κ} {x : ι} (h1 : x ∈ (Sq j).pieces) (h2 : x ∈ (Sq j').pieces) : j = j' := by
  by_contra hne
  exact Finset.disjoint_left.1 (h.disj j j' hne) h1 h2

lemma src_inj {j j' : κ} {b b' : Bool} (e : src (Sq j) b = src (Sq j') b') : j = j' ∧ b = b' := by
  have hj := h.same_sq (src_mem (Sq j) b) (e ▸ src_mem (Sq j') b')
  subst hj
  exact ⟨rfl, (four_ne (h.cand j).four).1 _ _ e⟩

lemma tgt_inj {j j' : κ} {b b' : Bool} (e : tgt (Sq j) b = tgt (Sq j') b') : j = j' ∧ b = b' := by
  have hj := h.same_sq (tgt_mem (Sq j) b) (e ▸ tgt_mem (Sq j') b')
  subst hj
  exact ⟨rfl, (four_ne (h.cand j).four).2.1 _ _ e⟩

lemma src_ne_tgt (j j' : κ) (b b' : Bool) : src (Sq j) b ≠ tgt (Sq j') b' := by
  intro e
  have hj := h.same_sq (src_mem (Sq j) b) (e ▸ tgt_mem (Sq j') b')
  subst hj
  exact (four_ne (h.cand j).four).2.2 _ _ e

lemma idx_inj {i : Δ} {m m' : ℕ} {x : ι} (h1 : (path i)[m]? = some x) (h2 : (path i)[m']? = some x) :
    m = m' := by
  obtain ⟨a1, b1⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨a2, b2⟩ := List.getElem?_eq_some_iff.1 h2
  exact (h.nodup i).getElem_inj_iff.1 (b1.trans b2.symm)

lemma mem_of_idx {i : Δ} {m : ℕ} {x : ι} (h1 : (path i)[m]? = some x) : x ∈ path i :=
  List.mem_of_getElem? h1

lemma st_idx (i : Δ) : (path i)[0]? = some (stP Sq stL i) := by
  rw [← List.head?_eq_getElem?]; exact h.head i

lemma gl_idx (i : Δ) : (path i)[(path i).length - 1]? = some (glP Sq glL i) := by
  rw [← List.getLast?_eq_getElem?]; exact h.last i

/-- The pieces of a path that belong to squares: the first one is a target, the last one a source. -/
lemma src_on_path {i : Δ} {m : ℕ} {j : κ} {b : Bool} (h1 : (path i)[m]? = some (src (Sq j) b)) :
    (path i).length = m + 1 ∧ glP Sq glL i = src (Sq j) b := by
  rcases h.inter i _ (h.mem_of_idx h1) ⟨j, src_mem _ _⟩ with e | e
  · exact absurd e (h.src_ne_tgt _ _ _ _)
  · have h2 := h.gl_idx i
    rw [← e] at h2
    have h3 := h.idx_inj h1 h2
    obtain ⟨a1, -⟩ := List.getElem?_eq_some_iff.1 h1
    exact ⟨by omega, e.symm⟩

lemma tgt_on_path {i : Δ} {m : ℕ} {j : κ} {b : Bool} (h1 : (path i)[m]? = some (tgt (Sq j) b)) :
    m = 0 ∧ stP Sq stL i = tgt (Sq j) b := by
  rcases h.inter i _ (h.mem_of_idx h1) ⟨j, tgt_mem _ _⟩ with e | e
  · have h2 := h.st_idx i
    rw [← e] at h2
    exact ⟨h.idx_inj h1 h2, e.symm⟩
  · exact absurd e.symm (h.src_ne_tgt _ _ _ _)

/-- No conflict between the exits. -/
theorem R_fun (x y y' : ι) (h1 : (x, y) ∈ RS Sq path) (h2 : (x, y') ∈ RS Sq path) : y = y' := by
  rcases mem_RS.1 h1 with ⟨j, b, rfl, rfl⟩ | ⟨i, m, h3, h4⟩ <;>
    rcases mem_RS.1 h2 with ⟨j', b', h5, rfl⟩ | ⟨i', m', h5, h6⟩
  · obtain ⟨rfl, rfl⟩ := h.src_inj h5; rfl
  · have := (h.src_on_path h5).1
    obtain ⟨a1, -⟩ := List.getElem?_eq_some_iff.1 h6
    omega
  · rw [h5] at h3
    have := (h.src_on_path h3).1
    obtain ⟨a1, -⟩ := List.getElem?_eq_some_iff.1 h4
    omega
  · have hi : i = i' := by
      by_contra hne
      exact h.pdisj i i' hne (h.mem_of_idx h3) (h.mem_of_idx h5)
    subst hi
    have hm := h.idx_inj h3 h5
    subst hm
    exact Option.some.inj (h4.symm.trans h6)

/-- No conflict between the entries. -/
theorem R_inj (x x' y : ι) (h1 : (x, y) ∈ RS Sq path) (h2 : (x', y) ∈ RS Sq path) : x = x' := by
  rcases mem_RS.1 h1 with ⟨j, b, rfl, rfl⟩ | ⟨i, m, h3, h4⟩ <;>
    rcases mem_RS.1 h2 with ⟨j', b', rfl, h5⟩ | ⟨i', m', h5, h6⟩
  · obtain ⟨rfl, rfl⟩ := h.tgt_inj h5; rfl
  · have := (h.tgt_on_path h6).1; omega
  · rw [h5] at h4
    have := (h.tgt_on_path h4).1; omega
  · have hi : i = i' := by
      by_contra hne
      exact h.pdisj i i' hne (h.mem_of_idx h4) (h.mem_of_idx h6)
    subst hi
    have hm := h.idx_inj h4 h6
    have hm' : m = m' := by omega
    subst hm'
    exact Option.some.inj (h3.symm.trans h5)

lemma step_ne {i : Δ} {m : ℕ} {x y : ι} (h1 : IsStep path i m x y) : W s(out x, inn y) ≠ 0 := by
  obtain ⟨h2, h3⟩ := h1
  obtain ⟨a1, b1⟩ := List.getElem?_eq_some_iff.1 h2
  obtain ⟨a2, b2⟩ := List.getElem?_eq_some_iff.1 h3
  have := List.isChain_iff_getElem.1 (h.chain i) m a2
  rw [b1, b2] at this
  exact this

/-- The landmarks are allowed links from one level to the next. -/
theorem R_link (hW : ∀ x y, W s(out x, inn y) ≠ 0 → s(out x, inn y) ∈ Lk ∧ lev y = lev x + 1)
    (x y : ι) (h1 : (x, y) ∈ RS Sq path) : s(out x, inn y) ∈ Lk ∧ lev y = lev x + 1 := by
  rcases mem_RS.1 h1 with ⟨j, b, rfl, rfl⟩ | ⟨i, m, h3⟩
  · have hc := h.cand j
    cases b
    · exact ⟨hc.side₁, hc.lev_t₁⟩
    · refine ⟨hc.side₂, ?_⟩
      show lev (Sq j).t₂ = lev (Sq j).s₂ + 1
      rw [hc.lev_t₂, hc.lev_s]
  · exact hW x y (h.step_ne h3)

/-- Levels along a path. -/
lemma lev_path (hW : ∀ x y, W s(out x, inn y) ≠ 0 → s(out x, inn y) ∈ Lk ∧ lev y = lev x + 1) (i : Δ) :
    ∀ (m : ℕ) (x : ι), (path i)[m]? = some x → lev x = lev (stP Sq stL i) + m := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [h.st_idx i] at hx
    rw [← Option.some.inj hx]; simp
  | succ m ih =>
    intro y hy
    obtain ⟨a1, -⟩ := List.getElem?_eq_some_iff.1 hy
    have hx : (path i)[m]? = some ((path i)[m]'(by omega)) := List.getElem?_eq_getElem _
    rw [(hW _ y (h.step_ne ⟨hx, hy⟩)).2, ih _ hx]
    push_cast; ring

/-- **The squares connect all the landmarks.** -/
theorem connected (x y : ι) (hx : ExitSet (RS Sq path) x) (hy : ExitSet (RS Sq path) y) :
    Relation.EqvGen (fun u v => (u, v) ∈ RS Sq path ∨ ∃ j, u = (Sq j).s₁ ∧ v = (Sq j).s₂) x y := by
  let r : ι → ι → Prop := fun u v => (u, v) ∈ RS Sq path ∨ ∃ j, u = (Sq j).s₁ ∧ v = (Sq j).s₂
  have hr : ∀ {u v}, r u v → Relation.EqvGen r u v := fun h => Relation.EqvGen.rel _ _ h
  have tr : ∀ {u v w}, Relation.EqvGen r u v → Relation.EqvGen r v w → Relation.EqvGen r u w :=
    fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2
  have sy : ∀ {u v}, Relation.EqvGen r u v → Relation.EqvGen r v u := fun h =>
    Relation.EqvGen.symm _ _ h
  -- inside a square
  have hs : ∀ j b, Relation.EqvGen r (Sq j).s₁ (src (Sq j) b) := by
    intro j b
    cases b
    · exact Relation.EqvGen.refl _
    · exact hr (Or.inr ⟨j, rfl, rfl⟩)
  have ht : ∀ j b, Relation.EqvGen r (Sq j).s₁ (tgt (Sq j) b) := fun j b =>
    tr (hs j b) (hr (Or.inl (mem_RS.2 (Or.inl ⟨j, b, rfl, rfl⟩))))
  -- along a path
  have hp : ∀ (i : Δ) (m : ℕ) (x : ι), (path i)[m]? = some x → Relation.EqvGen r (stP Sq stL i) x := by
    intro i m
    induction m with
    | zero =>
      intro x hx
      rw [h.st_idx i] at hx
      rw [Option.some.inj hx]; exact Relation.EqvGen.refl _
    | succ m ih =>
      intro y hy
      obtain ⟨a1, -⟩ := List.getElem?_eq_some_iff.1 hy
      have hx : (path i)[m]? = some ((path i)[m]'(by omega)) := List.getElem?_eq_getElem _
      exact tr (ih _ hx) (hr (Or.inl (mem_RS.2 (Or.inr ⟨i, m, hx, hy⟩))))
  -- between the squares
  have hsq : ∀ j j', Relation.EqvGen r (Sq j).s₁ (Sq j').s₁ := by
    intro j j'
    induction h.conn j j' with
    | rel j j' e =>
      obtain ⟨i, rfl, rfl⟩ := e
      exact tr (tr (ht _ _) (hp i _ _ (h.gl_idx i))) (sy (hs _ _))
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact sy ih
    | trans _ _ _ _ _ ih1 ih2 => exact tr ih1 ih2
  have hone : ∀ x, ExitSet (RS Sq path) x → ∃ j, Relation.EqvGen r (Sq j).s₁ x := by
    rintro x ⟨y, hxy⟩
    rcases mem_RS.1 hxy with ⟨j, b, rfl, rfl⟩ | ⟨i, m, h3, -⟩
    · exact ⟨j, hs j b⟩
    · exact ⟨(stL i).1, tr (ht _ _) (hp i m x h3)⟩
  obtain ⟨j, hj⟩ := hone x hx
  obtain ⟨j', hj'⟩ := hone y hy
  exact tr (tr (sy hj) (hsq j j')) hj'

/-- The conditions of `SkeletonOK`. -/
theorem skeletonOK : SkeletonOK Lk inn out (RS Sq path) Sq where
  side₁ := fun j => mem_RS.2 (Or.inl ⟨j, false, rfl, rfl⟩)
  side₂ := fun j => mem_RS.2 (Or.inl ⟨j, true, rfl, rfl⟩)
  outs := fun j => (h.cand j).outs
  inns := fun j => (h.cand j).inns
  disjoint := fun j j' hne => by
    refine ⟨fun e => hne ?_, fun e => hne ?_, fun e => hne ?_, fun e => hne ?_⟩
    · exact (h.src_inj (b := false) (b' := false) e).1
    · exact (h.src_inj (b := false) (b' := true) e).1
    · exact (h.src_inj (b := true) (b' := false) e).1
    · exact (h.src_inj (b := true) (b' := true) e).1
  connected := h.connected

/-- A source whose square receives no demand at this source has a free entry. -/
lemma src_free {j : κ} {b : Bool} (hj : ∀ i, glL i ≠ (j, b)) : ¬ EntrySet (RS Sq path) (src (Sq j) b) := by
  rintro ⟨x, hx⟩
  rcases mem_RS.1 hx with ⟨j', b', -, e⟩ | ⟨i, m, -, h4⟩
  · exact h.src_ne_tgt _ _ _ _ e
  · have e := (h.src_on_path h4).2
    obtain ⟨h1, h2⟩ := h.src_inj e
    exact hj i (Prod.ext h1 h2)

/-- A target whose square sends no demand from this target has a free exit. -/
lemma tgt_free {j : κ} {b : Bool} (hj : ∀ i, stL i ≠ (j, b)) : ¬ ExitSet (RS Sq path) (tgt (Sq j) b) := by
  rintro ⟨y, hy⟩
  rcases mem_RS.1 hy with ⟨j', b', e, -⟩ | ⟨i, m, h3, -⟩
  · exact h.src_ne_tgt _ _ _ _ e.symm
  · have e := (h.tgt_on_path h3).2
    obtain ⟨h1, h2⟩ := h.tgt_inj e
    exact hj i (Prod.ext h1 h2)

end SysOK

end Combined.Skel
