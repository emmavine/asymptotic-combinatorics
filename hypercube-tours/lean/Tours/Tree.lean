module

public import Tours.Certificate
public import Tours.Sampling

/-!
# The tree, its map onto a regular graph, and the coupling

Adapted from the formalization in the folder `random-assignment` of the repository
(bipartite graphs, exponential costs) to all simple regular graphs and all laws. The tree has two roots joined by an edge; every vertex has
`q = d - 1` further neighbours, down to depth `R`. Reading the costs of the graph along the
map, and a fresh cost whenever an edge has already been read, gives i.i.d. costs on the tree.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Tours

variable {q R : ℕ}

abbrev Word (q R : ℕ) := {l : List (Fin q) // l.length ≤ R}

noncomputable instance : Fintype (Word q R) := (List.finite_length_le (Fin q) R).fintype

/-- A vertex of the tree: the side of the root it hangs from, and the path to it
(last step first). -/
abbrev Node (q R : ℕ) := Bool × Word q R

def root0 : Node q R := (false, ⟨[], Nat.zero_le _⟩)
def root1 : Node q R := (true, ⟨[], Nat.zero_le _⟩)

/-- `y` is a child of `x`. -/
def IsChild (y x : Node q R) : Prop := y.1 = x.1 ∧ ∃ c, y.2.1 = c :: x.2.1

/-- Open: the (rescaled) cost is at most `lam`. -/
def IsOpenC (lam c : ℝ) : Prop := c ≤ lam

noncomputable instance (lam c : ℝ) : Decidable (IsOpenC lam c) := inferInstanceAs (Decidable (_ ≤ _))

/-! ## Reachability -/

/-- The vertices carrying the costs of the path from the roots to `x`. -/
noncomputable def path (x : Node q R) : Finset (Node q R) := by
  classical
  exact {y | y = root0 ∨ (y.1 = x.1 ∧ y.2.1 ≠ [] ∧ y.2.1 <:+ x.2.1)}

lemma mem_path {x y : Node q R} :
    y ∈ path x ↔ y = root0 ∨ (y.1 = x.1 ∧ y.2.1 ≠ [] ∧ y.2.1 <:+ x.2.1) := by
  classical
  unfold path
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

def Reach (lam : ℝ) (a : Node q R → ℝ) (x : Node q R) : Prop :=
  ∀ y ∈ path x, IsOpenC lam (a y)

lemma reach_nil {lam : ℝ} {a : Node q R → ℝ} {x : Node q R} (hx : x.2.1 = []) :
    Reach lam a x ↔ IsOpenC lam (a root0) := by
  constructor
  · intro h; exact h _ (mem_path.2 (Or.inl rfl))
  · intro h y hy
    rcases mem_path.1 hy with rfl | ⟨_, h2, h3⟩
    · exact h
    · rw [hx, List.suffix_nil] at h3
      exact absurd h3 h2

lemma reach_child {lam : ℝ} {a : Node q R → ℝ} {x y : Node q R} (h : IsChild y x) :
    Reach lam a y ↔ Reach lam a x ∧ IsOpenC lam (a y) := by
  obtain ⟨h1, c, h2⟩ := h
  have hy : y.2.1 ≠ [] := by rw [h2]; exact List.cons_ne_nil _ _
  constructor
  · intro h
    refine ⟨fun z hz => h z (mem_path.2 ?_), h y (mem_path.2 (Or.inr ⟨rfl, hy, List.suffix_rfl⟩))⟩
    rcases mem_path.1 hz with rfl | ⟨z1, z2, z3⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z1.trans h1.symm, z2, h2 ▸ z3.trans (List.suffix_cons _ _)⟩
  · rintro ⟨h, ho⟩ z hz
    rcases mem_path.1 hz with rfl | ⟨z1, z2, z3⟩
    · exact h _ (mem_path.2 (Or.inl rfl))
    rw [h2] at z3
    rcases List.suffix_cons_iff.1 z3 with hz3 | hz3
    · have : z = y := Prod.ext z1 (Subtype.ext (hz3.trans h2.symm))
      rw [this]; exact ho
    · exact h _ (mem_path.2 (Or.inr ⟨z1.trans h1, z2, hz3⟩))

/-! ## The map to the graph -/

variable {V : Type*} [Fintype V] [DecidableEq V] (E : SimpleGraph V) [DecidableRel E.Adj]
  (e : V × V)

/-- The neighbours of a vertex. -/
abbrev nbrs (E : SimpleGraph V) [DecidableRel E.Adj] (v : V) : Finset V := E.neighborFinset v

/-- The `c`-th neighbour of `x.1` other than `x.2`. -/
noncomputable def chV (q : ℕ) (x : V × V) (c : Fin q) : V :=
  if h : ((nbrs E x.1).erase x.2).card = q then
    (((nbrs E x.1).erase x.2).equivFinOfCardEq h).symm c
  else x.1

def rootV (s : Bool) : V := if s then e.2 else e.1

/-- The current vertex and its parent after following a path from the root `s`. -/
noncomputable def walk (q : ℕ) (s : Bool) : List (Fin q) → V × V
  | [] => (rootV e s, rootV e (!s))
  | c :: l => (chV E q (walk q s l) c, (walk q s l).1)

noncomputable def cur (x : Node q R) : V := (walk E e q x.1 x.2.1).1
noncomputable def par (x : Node q R) : V := (walk E e q x.1 x.2.1).2

/-- The edge read by the node `x`. -/
noncomputable def fE (x : Node q R) : Sym2 V := s(cur E e x, par E e x)

lemma mem_nbrs_symm (u v : V) : u ∈ nbrs E v ↔ v ∈ nbrs E u := by
  simp only [SimpleGraph.mem_neighborFinset]; exact E.adj_comm _ _

variable {E e} {d : ℕ} (hd : 0 < d) (hE : E.IsRegularOfDegree d) (he : E.Adj e.1 e.2)
  (hq : q = d - 1)

include hd hE hq in
lemma card_erase_nbrs {v p : V} (h : p ∈ nbrs E v) : ((nbrs E v).erase p).card = q := by
  rw [card_erase_of_mem h, SimpleGraph.card_neighborFinset_eq_degree, hE v, hq]

include hd hE hq in
lemma chV_mem {x : V × V} (h : x.2 ∈ nbrs E x.1) (c : Fin q) :
    chV E q x c ∈ (nbrs E x.1).erase x.2 := by
  unfold chV
  rw [dif_pos (card_erase_nbrs hd hE hq h)]
  exact coe_mem _

include hd hE hq in
lemma chV_injective {x : V × V} (h : x.2 ∈ nbrs E x.1) :
    Function.Injective (chV E q x) := by
  intro a b hab
  unfold chV at hab
  rw [dif_pos (card_erase_nbrs hd hE hq h), dif_pos (card_erase_nbrs hd hE hq h)] at hab
  exact (((nbrs E x.1).erase x.2).equivFinOfCardEq
    (card_erase_nbrs hd hE hq h)).symm.injective (Subtype.ext hab)

include hd hE hq in
lemma chV_surj {x : V × V} (h : x.2 ∈ nbrs E x.1) {u : V}
    (hu : u ∈ (nbrs E x.1).erase x.2) : ∃ c : Fin q, chV E q x c = u := by
  refine ⟨((nbrs E x.1).erase x.2).equivFinOfCardEq (card_erase_nbrs hd hE hq h) ⟨u, hu⟩, ?_⟩
  unfold chV
  rw [dif_pos (card_erase_nbrs hd hE hq h), Equiv.symm_apply_apply]

include he in
lemma root_adj (s : Bool) : rootV e (!s) ∈ nbrs E (rootV e s) := by
  cases s
  · exact (E.mem_neighborFinset _ _).2 he
  · exact (E.mem_neighborFinset _ _).2 he.symm

include hd hE he hq in
lemma walk_adj (s : Bool) (l : List (Fin q)) : (walk E e q s l).2 ∈ nbrs E (walk E e q s l).1 := by
  induction l with
  | nil => exact root_adj he s
  | cons c l ih =>
    change (walk E e q s l).1 ∈ nbrs E (chV E q (walk E e q s l) c)
    exact (mem_nbrs_symm E _ _).1 (mem_of_mem_erase (chV_mem hd hE hq ih c))

include hd hE he hq in
lemma par_mem (x : Node q R) : par E e x ∈ nbrs E (cur E e x) := walk_adj hd hE he hq _ _

lemma par_child {x y : Node q R} (h : IsChild y x) : par E e y = cur E e x := by
  obtain ⟨h1, c, h2⟩ := h
  unfold par cur
  rw [h1, h2]
  rfl

include hd hE he hq in
lemma cur_child {x y : Node q R} (h : IsChild y x) :
    cur E e y ∈ (nbrs E (cur E e x)).erase (par E e x) := by
  obtain ⟨h1, c, h2⟩ := h
  unfold par cur
  rw [h1, h2]
  exact chV_mem hd hE hq (walk_adj hd hE he hq _ _) c

include hd hE he hq in
lemma child_inj {x y y' : Node q R} (h : IsChild y x) (h' : IsChild y' x)
    (hc : cur E e y = cur E e y') : y = y' := by
  obtain ⟨h1, c, h2⟩ := h
  obtain ⟨h1', c', h2'⟩ := h'
  unfold cur at hc
  rw [h1, h2, h1', h2'] at hc
  have := chV_injective hd hE hq (walk_adj (e := e) hd hE he hq x.1 x.2.1) hc
  exact Prod.ext (h1.trans h1'.symm) (Subtype.ext (by rw [h2, h2', this]))

/-! ## The parent of a node -/

def parentN (x : Node q R) : Node q R :=
  match h : x.2.1 with
  | [] => (!x.1, ⟨[], Nat.zero_le _⟩)
  | c :: l => (x.1, ⟨l, Nat.le_of_succ_le
      (show (c :: l).length ≤ R from h ▸ x.2.2)⟩)

lemma parentN_nil {x : Node q R} (h : x.2.1 = []) :
    parentN x = (!x.1, ⟨[], Nat.zero_le _⟩) := by
  unfold parentN
  split
  · rfl
  · rename_i c l h'
    rw [h] at h'
    exact absurd h' (List.cons_ne_nil _ _).symm

lemma isChild_parentN {x : Node q R} (h : x.2.1 ≠ []) : IsChild x (parentN x) := by
  unfold parentN
  split
  · rename_i h'
    exact absurd h' h
  · rename_i c l h'
    exact ⟨rfl, c, h'⟩

lemma cur_parentN (x : Node q R) : cur E e (parentN x) = par E e x := by
  by_cases h : x.2.1 = []
  · rw [parentN_nil h]
    unfold cur par
    rw [h]
    simp [walk]
  · exact (par_child (isChild_parentN h)).symm

def ParReach (lam : ℝ) (a : Node q R → ℝ) (x : Node q R) : Prop :=
  x.2.1 ≠ [] → Reach lam a (parentN x)

lemma reach_parentN {lam : ℝ} {a : Node q R → ℝ} {x : Node q R}
    (hroot : IsOpenC lam (a root0)) (h : ParReach lam a x) : Reach lam a (parentN x) := by
  by_cases hx : x.2.1 = []
  · rw [parentN_nil hx, reach_nil rfl]; exact hroot
  · exact h hx

/-! ## Collisions -/

/-- Two reached nodes of the tree lie over the same vertex of the graph. -/
def Coll (E : SimpleGraph V) [DecidableRel E.Adj] (e : V × V) (lam : ℝ)
    (a : Node q R → ℝ) : Prop :=
  ∃ x y : Node q R, x ≠ y ∧ Reach lam a x ∧ Reach lam a y ∧ cur E e x = cur E e y

include hd hE he hq in
/-- If two nodes read the same edge and one of them is reached, there is a collision. -/
lemma coll_of_same_edge {lam : ℝ} {a : Node q R → ℝ} (hroot : IsOpenC lam (a root0))
    {x y : Node q R} (hxy : x ≠ y) (hx1 : x ≠ root1) (hy1 : y ≠ root1)
    (hx : ParReach lam a x) (hy : ParReach lam a y) (hf : fE E e x = fE E e y)
    (hopen : Reach lam a x ∨ Reach lam a y) : Coll E e lam a := by
  have hPx := reach_parentN hroot hx
  have hPy := reach_parentN hroot hy
  -- a node which is not a child of its parent is a root
  have nil_eq : ∀ z : Node q R, z ≠ root1 → z.2.1 = [] → z = root0 := by
    intro z hz1 hz
    obtain ⟨s, l, hl⟩ := z
    subst hz
    cases s
    · rfl
    · exact absurd rfl hz1
  have not_back : ∀ z : Node q R, z.2.1 ≠ [] → cur E e z ≠ par E e (parentN z) := by
    intro z hz
    exact ne_of_mem_erase (cur_child hd hE he hq (isChild_parentN hz))
  rcases Sym2.eq_iff.1 hf with ⟨hcur, hpar⟩ | ⟨hcur, hpar⟩
  · by_cases hP : parentN x = parentN y
    swap
    · exact ⟨_, _, hP, hPx, hPy, by rw [cur_parentN, cur_parentN, hpar]⟩
    exfalso
    by_cases hxl : x.2.1 = []
    · have hx0 := nil_eq x hx1 hxl
      have hyl : y.2.1 ≠ [] := fun h => hxy (hx0.trans (nil_eq y hy1 h).symm)
      have h1 := cur_child hd hE he hq (hP ▸ isChild_parentN hyl : IsChild y (parentN x))
      refine ne_of_mem_erase h1 ?_
      rw [← hcur, hx0, parentN_nil rfl]
      rfl
    by_cases hyl : y.2.1 = []
    · have hy0 := nil_eq y hy1 hyl
      have h1 := cur_child hd hE he hq (hP.symm ▸ isChild_parentN hxl : IsChild x (parentN y))
      refine ne_of_mem_erase h1 ?_
      rw [hcur, hy0, parentN_nil rfl]
      rfl
    exact hxy (child_inj hd hE he hq (isChild_parentN hxl) (hP ▸ isChild_parentN hyl) hcur)
  · -- the two nodes read the edge in opposite directions
    have key : ∀ x y : Node q R, x ≠ root1 → y ≠ root1 → x ≠ y → Reach lam a y →
        Reach lam a (parentN x) → cur E e x = par E e y → par E e x = cur E e y →
        Coll E e lam a := by
      intro x y hx1 hy1 hxy hry hPx hcur hpar
      by_cases hP : y = parentN x
      swap
      · exact ⟨_, _, hP, hry, hPx, by rw [cur_parentN, hpar]⟩
      exfalso
      by_cases hxl : x.2.1 = []
      · refine hy1 ?_
        rw [hP, parentN_nil hxl, nil_eq x hx1 hxl]
        rfl
      exact not_back x hxl (hP ▸ hcur)
    rcases hopen with h | h
    · exact key y x hy1 hx1 hxy.symm h hPy hpar.symm hcur.symm
    · exact key x y hx1 hy1 hxy h hPx hcur hpar

/-! ## Reading the costs -/

/-- Nodes which may read an edge of the graph. -/
def IsQ (lam : ℝ) (a : Node q R → ℝ) (x : Node q R) : Prop :=
  x ≠ root1 ∧ ParReach lam a x

noncomputable def enum (q R : ℕ) : Fin (Fintype.card (Node q R)) ≃ Node q R :=
  (Tuple.sort fun k => ((Fintype.equivFin (Node q R)).symm k).2.1.length).trans
    (Fintype.equivFin (Node q R)).symm

lemma enum_mono : Monotone fun k => (enum q R k).2.1.length :=
  Tuple.monotone_sort fun k => ((Fintype.equivFin (Node q R)).symm k).2.1.length

lemma enum_symm_lt {x y : Node q R} (h : x.2.1.length < y.2.1.length) :
    (enum q R).symm x < (enum q R).symm y := by
  by_contra hc
  have := enum_mono (q := q) (R := R) (not_lt.1 hc)
  simp only [Equiv.apply_symm_apply] at this
  omega

lemma path_length {x y : Node q R} (h : y ∈ path x) : y.2.1.length ≤ x.2.1.length := by
  rcases mem_path.1 h with rfl | ⟨_, _, h3⟩
  · exact Nat.zero_le _
  · exact h3.length_le

lemma parentN_length {x : Node q R} (h : x.2.1 ≠ []) :
    (parentN x).2.1.length < x.2.1.length := by
  obtain ⟨_, c, h2⟩ := isChild_parentN h
  have := congrArg List.length h2
  simp only [List.length_cons] at this
  omega

/-- `IsQ` only depends on the costs of shorter nodes. -/
lemma isQ_congr {lam : ℝ} {a a' : Node q R → ℝ} {x : Node q R}
    (h : ∀ y : Node q R, y.2.1.length < x.2.1.length → a y = a' y) :
    IsQ lam a x ↔ IsQ lam a' x := by
  unfold IsQ ParReach
  refine and_congr_right fun _ => ?_
  refine forall_congr' fun hx => ?_
  unfold Reach
  refine forall₂_congr fun y hy => ?_
  rw [h y (lt_of_le_of_lt (path_length hy) (parentN_length hx))]

open Classical in
/-- The coordinate read by the `k`-th node. -/
noncomputable def selF (E : SimpleGraph V) [DecidableRel E.Adj] (e : V × V) (lam : ℝ)
    (k : Fin (Fintype.card (Node q R))) (b : Fin (Fintype.card (Node q R)) → ℝ) :
    (Sym2 V) ⊕ Node q R :=
  if IsQ lam (b ∘ (enum q R).symm) (enum q R k) ∧
      ∀ j < k, IsQ lam (b ∘ (enum q R).symm) (enum q R j) →
        fE E e (enum q R j) ≠ fE E e (enum q R k)
  then .inl (fE E e (enum q R k)) else .inr (enum q R k)

noncomputable def selection (E : SimpleGraph V) [DecidableRel E.Adj] (e : V × V) (lam : ℝ) :
    Selection ((Sym2 V) ⊕ Node q R) ℝ (Fintype.card (Node q R)) where
  sel := selF E e lam
  causal := by
    intro k a a' h
    have hQ : ∀ j ≤ k, IsQ lam (a ∘ (enum q R).symm) (enum q R j)
        ↔ IsQ lam (a' ∘ (enum q R).symm) (enum q R j) := by
      intro j hj
      refine isQ_congr fun y hy => h _ (lt_of_lt_of_le ?_ hj)
      have := enum_symm_lt hy
      rwa [Equiv.symm_apply_apply] at this
    have : (IsQ lam (a ∘ (enum q R).symm) (enum q R k) ∧
          ∀ j < k, IsQ lam (a ∘ (enum q R).symm) (enum q R j) →
            fE E e (enum q R j) ≠ fE E e (enum q R k))
        ↔ (IsQ lam (a' ∘ (enum q R).symm) (enum q R k) ∧
          ∀ j < k, IsQ lam (a' ∘ (enum q R).symm) (enum q R j) →
            fE E e (enum q R j) ≠ fE E e (enum q R k)) := by
      refine and_congr (hQ k le_rfl) (forall₂_congr fun j hj => ?_)
      rw [hQ j hj.le]
    unfold selF
    classical
    exact if_congr this rfl rfl
  inj := by
    intro a i j h
    have main : ∀ i j, i < j → selF E e lam i a ≠ selF E e lam j a := by
      intro i j hij h
      unfold selF at h
      split_ifs at h with h1 h2 h2
      · exact h2.2 i hij h1.1 (Sum.inl.inj h)
      · exact hij.ne ((enum q R).injective (Sum.inr.inj h))
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (main i j h')
    · exact h'
    · exact absurd h.symm (main j i h')
  meas := by
    classical
    intro k i
    -- the choice only depends on which costs are open
    set pat : (Fin (Fintype.card (Node q R)) → ℝ) → Finset (Fin (Fintype.card (Node q R))) :=
      fun b => {j | IsOpenC lam (b j)} with hpat
    have hm : ∀ b c : Fin (Fintype.card (Node q R)) → ℝ, pat b = pat c →
        selF E e lam k b = selF E e lam k c := by
      intro b c h
      have hopen : ∀ y : Node q R, IsOpenC lam ((b ∘ (enum q R).symm) y)
          ↔ IsOpenC lam ((c ∘ (enum q R).symm) y) := by
        intro y
        have h2 := congrArg (fun s => (enum q R).symm y ∈ s) h
        simp only [hpat, mem_filter, mem_univ, true_and] at h2
        exact iff_of_eq h2
      have hQ : ∀ x, IsQ lam (b ∘ (enum q R).symm) x ↔ IsQ lam (c ∘ (enum q R).symm) x := by
        intro x
        unfold IsQ ParReach Reach
        exact and_congr_right fun _ => forall_congr' fun _ => forall₂_congr fun y _ => hopen y
      have hcond : (IsQ lam (b ∘ (enum q R).symm) (enum q R k) ∧
            ∀ j < k, IsQ lam (b ∘ (enum q R).symm) (enum q R j) →
              fE E e (enum q R j) ≠ fE E e (enum q R k))
          ↔ (IsQ lam (c ∘ (enum q R).symm) (enum q R k) ∧
            ∀ j < k, IsQ lam (c ∘ (enum q R).symm) (enum q R j) →
              fE E e (enum q R j) ≠ fE E e (enum q R k)) :=
        and_congr (hQ _) (forall₂_congr fun j _ => by rw [hQ (enum q R j)])
      unfold selF
      exact if_congr hcond rfl rfl
    have hpm : ∀ s, MeasurableSet {b | pat b = s} := by
      intro s
      have : {b | pat b = s} = ⋂ j, {b | IsOpenC lam (b j) ↔ j ∈ s} := by
        ext b
        simp only [Set.mem_setOf_eq, Set.mem_iInter, hpat, Finset.ext_iff, mem_filter, mem_univ,
          true_and]
      rw [this]
      refine MeasurableSet.iInter fun j => ?_
      have ho : MeasurableSet {b : Fin (Fintype.card (Node q R)) → ℝ | IsOpenC lam (b j)} :=
        measurableSet_le (measurable_pi_apply j) measurable_const
      by_cases hj : j ∈ s
      · simpa [hj] using ho
      · simp only [hj, iff_false]; exact ho.compl
    have : {b | selF E e lam k b = i}
        = ⋃ s ∈ {s | ∃ b, pat b = s ∧ selF E e lam k b = i}, {b | pat b = s} := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro h; exact ⟨pat b, ⟨b, rfl, h⟩, rfl⟩
      · rintro ⟨s, ⟨c, hc, hci⟩, hbs⟩
        rw [hm b c (hbs.trans hc.symm)]; exact hci
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun s _ => hpm s

/-! ## Reading the costs of the graph -/

variable (e)

/-- The costs on the tree read from the costs of the graph and fresh ones. -/
noncomputable def readT (E : SimpleGraph V) [DecidableRel E.Adj] (e : V × V) (lam : ℝ)
    (x : (Sym2 V → ℝ) × (Node q R → ℝ)) : Node q R → ℝ :=
  fun y => (selection E e lam).read (Sum.elim x.1 x.2) ((enum q R).symm y)

open Classical in
lemma readT_eq (lam : ℝ) (w : Sym2 V → ℝ) (z : Node q R → ℝ) (y : Node q R) :
    readT E e lam (w, z) y =
      if IsQ lam (readT E e lam (w, z)) y ∧
          ∀ j < (enum q R).symm y, IsQ lam (readT E e lam (w, z)) (enum q R j) →
            fE E e (enum q R j) ≠ fE E e y
      then w (fE E e y) else z y := by
  have h := (selection (q := q) (R := R) E e lam).read_eq (Sum.elim w z) ((enum q R).symm y)
  have hb : (selection E e lam).read (Sum.elim w z) ∘ (enum q R).symm
      = readT E e lam (w, z) := rfl
  change readT E e lam (w, z) y = Sum.elim w z (selF E e lam _ _) at h
  rw [h]
  unfold selF
  rw [hb]
  simp only [Equiv.apply_symm_apply]
  split_ifs <;> rfl

lemma fE_root0 : fE E e (root0 : Node q R) = s(e.1, e.2) := rfl

lemma readT_root (lam : ℝ) (w : Sym2 V → ℝ) (z : Node q R → ℝ) :
    readT E e lam (w, z) root0 = w s(e.1, e.2) := by
  rw [readT_eq, if_pos, fE_root0]
  refine ⟨⟨by simp [root0, root1], fun h => absurd rfl h⟩, fun j hj hQ => ?_⟩
  have hlen : (enum q R j).2.1.length = 0 := by
    have := enum_mono (q := q) (R := R) hj.le
    simp only [Equiv.apply_symm_apply] at this
    exact Nat.le_zero.1 this
  have hnil := List.length_eq_zero_iff.1 hlen
  have hne : enum q R j ≠ root0 := by
    intro h
    rw [← h, Equiv.symm_apply_apply] at hj
    exact lt_irrefl _ hj
  refine absurd ?_ hQ.1
  generalize enum q R j = x at hnil hne ⊢
  obtain ⟨s, l, hl⟩ := x
  subst hnil
  cases s
  · exact absurd rfl hne
  · rfl

lemma parentN_child {x y : Node q R} (h : IsChild y x) : parentN y = x := by
  obtain ⟨h1, c, h2⟩ := h
  unfold parentN
  split
  · rename_i h'
    rw [h2] at h'
    exact absurd h' (List.cons_ne_nil _ _)
  · rename_i c' l h'
    rw [h2] at h'
    exact Prod.ext h1 (Subtype.ext (List.cons.inj h').2.symm)

include hd hE he hq in
/-- On a child of a reached node, the cost read and the cost in the graph are both closed
or equal, unless there is a collision. -/
lemma agree {lam : ℝ} {w : Sym2 V → ℝ} {z : Node q R → ℝ}
    (hroot : IsOpenC lam (w s(e.1, e.2)))
    (hcoll : ¬ Coll E e lam (readT E e lam (w, z)))
    {x y : Node q R} (hxy : IsChild y x) (hx : Reach lam (readT E e lam (w, z)) x) :
    readT E e lam (w, z) y = w (fE E e y) ∨
      (¬ IsOpenC lam (readT E e lam (w, z) y) ∧ ¬ IsOpenC lam (w (fE E e y))) := by
  classical
  set a := readT E e lam (w, z) with ha
  have hroot' : IsOpenC lam (a root0) := by rw [ha, readT_root]; exact hroot
  have hy1 : y ≠ root1 := by
    rintro rfl
    obtain ⟨_, c, h⟩ := hxy
    exact List.cons_ne_nil _ _ h.symm
  have hPy : ParReach lam a y := fun _ => by rw [parentN_child hxy]; exact hx
  have hQy : IsQ lam a y := ⟨hy1, hPy⟩
  by_cases hfirst : ∀ j < (enum q R).symm y, IsQ lam a (enum q R j) →
      fE E e (enum q R j) ≠ fE E e y
  · left
    rw [ha, readT_eq, if_pos]
    exact ⟨hQy, hfirst⟩
  right
  push Not at hfirst
  -- the first node which read this edge
  set F : Finset (Fin (Fintype.card (Node q R))) :=
    {j | IsQ lam a (enum q R j) ∧ fE E e (enum q R j) = fE E e y} with hF
  obtain ⟨j₁, hj₁, hQ₁, hf₁⟩ := hfirst
  have hFne : F.Nonempty := ⟨j₁, mem_filter.2 ⟨mem_univ _, hQ₁, hf₁⟩⟩
  set j₀ := F.min' hFne with hj₀
  obtain ⟨hQ0, hf0⟩ := (mem_filter.1 (F.min'_mem hFne)).2
  rw [← hj₀] at hQ0 hf0
  set x' := enum q R j₀ with hx'
  have hlt : j₀ < (enum q R).symm y :=
    lt_of_le_of_lt (F.min'_le j₁ (mem_filter.2 ⟨mem_univ _, hQ₁, hf₁⟩)) hj₁
  have hne : x' ≠ y := by
    intro h
    rw [← h, hx', Equiv.symm_apply_apply] at hlt
    exact lt_irrefl _ hlt
  have hax' : a x' = w (fE E e y) := by
    rw [← hf0]
    conv_lhs => rw [ha, readT_eq]
    rw [← ha, if_pos]
    refine ⟨hQ0, fun j hj hQ h => ?_⟩
    rw [hx', Equiv.symm_apply_apply] at hj
    have : j₀ ≤ j := F.min'_le j (mem_filter.2 ⟨mem_univ _, hQ, h.trans hf0⟩)
    exact absurd hj (not_lt.2 this)
  constructor
  · intro ho
    have hy : Reach lam a y := (reach_child hxy).2 ⟨hx, ho⟩
    exact hcoll (coll_of_same_edge hd hE he hq hroot' hne hQ0.1 hy1 hQ0.2 hPy hf0 (Or.inr hy))
  · intro ho
    have hx'r : Reach lam a x' := by
      by_cases h : x'.2.1 = []
      · exact (reach_nil h).2 hroot'
      · exact (reach_child (isChild_parentN h)).2 ⟨hQ0.2 h, by rw [hax']; exact ho⟩
    exact hcoll (coll_of_same_edge hd hE he hq hroot' hne hQ0.1 hy1 hQ0.2 hPy hf0 (Or.inl hx'r))

/-! ## The probability of a collision -/

/-- I.i.d. costs on the tree. -/
noncomputable def treeLaw (ρ : Measure ℝ) (q R : ℕ) : Measure (Node q R → ℝ) :=
  Measure.pi fun _ => ρ

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

instance : IsProbabilityMeasure (treeLaw ρ q R) := by unfold treeLaw; infer_instance

lemma measurePreserving_readT (lam : ℝ) :
    MeasurePreserving (readT (q := q) (R := R) E e lam)
      ((Measure.pi fun _ : Sym2 V => ρ).prod (treeLaw ρ q R)) (treeLaw ρ q R) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : (Sym2 V) ⊕ Node q R => ρ)
  have h2 : MeasurePreserving (selection (q := q) (R := R) E e lam).read
      (Measure.pi fun _ : (Sym2 V) ⊕ Node q R => ρ)
      (Measure.pi fun _ : Fin (Fintype.card (Node q R)) => ρ) :=
    ⟨Selection.measurable_read _, map_read ρ _⟩
  have h3 := measurePreserving_piCongrLeft (fun _ : Node q R => ρ) (enum q R)
  have h := (h3.comp h2).comp h1
  unfold treeLaw
  convert h using 1
  funext x y
  change (selection E e lam).read (Sum.elim x.1 x.2) ((enum q R).symm y)
    = (MeasurableEquiv.piCongrLeft (fun _ : Node q R => ℝ) (enum q R))
        ((selection E e lam).read
          ((MeasurableEquiv.sumPiEquivProdPi fun _ : (Sym2 V) ⊕ Node q R => ℝ).symm x)) y
  have h4 : (MeasurableEquiv.sumPiEquivProdPi fun _ : (Sym2 V) ⊕ Node q R => ℝ).symm x
      = Sum.elim x.1 x.2 := by
    funext s; cases s <;> rfl
  rw [h4]
  have h5 := MeasurableEquiv.piCongrLeft_apply_apply (e := enum q R)
    (β := fun _ : Node q R => ℝ)
    ((selection E e lam).read (Sum.elim x.1 x.2)) ((enum q R).symm y)
  rw [Equiv.apply_symm_apply] at h5
  exact h5.symm

lemma measure_open_le {lam Lam : ℝ} (hρ : ρ.real (Set.Iic lam) ≤ Lam / d) (U : Finset (Node q R)) :
    (treeLaw ρ q R).real {a | ∀ u ∈ U, IsOpenC lam (a u)} ≤ (min 1 (Lam / d)) ^ U.card := by
  have h1 : {a : Node q R → ℝ | ∀ u ∈ U, IsOpenC lam (a u)}
      = Set.pi Set.univ fun u => if u ∈ U then Set.Iic lam else Set.univ := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
    refine forall_congr' fun u => ?_
    by_cases hu : u ∈ U
    · simp only [hu, forall_true_left, if_true, Set.mem_Iic, IsOpenC]
    · simp [hu]
  have h2 : ρ.real (Set.Iic lam) ≤ min 1 (Lam / d) :=
     le_min measureReal_le_one hρ
  rw [h1, measureReal_def, treeLaw, Measure.pi_pi, ENNReal.toReal_prod]
  have h3 : ∀ u : Node q R, (ρ (if u ∈ U then Set.Iic lam else Set.univ)).toReal
      = if u ∈ U then ρ.real (Set.Iic lam) else 1 := by
    intro u
    split_ifs
    · rfl
    · rw [measure_univ, ENNReal.toReal_one]
  rw [prod_congr rfl fun u _ => h3 u, prod_ite_mem, univ_inter, prod_const]
  exact pow_le_pow_left₀ measureReal_nonneg h2 _

/-- The constant of the collision bound. -/
noncomputable def Ccoll (lam : ℝ) (R : ℕ) : ℝ :=
  (2 * (R+1) * max 1 lam ^ R) * (2 * (R+1) * ((R+1) * max 1 lam ^ R))

lemma sum_word_le (f : Word q R → ℝ) (hf : ∀ l, 0 ≤ f l)
    {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (h : Word q R → ι)
    (hinj : Function.Injective h) (hfg : ∀ l, f l ≤ g (h l)) : ∑ l, f l ≤ ∑ i, g i := by
  classical
  refine (sum_le_sum fun l _ => hfg l).trans ?_
  rw [← sum_image (f := g) (g := h) fun a _ b _ hab => hinj hab]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hg i

lemma sum_vectors_le {p Λ : ℝ} (hp : 0 ≤ p) (hΛ : 1 ≤ Λ) (hqp : (q:ℝ) * p ≤ Λ) :
    ∑ m : Σ k : Fin (R+1), (Fin k → Fin q), p ^ (m.1:ℕ) ≤ (R+1) * Λ ^ R := by
  rw [Fintype.sum_sigma]
  have h1 : ∀ k : Fin (R+1), ∑ _t : Fin k → Fin q, p ^ (k:ℕ) ≤ Λ ^ R := by
    intro k
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hqp _).trans
      (pow_le_pow_right₀ hΛ (Nat.le_of_lt_succ k.2))
  refine (sum_le_sum fun k _ => h1 k).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]

/-- Every word of length at most `R` is an enumerated vector. -/
noncomputable def toVec (l : List (Fin q)) (h : l.length ≤ R) :
    Σ k : Fin (R+1), (Fin k → Fin q) :=
  ⟨⟨l.length, Nat.lt_succ_of_le h⟩, l.get⟩

lemma toVec_eq {l l' : List (Fin q)} {h : l.length ≤ R} {h' : l'.length ≤ R}
    (heq : toVec (R := R) l h = toVec l' h') : l = l' := by
  have := congrArg (fun s : Σ k : Fin (R+1), (Fin k → Fin q) => List.ofFn s.2) heq
  simpa [toVec] using this

lemma sum_path {p Λ : ℝ} (hp : 0 ≤ p) (hΛ : 1 ≤ Λ) (hqp : (q:ℝ) * p ≤ Λ) :
    ∑ x : Node q R, p ^ x.2.1.length ≤ 2 * ((R+1) * Λ ^ R) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ _s : Bool, ∑ l : Word q R, p ^ l.1.length ≤ (R+1) * Λ ^ R := by
    intro _
    refine le_trans ?_ (sum_vectors_le hp hΛ hqp)
    refine sum_word_le _ (fun _ => pow_nonneg hp _)
      (fun m : Σ k : Fin (R+1), (Fin k → Fin q) => p ^ (m.1:ℕ)) (fun _ => pow_nonneg hp _)
      (fun l => toVec l.1 l.2) (fun a b h => Subtype.ext (toVec_eq h)) fun l => le_rfl
  refine (sum_le_sum fun s _ => h1 s).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]

open Classical in
/-- Length of the longest common suffix. -/
noncomputable def lcs (x z : Node q R) : ℕ :=
  if x.1 = z.1 then
    Nat.findGreatest (fun k => z.2.1.drop (z.2.1.length - k) <:+ x.2.1) z.2.1.length
  else 0

lemma lcs_spec (x z : Node q R) : lcs x z ≤ z.2.1.length ∧
    z.2.1.drop (z.2.1.length - lcs x z) <:+ x.2.1 := by
  classical
  have h0 : z.2.1.drop (z.2.1.length - 0) <:+ x.2.1 := by simp
  unfold lcs
  split_ifs
  · exact ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (m := 0)
      (P := fun k => z.2.1.drop (z.2.1.length - k) <:+ x.2.1) (Nat.zero_le _) h0⟩
  · exact ⟨Nat.zero_le _, h0⟩

lemma card_path_union (x z : Node q R) :
    1 + x.2.1.length + (z.2.1.length - lcs x z) ≤ (path x ∪ path z).card := by
  classical
  have suf : ∀ (w : Node q R) (k : ℕ), k ≤ w.2.1.length →
      (w.2.1.drop (w.2.1.length - k)).length = k := by
    intro w k hk
    rw [List.length_drop]; omega
  set mk : Node q R → ℕ → Node q R := fun w k =>
    (w.1, ⟨w.2.1.drop (w.2.1.length - k), le_trans (by simp) w.2.2⟩) with hmk
  have hinj : ∀ w : Node q R, ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ w.2.1.length) →
      Set.InjOn (mk w) s := by
    intro w s hs a ha b hb h
    have := congrArg (fun y : Node q R => y.2.1.length) h
    simp only [hmk, suf w a (hs a ha), suf w b (hs b hb)] at this
    exact this
  have hmem : ∀ w : Node q R, ∀ k, 1 ≤ k → k ≤ w.2.1.length → mk w k ∈ path w := by
    intro w k h1 h2
    refine mem_path.2 (Or.inr ⟨rfl, ?_, List.drop_suffix _ _⟩)
    intro h
    have := suf w k h2
    simp only [hmk] at h
    rw [h, List.length_nil] at this
    omega
  set A := insert (root0 : Node q R) ((Finset.Ioc 0 x.2.1.length).image (mk x)) with hA
  set B := (Finset.Ioc (lcs x z) z.2.1.length).image (mk z) with hB
  have hAs : A ⊆ path x := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact mem_path.2 (Or.inl rfl)
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
    rw [Finset.mem_Ioc] at hk
    exact hmem x k (by omega) hk.2
  have hBs : B ⊆ path z := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
    rw [Finset.mem_Ioc] at hk
    exact hmem z k (by omega) hk.2
  have hdisj : Disjoint A B := by
    rw [disjoint_right]
    intro y hy hyA
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
    rw [Finset.mem_Ioc] at hk
    have hk1 : 1 ≤ k := by omega
    rcases mem_path.1 (hAs hyA) with h | ⟨h1, _, h3⟩
    · have := congrArg (fun y : Node q R => y.2.1.length) h
      simp only [hmk, suf z k hk.2, root0, List.length_nil] at this
      omega
    · have hxz : x.1 = z.1 := h1.symm
      have : k ≤ lcs x z := by
        unfold lcs
        rw [if_pos hxz]
        exact Nat.le_findGreatest hk.2 h3
      omega
  have hAc : A.card = 1 + x.2.1.length := by
    rw [hA, card_insert_of_notMem, card_image_of_injOn, Nat.card_Ioc]
    · omega
    · exact hinj x _ fun k hk => (Finset.mem_Ioc.1 hk).2
    · intro h
      obtain ⟨k, hk, hk'⟩ := mem_image.1 h
      rw [Finset.mem_Ioc] at hk
      have := congrArg (fun y : Node q R => y.2.1.length) hk'
      simp only [hmk, suf x k hk.2, root0, List.length_nil] at this
      omega
  have hBc : B.card = z.2.1.length - lcs x z := by
    rw [hB, card_image_of_injOn, Nat.card_Ioc]
    exact hinj z _ fun k hk => (Finset.mem_Ioc.1 hk).2
  rw [← hAc, ← hBc, ← card_union_of_disjoint hdisj]
  exact card_le_card (union_subset_union hAs hBs)

lemma sum_branch {p Λ : ℝ} (hp : 0 ≤ p) (hΛ : 1 ≤ Λ) (hqp : (q:ℝ) * p ≤ Λ) (x : Node q R) :
    ∑ z : Node q R, p ^ (z.2.1.length - lcs x z) ≤ 2 * ((R+1) * ((R+1) * Λ ^ R)) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ s : Bool, ∑ l : Word q R, p ^ (l.1.length - lcs x (s, l))
      ≤ (R+1) * ((R+1) * Λ ^ R) := by
    intro s
    set g : Fin (R+1) × (Σ k : Fin (R+1), (Fin k → Fin q)) → ℝ := fun i => p ^ (i.2.1:ℕ) with hg
    have hlen : ∀ l : Word q R, lcs x (s, l) < R+1 := fun l =>
      Nat.lt_succ_of_le (le_trans (lcs_spec x (s, l)).1 l.2)
    have htake : ∀ l : Word q R, (l.1.take (l.1.length - lcs x (s, l))).length
        = l.1.length - lcs x (s, l) := by
      intro l; rw [List.length_take]; omega
    set h : Word q R → Fin (R+1) × (Σ k : Fin (R+1), (Fin k → Fin q)) := fun l =>
      (⟨lcs x (s, l), hlen l⟩, toVec (l.1.take (l.1.length - lcs x (s, l)))
        (le_trans (List.length_take_le' _ _) l.2)) with hh
    have hrec : ∀ l : Word q R, l.1 = l.1.take (l.1.length - lcs x (s, l))
        ++ x.2.1.drop (x.2.1.length - lcs x (s, l)) := by
      intro l
      obtain ⟨h1, h2⟩ := lcs_spec x (s, l)
      have h3 := List.suffix_iff_eq_drop.1 h2
      have h4 : (l.1.drop (l.1.length - lcs x (s, l))).length = lcs x (s, l) := by
        rw [List.length_drop]
        change lcs x (s, l) ≤ l.1.length at h1
        omega
      change l.1.drop (l.1.length - lcs x (s, l)) = _ at h3
      rw [h4] at h3
      rw [← h3, List.take_append_drop]
    have hinj : Function.Injective h := by
      intro a b hab
      simp only [hh, Prod.mk.injEq, Fin.mk.injEq] at hab
      obtain ⟨h1, h2⟩ := hab
      have h3 := toVec_eq h2
      refine Subtype.ext ?_
      rw [hrec a, hrec b, h3, h1]
    have hbound := sum_word_le (fun l : Word q R => p ^ (l.1.length - lcs x (s, l)))
      (fun _ => pow_nonneg hp _) g (fun _ => pow_nonneg hp _) h hinj fun l => by
        refine le_of_eq ?_
        change _ = p ^ (l.1.take (l.1.length - lcs x (s, l))).length
        rw [htake]
    refine hbound.trans ?_
    rw [hg, Fintype.sum_prod_type]
    refine (sum_le_sum fun _ _ => sum_vectors_le hp hΛ hqp).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
  refine (sum_le_sum fun s _ => h1 s).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]

include hd hE he hq in
/-- A collision has probability `O(1/d²)`. -/
lemma coll_prob {lam Lam : ℝ} (hLam : 0 ≤ Lam) (hρ : ρ.real (Set.Iic lam) ≤ Lam / d) :
    (treeLaw ρ q R).real {a | Coll E e lam a} ≤ (Lam / d) ^ 2 * Ccoll Lam R := by
  classical
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  set p : ℝ := min 1 (Lam / d) with hp
  have hp0 : 0 ≤ p := le_min zero_le_one (by positivity)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hpd : p ≤ Lam / d := min_le_right _ _
  set Λ := max 1 Lam with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hqp : (q:ℝ) * p ≤ Λ := by
    have h1 : (q:ℝ) ≤ d := by rw [hq]; exact_mod_cast Nat.sub_le _ _
    refine (mul_le_mul h1 hpd hp0 hd'.le).trans ?_
    rw [mul_div_cancel₀ _ hd'.ne']
    exact le_max_right _ _
  set kids : Node q R → Node q R → Finset (Node q R) := fun x z =>
    {y | IsChild y z ∧ cur E e y = cur E e x ∧ y ≠ x ∧ x.2.1.length ≤ y.2.1.length} with hkids
  have hsub : {a | Coll E e lam a} ⊆ ⋃ x ∈ (univ : Finset (Node q R)),
      ⋃ z ∈ (univ : Finset (Node q R)), ⋃ y ∈ kids x z,
        {a : Node q R → ℝ | ∀ u ∈ path x ∪ path z ∪ {y}, IsOpenC lam (a u)} := by
    intro a ha
    obtain ⟨x, y, hxy, hx, hy, hc⟩ := ha
    have key : ∀ x y : Node q R, x ≠ y → Reach lam a x → Reach lam a y →
        cur E e x = cur E e y → x.2.1.length ≤ y.2.1.length →
        a ∈ ⋃ x ∈ (univ : Finset (Node q R)), ⋃ z ∈ (univ : Finset (Node q R)),
          ⋃ y ∈ kids x z,
            {a : Node q R → ℝ | ∀ u ∈ path x ∪ path z ∪ {y}, IsOpenC lam (a u)} := by
      intro x y hxy hx hy hc hlen
      have hyl : y.2.1 ≠ [] := by
        intro h
        have hxl : x.2.1 = [] := by
          rw [h, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen
          exact hlen
        refine hxy (Prod.ext ?_ (Subtype.ext (hxl.trans h.symm)))
        unfold cur at hc
        rw [h, hxl] at hc
        change rootV e x.1 = rootV e y.1 at hc
        revert hc
        have hne := he.ne
        cases x.1 <;> cases y.1 <;> simp [rootV, hne, hne.symm]
      have hyc := isChild_parentN hyl
      obtain ⟨hz, ho⟩ := (reach_child hyc).1 hy
      refine Set.mem_iUnion₂.2 ⟨x, mem_univ _, Set.mem_iUnion₂.2 ⟨parentN y, mem_univ _,
        Set.mem_iUnion₂.2 ⟨y, ?_, ?_⟩⟩⟩
      · exact mem_filter.2 ⟨mem_univ _, hyc, hc.symm, hxy.symm, hlen⟩
      · intro u hu
        rcases mem_union.1 hu with hu | hu
        · rcases mem_union.1 hu with hu | hu
          · exact hx u hu
          · exact hz u hu
        · rw [mem_singleton.1 hu]; exact ho
    rcases le_total x.2.1.length y.2.1.length with h | h
    · exact key x y hxy hx hy hc h
    · exact key y x hxy.symm hy hx hc.symm h
  have hterm : ∀ x z : Node q R, ∑ y ∈ kids x z,
      (treeLaw ρ q R).real {a | ∀ u ∈ path x ∪ path z ∪ {y}, IsOpenC lam (a u)}
      ≤ p ^ 2 * (p ^ x.2.1.length * p ^ (z.2.1.length - lcs x z)) := by
    intro x z
    have h1 : (kids x z).card ≤ 1 := by
      refine card_le_one.2 fun y hy y' hy' => ?_
      obtain ⟨_, h1, h2, _⟩ := mem_filter.1 hy
      obtain ⟨_, h1', h2', _⟩ := mem_filter.1 hy'
      exact child_inj hd hE he hq h1 h1' (h2.trans h2'.symm)
    have h2 : ∀ y ∈ kids x z,
        (treeLaw ρ q R).real {a | ∀ u ∈ path x ∪ path z ∪ {y}, IsOpenC lam (a u)}
          ≤ p ^ 2 * (p ^ x.2.1.length * p ^ (z.2.1.length - lcs x z)) := by
      intro y hy
      obtain ⟨_, hyc, _, hne, hlen⟩ := mem_filter.1 hy
      have hylen : y.2.1.length = z.2.1.length + 1 := by
        obtain ⟨_, c, hc⟩ := hyc
        rw [hc, List.length_cons]
      have hyx : y ∉ path x := by
        intro h
        rcases mem_path.1 h with h | ⟨h1, _, h3⟩
        · rw [h] at hylen
          change 0 = z.2.1.length + 1 at hylen
          omega
        · exact hne (Prod.ext h1 (Subtype.ext
            (h3.eq_of_length (le_antisymm h3.length_le hlen))))
      have hyz : y ∉ path z := fun h => by
        have := path_length h
        omega
      have hcard : 2 + x.2.1.length + (z.2.1.length - lcs x z)
          ≤ (path x ∪ path z ∪ {y}).card := by
        rw [union_comm _ {y}, ← insert_eq, card_insert_of_notMem]
        · have := card_path_union x z
          omega
        · rw [mem_union, not_or]; exact ⟨hyx, hyz⟩
      refine (measure_open_le ρ hρ _).trans ?_
      rw [← hp, ← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one hp0 hp1 (by omega)
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast h1)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum fun x _ => (measureReal_biUnion_finset_le _ _).trans
    (sum_le_sum fun z _ => (measureReal_biUnion_finset_le _ _).trans (hterm x z))).trans ?_
  have h3 : ∀ x : Node q R, ∑ z : Node q R,
      p ^ 2 * (p ^ x.2.1.length * p ^ (z.2.1.length - lcs x z))
      ≤ p ^ 2 * (p ^ x.2.1.length * (2 * ((R+1) * ((R+1) * Λ ^ R)))) := by
    intro x
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_branch hp0 hΛ1 hqp x)
      (pow_nonneg hp0 _)) (by positivity)
  refine (sum_le_sum fun x _ => h3 x).trans ?_
  rw [← mul_sum, ← sum_mul]
  refine mul_le_mul (pow_le_pow_left₀ hp0 hpd 2) ?_ (mul_nonneg
    (sum_nonneg fun _ _ => pow_nonneg hp0 _) (by positivity)) (by positivity)
  refine (mul_le_mul_of_nonneg_right (sum_path hp0 hΛ1 hqp) (by positivity)).trans_eq ?_
  unfold Ccoll
  rw [← hΛ]
  ring


end Tours
