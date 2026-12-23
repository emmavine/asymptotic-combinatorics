module

public import RandomAssignment.LocalRule.Graph
public import RandomAssignment.LocalRule.Sampling

/-!
# The tree, its covering map onto a regular graph, and the coupling

The tree has two roots joined by an edge; every vertex has `q = d - 1` further
neighbours, down to depth `R`. It maps to any `d`-regular bipartite graph, locally
bijectively. Reading the costs of the graph along this map, and a fresh cost whenever an
edge has already been read, gives i.i.d. costs on the tree.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory

namespace RandomAssignment.LocalRule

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

def Adj (x y : Node q R) : Prop :=
  IsChild y x ∨ IsChild x y ∨ (x.2.1 = [] ∧ y.2.1 = [] ∧ x.1 ≠ y.1)

lemma adj_symm (x y : Node q R) : Adj x y ↔ Adj y x := by
  unfold Adj
  constructor <;> rintro (h | h | ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h2, h1, h3.symm⟩)

open Classical in
/-- The vertex carrying the cost of the edge `xy`. -/
noncomputable def costNode (x y : Node q R) : Node q R :=
  if IsChild y x then y else if IsChild x y then x else root0

def sideT (x : Node q R) : Bool := xor (!x.1) (decide (x.2.1.length % 2 = 1))

lemma sideT_adj {x y : Node q R} (h : Adj x y) : sideT y = !sideT x := by
  have flip : ∀ (s : Bool) (k : ℕ), xor (!s) (decide ((k+1) % 2 = 1))
      = !xor (!s) (decide (k % 2 = 1)) := by
    intro s k
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      cases s <;> simp [Nat.add_mod, h]
  unfold sideT
  rcases h with ⟨h1, c, h2⟩ | ⟨h1, c, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2, List.length_cons, flip]
  · rw [h1, h2, List.length_cons, flip, Bool.not_not]
  · rw [h1, h2]
    revert h3
    cases x.1 <;> cases y.1 <;> simp

/-- Open: the cost is at most `lam` after scaling by `d`. -/
def IsOpenC (lam : ℝ) (d : ℕ) (c : ℝ) : Prop := (d:ℝ) * c ≤ lam

noncomputable instance (lam : ℝ) (d : ℕ) (c : ℝ) : Decidable (IsOpenC lam d c) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The gain of an edge of cost `c`. -/
noncomputable def gainC (lam : ℝ) (d : ℕ) (c : ℝ) : ℝ := max 0 (min lam (lam - d * c))

open Classical in
/-- Open neighbours in the tree with costs `a`. -/
noncomputable def OT (lam : ℝ) (d : ℕ) (a : Node q R → ℝ) (x : Node q R) : Finset (Node q R) :=
  {y | Adj x y ∧ IsOpenC lam d (a (costNode x y))}

noncomputable def gT (lam : ℝ) (d : ℕ) (a : Node q R → ℝ) (x y : Node q R) : ℝ :=
  gainC lam d (a (costNode x y))

lemma mem_OT {lam : ℝ} {d : ℕ} {a : Node q R → ℝ} {x y : Node q R} :
    y ∈ OT lam d a x ↔ Adj x y ∧ IsOpenC lam d (a (costNode x y)) := by
  classical
  unfold OT
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

lemma costNode_symm {x y : Node q R} (h : Adj x y) : costNode x y = costNode y x := by
  classical
  have excl : ∀ x y : Node q R, IsChild y x → ¬ IsChild x y := by
    rintro x y ⟨_, c, h1⟩ ⟨_, c', h2⟩
    have e1 := congrArg List.length h1
    have e2 := congrArg List.length h2
    simp only [List.length_cons] at e1 e2
    omega
  unfold costNode
  by_cases h1 : IsChild y x
  · rw [if_pos h1, if_neg (excl _ _ h1), if_pos h1]
  by_cases h2 : IsChild x y
  · rw [if_neg h1, if_pos h2, if_pos h2]
  rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]

lemma OT_symm (lam : ℝ) (d : ℕ) (a : Node q R → ℝ) (x y : Node q R) :
    y ∈ OT lam d a x ↔ x ∈ OT lam d a y := by
  rw [mem_OT, mem_OT]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨(adj_symm _ _).1 h1, costNode_symm h1 ▸ h2⟩
  · exact ⟨(adj_symm _ _).1 h1, costNode_symm h1 ▸ h2⟩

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

def Reach (lam : ℝ) (d : ℕ) (a : Node q R → ℝ) (x : Node q R) : Prop :=
  ∀ y ∈ path x, IsOpenC lam d (a y)

lemma reach_nil {lam : ℝ} {d : ℕ} {a : Node q R → ℝ} {x : Node q R} (hx : x.2.1 = []) :
    Reach lam d a x ↔ IsOpenC lam d (a root0) := by
  constructor
  · intro h; exact h _ (mem_path.2 (Or.inl rfl))
  · intro h y hy
    rcases mem_path.1 hy with rfl | ⟨_, h2, h3⟩
    · exact h
    · rw [hx, List.suffix_nil] at h3
      exact absurd h3 h2

lemma reach_child {lam : ℝ} {d : ℕ} {a : Node q R → ℝ} {x y : Node q R} (h : IsChild y x) :
    Reach lam d a y ↔ Reach lam d a x ∧ IsOpenC lam d (a y) := by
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

variable {n : ℕ} (E : Finset (Fin n × Fin n)) (e : Fin n × Fin n)

/-- The `c`-th neighbour of `x.1` other than `x.2`. -/
noncomputable def chV (q : ℕ) (x : V n × V n) (c : Fin q) : V n :=
  if h : ((nbrs E x.1).erase x.2).card = q then
    (((nbrs E x.1).erase x.2).equivFinOfCardEq h).symm c
  else x.1

def rootV (s : Bool) : V n := if s then .inr e.2 else .inl e.1

/-- The current vertex and its parent after following a path from the root `s`. -/
noncomputable def walk (q : ℕ) (s : Bool) : List (Fin q) → V n × V n
  | [] => (rootV e s, rootV e (!s))
  | c :: l => (chV E q (walk q s l) c, (walk q s l).1)

noncomputable def cur (x : Node q R) : V n := (walk E e q x.1 x.2.1).1
noncomputable def par (x : Node q R) : V n := (walk E e q x.1 x.2.1).2

/-- The edge of `G` joining two vertices of opposite sides. -/
def edgeOf : V n → V n → Fin n × Fin n
  | .inl i, .inr j => (i, j)
  | .inr j, .inl i => (i, j)
  | .inl i, .inl j => (i, j)
  | .inr i, .inr j => (i, j)

/-- The edge read by the node `x`. -/
noncomputable def fE (x : Node q R) : Fin n × Fin n := edgeOf (cur E e x) (par E e x)

lemma mem_nbrs_symm (u v : V n) : u ∈ nbrs E v ↔ v ∈ nbrs E u := by
  rcases u with i | j <;> rcases v with i' | j' <;> simp [nbrs]

lemma isLeft_nbr {u v : V n} (h : u ∈ nbrs E v) : u.isLeft = !v.isLeft := by
  rcases u with i | j <;> rcases v with i' | j' <;> simp [nbrs] at h ⊢

variable {E e} {d : ℕ} (hd : 0 < d) (hE : IsRegular d E) (he : e ∈ E) (hq : q = d - 1)

include hd hE hq in
lemma card_erase_nbrs {v p : V n} (h : p ∈ nbrs E v) : ((nbrs E v).erase p).card = q := by
  rw [card_erase_of_mem h, card_nbrs hE, hq]

include hd hE hq in
lemma chV_mem {x : V n × V n} (h : x.2 ∈ nbrs E x.1) (c : Fin q) :
    chV E q x c ∈ (nbrs E x.1).erase x.2 := by
  unfold chV
  rw [dif_pos (card_erase_nbrs hd hE hq h)]
  exact coe_mem _

include hd hE hq in
lemma chV_injective {x : V n × V n} (h : x.2 ∈ nbrs E x.1) :
    Function.Injective (chV E q x) := by
  intro a b hab
  unfold chV at hab
  rw [dif_pos (card_erase_nbrs hd hE hq h), dif_pos (card_erase_nbrs hd hE hq h)] at hab
  exact (((nbrs E x.1).erase x.2).equivFinOfCardEq
    (card_erase_nbrs hd hE hq h)).symm.injective (Subtype.ext hab)

include hd hE hq in
lemma chV_surj {x : V n × V n} (h : x.2 ∈ nbrs E x.1) {u : V n}
    (hu : u ∈ (nbrs E x.1).erase x.2) : ∃ c : Fin q, chV E q x c = u := by
  refine ⟨((nbrs E x.1).erase x.2).equivFinOfCardEq (card_erase_nbrs hd hE hq h) ⟨u, hu⟩, ?_⟩
  unfold chV
  rw [dif_pos (card_erase_nbrs hd hE hq h), Equiv.symm_apply_apply]

include he in
lemma root_adj (s : Bool) : rootV e (!s) ∈ nbrs E (rootV e s) := by
  cases s <;> simp [rootV, nbrs, he]

include hd hE he hq in
lemma walk_adj (s : Bool) (l : List (Fin q)) : (walk E e q s l).2 ∈ nbrs E (walk E e q s l).1 := by
  induction l with
  | nil => exact root_adj he s
  | cons c l ih =>
    change (walk E e q s l).1 ∈ nbrs E (chV E q (walk E e q s l) c)
    exact (mem_nbrs_symm E _ _).1 (mem_of_mem_erase (chV_mem hd hE hq ih c))

include hd hE he hq in
lemma par_mem (x : Node q R) : par E e x ∈ nbrs E (cur E e x) := walk_adj hd hE he hq _ _

include hd hE he hq in
lemma isLeft_cur (x : Node q R) : (cur E e x).isLeft = sideT x := by
  have key : ∀ (s : Bool) (l : List (Fin q)),
      (walk E e q s l).1.isLeft = xor (!s) (decide (l.length % 2 = 1)) := by
    intro s l
    induction l with
    | nil => cases s <;> simp [walk, rootV]
    | cons c l ih =>
      have h1 := mem_of_mem_erase (chV_mem hd hE hq (walk_adj hd hE he hq s l) c)
      change (chV E q (walk E e q s l) c).isLeft = _
      rw [isLeft_nbr E h1, ih, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one l.length with h | h <;>
        cases s <;> simp [Nat.add_mod, h]
  exact key _ _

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

def ParReach (lam : ℝ) (d : ℕ) (a : Node q R → ℝ) (x : Node q R) : Prop :=
  x.2.1 ≠ [] → Reach lam d a (parentN x)

lemma reach_parentN {lam : ℝ} {d : ℕ} {a : Node q R → ℝ} {x : Node q R}
    (hroot : IsOpenC lam d (a root0)) (h : ParReach lam d a x) : Reach lam d a (parentN x) := by
  by_cases hx : x.2.1 = []
  · rw [parentN_nil hx, reach_nil rfl]; exact hroot
  · exact h hx

/-! ## Collisions -/

/-- Two reached nodes of the tree lie over the same vertex of the graph. -/
def Coll (E : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (lam : ℝ) (d : ℕ)
    (a : Node q R → ℝ) : Prop :=
  ∃ x y : Node q R, x ≠ y ∧ Reach lam d a x ∧ Reach lam d a y ∧ cur E e x = cur E e y

lemma eq_of_edgeOf {u v u' v' : V n} (h1 : u.isLeft = !v.isLeft) (h2 : u'.isLeft = !v'.isLeft)
    (h : edgeOf u v = edgeOf u' v') : (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rcases u with i | j <;> rcases v with i2 | j2 <;> simp at h1 <;>
    rcases u' with i' | j' <;> rcases v' with i3 | j3 <;> simp at h2 <;>
    simp only [edgeOf, Prod.mk.injEq] at h <;> obtain ⟨ha, hb⟩ := h <;> subst ha hb <;> simp

include hd hE he hq in
/-- If two nodes read the same edge and one of them is reached, there is a collision. -/
lemma coll_of_same_edge {lam : ℝ} {a : Node q R → ℝ} (hroot : IsOpenC lam d (a root0))
    {x y : Node q R} (hxy : x ≠ y) (hx1 : x ≠ root1) (hy1 : y ≠ root1)
    (hx : ParReach lam d a x) (hy : ParReach lam d a y) (hf : fE E e x = fE E e y)
    (hopen : Reach lam d a x ∨ Reach lam d a y) : Coll E e lam d a := by
  have side : ∀ z : Node q R, (cur E e z).isLeft = !(par E e z).isLeft := fun z =>
    isLeft_nbr E ((mem_nbrs_symm E _ _).1 (par_mem hd hE he hq z))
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
  rcases eq_of_edgeOf (side x) (side y) hf with ⟨hcur, hpar⟩ | ⟨hcur, hpar⟩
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
    have key : ∀ x y : Node q R, x ≠ root1 → y ≠ root1 → x ≠ y → Reach lam d a y →
        Reach lam d a (parentN x) → cur E e x = par E e y → par E e x = cur E e y →
        Coll E e lam d a := by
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
def IsQ (lam : ℝ) (d : ℕ) (a : Node q R → ℝ) (x : Node q R) : Prop :=
  x ≠ root1 ∧ ParReach lam d a x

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
lemma isQ_congr {lam : ℝ} {d : ℕ} {a a' : Node q R → ℝ} {x : Node q R}
    (h : ∀ y : Node q R, y.2.1.length < x.2.1.length → a y = a' y) :
    IsQ lam d a x ↔ IsQ lam d a' x := by
  unfold IsQ ParReach
  refine and_congr_right fun _ => ?_
  refine forall_congr' fun hx => ?_
  unfold Reach
  refine forall₂_congr fun y hy => ?_
  rw [h y (lt_of_le_of_lt (path_length hy) (parentN_length hx))]

open Classical in
/-- The coordinate read by the `k`-th node. -/
noncomputable def selF (E : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (lam : ℝ) (d : ℕ)
    (k : Fin (Fintype.card (Node q R))) (b : Fin (Fintype.card (Node q R)) → ℝ) :
    (Fin n × Fin n) ⊕ Node q R :=
  if IsQ lam d (b ∘ (enum q R).symm) (enum q R k) ∧
      ∀ j < k, IsQ lam d (b ∘ (enum q R).symm) (enum q R j) →
        fE E e (enum q R j) ≠ fE E e (enum q R k)
  then .inl (fE E e (enum q R k)) else .inr (enum q R k)

noncomputable def selection (E : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (lam : ℝ) (d : ℕ) :
    Selection ((Fin n × Fin n) ⊕ Node q R) ℝ (Fintype.card (Node q R)) where
  sel := selF E e lam d
  causal := by
    intro k a a' h
    have hQ : ∀ j ≤ k, IsQ lam d (a ∘ (enum q R).symm) (enum q R j)
        ↔ IsQ lam d (a' ∘ (enum q R).symm) (enum q R j) := by
      intro j hj
      refine isQ_congr fun y hy => h _ (lt_of_lt_of_le ?_ hj)
      have := enum_symm_lt hy
      rwa [Equiv.symm_apply_apply] at this
    have : (IsQ lam d (a ∘ (enum q R).symm) (enum q R k) ∧
          ∀ j < k, IsQ lam d (a ∘ (enum q R).symm) (enum q R j) →
            fE E e (enum q R j) ≠ fE E e (enum q R k))
        ↔ (IsQ lam d (a' ∘ (enum q R).symm) (enum q R k) ∧
          ∀ j < k, IsQ lam d (a' ∘ (enum q R).symm) (enum q R j) →
            fE E e (enum q R j) ≠ fE E e (enum q R k)) := by
      refine and_congr (hQ k le_rfl) (forall₂_congr fun j hj => ?_)
      rw [hQ j hj.le]
    unfold selF
    classical
    exact if_congr this rfl rfl
  inj := by
    intro a i j h
    have main : ∀ i j, i < j → selF E e lam d i a ≠ selF E e lam d j a := by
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
      fun b => {j | IsOpenC lam d (b j)} with hpat
    have hm : ∀ b c : Fin (Fintype.card (Node q R)) → ℝ, pat b = pat c →
        selF E e lam d k b = selF E e lam d k c := by
      intro b c h
      have hopen : ∀ y : Node q R, IsOpenC lam d ((b ∘ (enum q R).symm) y)
          ↔ IsOpenC lam d ((c ∘ (enum q R).symm) y) := by
        intro y
        have h2 := congrArg (fun s => (enum q R).symm y ∈ s) h
        simp only [hpat, mem_filter, mem_univ, true_and] at h2
        exact iff_of_eq h2
      have hQ : ∀ x, IsQ lam d (b ∘ (enum q R).symm) x ↔ IsQ lam d (c ∘ (enum q R).symm) x := by
        intro x
        unfold IsQ ParReach Reach
        exact and_congr_right fun _ => forall_congr' fun _ => forall₂_congr fun y _ => hopen y
      have hcond : (IsQ lam d (b ∘ (enum q R).symm) (enum q R k) ∧
            ∀ j < k, IsQ lam d (b ∘ (enum q R).symm) (enum q R j) →
              fE E e (enum q R j) ≠ fE E e (enum q R k))
          ↔ (IsQ lam d (c ∘ (enum q R).symm) (enum q R k) ∧
            ∀ j < k, IsQ lam d (c ∘ (enum q R).symm) (enum q R j) →
              fE E e (enum q R j) ≠ fE E e (enum q R k)) :=
        and_congr (hQ _) (forall₂_congr fun j _ => by rw [hQ (enum q R j)])
      unfold selF
      exact if_congr hcond rfl rfl
    have hpm : ∀ s, MeasurableSet {b | pat b = s} := by
      intro s
      have : {b | pat b = s} = ⋂ j, {b | IsOpenC lam d (b j) ↔ j ∈ s} := by
        ext b
        simp only [Set.mem_setOf_eq, Set.mem_iInter, hpat, Finset.ext_iff, mem_filter, mem_univ,
          true_and]
      rw [this]
      refine MeasurableSet.iInter fun j => ?_
      have ho : MeasurableSet {b : Fin (Fintype.card (Node q R)) → ℝ | IsOpenC lam d (b j)} :=
        measurableSet_le ((measurable_pi_apply j).const_mul _) measurable_const
      by_cases hj : j ∈ s
      · simpa [hj] using ho
      · simp only [hj, iff_false]; exact ho.compl
    have : {b | selF E e lam d k b = i}
        = ⋃ s ∈ {s | ∃ b, pat b = s ∧ selF E e lam d k b = i}, {b | pat b = s} := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro h; exact ⟨pat b, ⟨b, rfl, h⟩, rfl⟩
      · rintro ⟨s, ⟨c, hc, hci⟩, hbs⟩
        rw [hm b c (hbs.trans hc.symm)]; exact hci
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun s _ => hpm s

end RandomAssignment.LocalRule
