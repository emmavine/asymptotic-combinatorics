module

public import Groups.Install.Tools

/-!
# The installed sets and their modification

`c k`: the initial cells, one for each place used positively and a second one for the places of `T i`. `g o`: the cells of the
paths of the operation `o`. The sets `P i` are unions of *pieces*; a modification only changes the owners of some pieces.
-/

@[expose] public section

namespace Groups.Inst

open Finset
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A place `(i, x)`; `true` for the second cell of a place of `T i`. -/
abbrev Key (M : Model) (ι : Type) := (ι × M.Nam) × Bool

section Defs

variable (E : Finset M.Cell) (U : ι → Finset M.Nam) (d : Draw M ι) (l : Finset (Op M ι))

/-- The vertices which are used at the index `i`. -/
noncomputable def WW (i : ι) : Finset M.Nam :=
  univ.filter fun v => v ∈ d.T i ∨ (v ∈ d.R i ∧ v.1 ≠ 2) ∨ ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)

noncomputable def keys : Finset (Key M ι) :=
  univ.filter fun k => k.1.2 ∈ d.T k.1.1 ∨ (k.2 = false ∧ ∃ o ∈ l, o.Pos k.1)

/-- The indices at which the names of the cell of `k` are listed. -/
def JJ (k : Key M ι) (j : ι) : Prop := j = k.1.1 ∨ (k.2 = false ∧ ∃ o ∈ l, o.Pos k.1 ∧ o.Rows k.1.1 j)

/-- `v` is a name of `e` of another kind than `x`. -/
def Oth (e : M.Cell) (x v : M.Nam) : Prop := v.1 ≠ x.1 ∧ Con M e v

noncomputable def Bad (j : ι) : Finset M.Nam := U j ∪ d.R j ∪ WW d l j

/-! Conditions for the initial cells. -/

def good₁ (k : Key M ι) (b : M.Cell) : Prop :=
  Con M b k.1.2 ∧ b ∈ E ∧ b ∉ d.E₀ ∧ ∀ j v, JJ l k j → Oth b k.1.2 v → v ∉ Bad U d l j

def conf₁ (k : Key M ι) (b : M.Cell) (k' : Key M ι) (b' : M.Cell) : Prop :=
  b = b' ∨ ∃ j v, JJ l k j ∧ JJ l k' j ∧ Oth b k.1.2 v ∧ Oth b' k'.1.2 v

def inc₁ (k : Key M ι) (b : M.Cell) (v : M.Nam) : Prop := Oth b k.1.2 v

/-! Conditions for the paths. -/

variable (c : Key M ι → M.Cell)

noncomputable def cA (o : Op M ι) : Finset M.Cell := o.2.image fun q => c ((o.1.1, q.1), false)

noncomputable def cB (o : Op M ι) : Finset M.Cell := o.2.image fun q => c ((o.1.2, q.2), false)

/-- The names of the initial cells of `o`, apart from `x_l`, `y_l`. -/
def Imp (o : Op M ι) (v : M.Nam) : Prop :=
  ∃ q ∈ o.2, Oth (c ((o.1.1, q.1), false)) q.1 v ∨ Oth (c ((o.1.2, q.2), false)) q.2 v

/-- The paths `b = (O, I)` realise the operation `o`. -/
structure Real (o : Op M ι) (b : Finset M.Cell × Finset M.Cell) : Prop where
  disj : Disjoint b.1 b.2
  fresh : ∀ x ∈ cA c o ∪ cB c o, x ∉ b.1 ∪ b.2
  left : M.Matching (cA c o ∪ b.2)
  right : M.Matching (cB c o ∪ b.1)
  degrees : ∀ v, (M.deg (cA c o ∪ b.2) v : ℤ) - M.deg (cB c o ∪ b.1) v =
    ∑ q ∈ o.2, ((if v = q.1 then 1 else 0) - if v = q.2 then 1 else 0)

def At (o : Op M ι) (i : ι) : Prop := o.1.1 = i ∨ o.1.2 = i

def Free (o : Op M ι) (b : Finset M.Cell × Finset M.Cell) (v : M.Nam) : Prop := M.deg (b.1 ∪ b.2) v ≠ 0 ∧ ¬Imp c o v

def Lst (i : ι) (v : M.Nam) : Prop := ∃ k ∈ keys d l, JJ l k i ∧ Oth (c k) k.1.2 v

def good₂ (lam : ℕ) (o : Op M ι) (b : Finset M.Cell × Finset M.Cell) : Prop :=
  Real c o b ∧ (b.1 ∪ b.2).card ≤ lam ∧ (∀ i v, At o i → Free c o b v → v ∉ Bad U d l i ∧ ¬Lst d l c i v) ∧
    ∀ x ∈ b.1 ∪ b.2, x ∈ E ∧ x ∉ d.E₀ ∧ ∀ k ∈ keys d l, x ≠ c k

def conf₂ (o : Op M ι) (b : Finset M.Cell × Finset M.Cell) (o' : Op M ι) (b' : Finset M.Cell × Finset M.Cell) : Prop :=
  (∃ x, x ∈ b.1 ∪ b.2 ∧ x ∈ b'.1 ∪ b'.2) ∨ ∃ i v, At o i ∧ At o' i ∧ Free c o b v ∧ Free c o' b' v

/-- What is used about the list and the draw. -/
structure Ctx : Prop where
  row : ∀ o ∈ l, o.1.1 ≠ o.1.2
  ne : ∀ o ∈ l, o.2.Nonempty
  side : ∀ o ∈ l, ∀ q ∈ o.2, q.1.1 = q.2.1 ∧ q.1.1 ≠ 2
  diff : ∀ o ∈ l, ∀ q ∈ o.2, q.1 ≠ q.2
  diff' : ∀ o ∈ l, ∀ q ∈ o.2, ∀ q' ∈ o.2, q ≠ q' → q.1 ≠ q'.1 ∧ q.1 ≠ q'.2 ∧ q.2 ≠ q'.2
  label : ∀ o ∈ l, ∑ q ∈ o.2, (M.π q.1.2 - M.π q.2.2) = 0
  pos : ∀ o ∈ l, ∀ p, o.Pos p → p.2 ∉ U p.1 ∧ p.2 ∉ d.R p.1
  uniq : ∀ p j, ∀ o ∈ l, ∀ o' ∈ l, o.Pos p → o.Rows p.1 j → o'.Pos p → o'.Rows p.1 j → o = o'
  T_out : ∀ i, Disjoint (d.T i) (U i)
  disj : ∀ i, Disjoint (d.R i) (d.T i)
  vert : ∀ i, ∀ v ∈ d.T i, v.1 ≠ 2

end Defs

variable {E : Finset M.Cell} {U : ι → Finset M.Nam} {d : Draw M ι} {l : Finset (Op M ι)} {c : Key M ι → M.Cell}
variable {o : Op M ι}

theorem pos_fst {q : M.Nam × M.Nam} (h : q ∈ o.2) : o.Pos (o.1.1, q.1) := ⟨q, h, .inl rfl⟩
theorem pos_snd {q : M.Nam × M.Nam} (h : q ∈ o.2) : o.Pos (o.1.2, q.2) := ⟨q, h, .inr rfl⟩
theorem neg_fst {q : M.Nam × M.Nam} (h : q ∈ o.2) : o.Neg (o.1.1, q.2) := ⟨q, h, .inl rfl⟩
theorem neg_snd {q : M.Nam × M.Nam} (h : q ∈ o.2) : o.Neg (o.1.2, q.1) := ⟨q, h, .inr rfl⟩
theorem rows_fst : o.Rows o.1.1 o.1.2 := .inl rfl
theorem rows_snd : o.Rows o.1.2 o.1.1 := .inr rfl

theorem neg_of_pos {p : ι × M.Nam} {j : ι} (h : o.Pos p) (r : o.Rows p.1 j) : o.Neg (j, p.2) := by
  obtain ⟨q, hq, e | e⟩ := h <;> rcases r with r | r
  · rw [e]; exact ⟨q, hq, .inr (by rw [r])⟩
  · have : o.1.1 = j := by rw [r]
    have h2 : o.1.2 = p.1 := by rw [r]
    have h3 : p.1 = o.1.1 := by rw [e]
    have : o.1.2 = j := by rw [h2, h3, this]
    rw [e]; exact ⟨q, hq, .inr (by rw [this])⟩
  · have h1 : o.1.1 = p.1 := by rw [r]
    have h2 : o.1.2 = j := by rw [r]
    have h3 : p.1 = o.1.2 := by rw [e]
    rw [e]; exact ⟨q, hq, .inl (by rw [h1, h3, h2])⟩
  · rw [e]; exact ⟨q, hq, .inl (by rw [r])⟩

theorem mem_WW {i : ι} {v : M.Nam} :
    v ∈ WW d l i ↔ v ∈ d.T i ∨ (v ∈ d.R i ∧ v.1 ≠ 2) ∨ ∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v) := by simp [WW]

theorem mem_keys {k : Key M ι} : k ∈ keys d l ↔ k.1.2 ∈ d.T k.1.1 ∨ (k.2 = false ∧ ∃ o ∈ l, o.Pos k.1) := by simp [keys]

theorem key_pos (ho : o ∈ l) {p : ι × M.Nam} (h : o.Pos p) : ((p, false) : Key M ι) ∈ keys d l :=
  mem_keys.2 (.inr ⟨rfl, o, ho, h⟩)

theorem key_W {k : Key M ι} (h : k ∈ keys d l) : k.1.2 ∈ WW d l k.1.1 := by
  rcases mem_keys.1 h with h | ⟨_, o, ho, h⟩
  · exact mem_WW.2 (.inl h)
  · exact mem_WW.2 (.inr (.inr ⟨o, ho, .inl h⟩))

theorem JJ_self (k : Key M ι) : JJ l k k.1.1 := .inl rfl

/-- The names listed because of an initial cell of `o` are listed at both indices of `o`. -/
theorem JJ_at (ho : o ∈ l) {p : ι × M.Nam} (h : o.Pos p) {i : ι} (hi : At o i) : JJ l ((p, false) : Key M ι) i := by
  by_cases e : i = p.1
  · exact .inl e
  · refine .inr ⟨rfl, o, ho, h, ?_⟩
    obtain ⟨q, _, hp | hp⟩ := h
    · have a : p.1 = o.1.1 := by rw [hp]
      rcases hi with hi | hi
      · exact absurd (by rw [a, hi]) e
      · exact .inl (Prod.ext a.symm hi)
    · have a : p.1 = o.1.2 := by rw [hp]
      rcases hi with hi | hi
      · exact .inr (Prod.ext hi a.symm)
      · exact absurd (by rw [a, hi]) e

/-- An imposed name comes from an initial cell. -/
theorem imp_key (ho : o ∈ l) {v : M.Nam} (h : Imp c o v) :
    ∃ p, o.Pos p ∧ Oth (c (p, false)) p.2 v ∧ ((p, false) : Key M ι) ∈ keys d l ∧
      (p.1 = o.1.1 ∧ c (p, false) ∈ cA c o ∨ p.1 = o.1.2 ∧ c (p, false) ∈ cB c o) := by
  obtain ⟨q, hq, h | h⟩ := h
  · exact ⟨(o.1.1, q.1), pos_fst hq, h, key_pos ho (pos_fst hq), .inl ⟨rfl, mem_image_of_mem _ hq⟩⟩
  · exact ⟨(o.1.2, q.2), pos_snd hq, h, key_pos ho (pos_snd hq), .inr ⟨rfl, mem_image_of_mem _ hq⟩⟩

/-! ## The pieces -/

abbrev Piece (M : Model) (ι : Type) := Key M ι ⊕ (Op M ι × Bool)

noncomputable def pcs (d : Draw M ι) (l : Finset (Op M ι)) : Finset (Piece M ι) := (keys d l).disjSum (l ×ˢ univ)

def body (c : Key M ι → M.Cell) (g : Op M ι → Finset M.Cell × Finset M.Cell) : Piece M ι → Finset M.Cell
  | .inl k => {c k}
  | .inr (o, false) => (g o).2
  | .inr (o, true) => (g o).1

def own : Piece M ι → ι
  | .inl k => k.1.1
  | .inr (o, false) => o.1.1
  | .inr (o, true) => o.1.2

/-- The union of the pieces with owner `i`. -/
noncomputable def PP (d : Draw M ι) (l : Finset (Op M ι)) (c : Key M ι → M.Cell)
    (g : Op M ι → Finset M.Cell × Finset M.Cell) (f : Piece M ι → ι) (i : ι) : Finset M.Cell :=
  ((pcs d l).filter fun z => f z = i).biUnion (body c g)

theorem mem_pcs_inl {k : Key M ι} : (.inl k : Piece M ι) ∈ pcs d l ↔ k ∈ keys d l := by simp [pcs]

theorem mem_pcs_inr {b : Bool} : (.inr (o, b) : Piece M ι) ∈ pcs d l ↔ o ∈ l := by simp [pcs]

variable {g : Op M ι → Finset M.Cell × Finset M.Cell} {lam cap₁ cap₂ : ℕ}

theorem body_sub (o : Op M ι) (b : Bool) : body c g (.inr (o, b)) ⊆ (g o).1 ∪ (g o).2 := by
  cases b
  · exact subset_union_right
  · exact subset_union_left

variable (F₁ : Fam (good₁ E U d l) (conf₁ l) inc₁ cap₁ (keys d l) c)
  (F₂ : Fam (good₂ E U d l c lam) (conf₂ c) (fun o b v => Free c o b v) cap₂ l g)

include F₁ F₂

theorem c_inj {k k' : Key M ι} (h : k ∈ keys d l) (h' : k' ∈ keys d l) (e : c k = c k') : k = k' := by
  by_contra ne; exact F₁.conf k h k' h' ne (.inl e)

theorem body_disj : ∀ z ∈ pcs d l, ∀ z' ∈ pcs d l, z ≠ z' → Disjoint (body c g z) (body c g z') := by
  have kp : ∀ k ∈ keys d l, ∀ o ∈ l, ∀ b, Disjoint (body c g (.inl k)) (body c g (.inr (o, b))) := by
    intro k hk o ho b
    refine disjoint_singleton_left.2 fun h => ?_
    exact ((F₂.good o ho).2.2.2 _ (body_sub o b h)).2.2 k hk rfl
  intro z hz z' hz' ne
  rcases z with k | ⟨o, b⟩ <;> rcases z' with k' | ⟨o', b'⟩
  · refine disjoint_singleton.2 fun e => ne ?_
    rw [c_inj F₁ F₂ (mem_pcs_inl.1 hz) (mem_pcs_inl.1 hz') e]
  · exact kp k (mem_pcs_inl.1 hz) o' (mem_pcs_inr.1 hz') b'
  · exact (kp k' (mem_pcs_inl.1 hz') o (mem_pcs_inr.1 hz) b).symm
  · have ho := mem_pcs_inr.1 hz
    have ho' := mem_pcs_inr.1 hz'
    by_cases e : o = o'
    · subst e
      have dis := (F₂.good o ho).1.disj
      cases b <;> cases b'
      · exact absurd rfl ne
      · exact dis.symm
      · exact dis
      · exact absurd rfl ne
    · refine disjoint_left.2 fun x hx hx' => ?_
      exact F₂.conf o ho o' ho' e (.inl ⟨x, body_sub o b hx, body_sub o' b' hx'⟩)

theorem PP_disj (f : Piece M ι → ι) {i j : ι} (h : i ≠ j) : Disjoint (PP d l c g f i) (PP d l c g f j) := by
  refine (disjoint_biUnion_left _ _ _).2 fun z hz => (disjoint_biUnion_right _ _ _).2 fun z' hz' => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hz
  obtain ⟨h3, h4⟩ := mem_filter.1 hz'
  exact body_disj F₁ F₂ z h1 z' h3 fun e => h (by rw [← h2, ← h4, e])

omit F₁ F₂ in
theorem PP_union (f : Piece M ι → ι) : univ.biUnion (PP d l c g f) = (pcs d l).biUnion (body c g) := by
  ext x
  simp only [PP, mem_biUnion, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨i, z, ⟨h1, _⟩, h2⟩; exact ⟨z, h1, h2⟩
  · rintro ⟨z, h1, h2⟩; exact ⟨f z, z, ⟨h1, rfl⟩, h2⟩

theorem deg_PP (f : Piece M ι → ι) (i : ι) (v : M.Nam) :
    M.deg (PP d l c g f i) v = ∑ z ∈ pcs d l, if f z = i then M.deg (body c g z) v else 0 := by
  rw [deg_eq, PP, sum_biUnion]
  · rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs
    · rw [deg_eq]
    · rfl
  · intro z hz z' hz' ne
    exact body_disj F₁ F₂ z (mem_filter.1 hz).1 z' (mem_filter.1 hz').1 ne

/-! ## The modification -/

omit F₁ F₂

/-- The pieces of the class `o.1.1` which `o` moves. -/
noncomputable def gA (o : Op M ι) : Finset (Piece M ι) :=
  insert (.inr (o, false)) (o.2.image fun q => .inl ((o.1.1, q.1), false))

/-- The pieces of the class `o.1.2` which `o` moves. -/
noncomputable def gB (o : Op M ι) : Finset (Piece M ι) :=
  insert (.inr (o, true)) (o.2.image fun q => .inl ((o.1.2, q.2), false))

theorem gA_own {z : Piece M ι} (h : z ∈ gA o) : own z = o.1.1 := by
  rcases mem_insert.1 h with e | h
  · rw [e]; rfl
  · obtain ⟨q, _, rfl⟩ := mem_image.1 h; rfl

theorem gB_own {z : Piece M ι} (h : z ∈ gB o) : own z = o.1.2 := by
  rcases mem_insert.1 h with e | h
  · rw [e]; rfl
  · obtain ⟨q, _, rfl⟩ := mem_image.1 h; rfl

/-- A piece moved by `o` is a path of `o`, or the first cell of a place which `o` uses positively. -/
theorem gAB_cases {z : Piece M ι} (h : z ∈ gA o ∨ z ∈ gB o) : (∃ b, z = .inr (o, b)) ∨ ∃ p, z = .inl (p, false) ∧ o.Pos p := by
  rcases h with h | h <;> rcases mem_insert.1 h with e | h
  · exact .inl ⟨_, e⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 h; exact .inr ⟨_, rfl, pos_fst hq⟩
  · exact .inl ⟨_, e⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 h; exact .inr ⟨_, rfl, pos_snd hq⟩

theorem gAB_pcs (ho : o ∈ l) {z : Piece M ι} (h : z ∈ gA o ∨ z ∈ gB o) : z ∈ pcs d l := by
  rcases gAB_cases h with ⟨b, rfl⟩ | ⟨p, rfl, hp⟩
  · exact mem_pcs_inr.2 ho
  · exact mem_pcs_inl.2 (key_pos ho hp)

/-- In a clean list, a piece is moved by at most one operation. -/
theorem gAB_unique {S : Finset (Op M ι)} (cl : OpClean S) {o o' : Op M ι} (ho : o ∈ S) (ho' : o' ∈ S) {z : Piece M ι}
    (h : z ∈ gA o ∨ z ∈ gB o) (h' : z ∈ gA o' ∨ z ∈ gB o') : o = o' := by
  rcases gAB_cases h with ⟨b, rfl⟩ | ⟨p, rfl, hp⟩ <;> rcases gAB_cases h' with ⟨b', e⟩ | ⟨p', e, hp'⟩
  · exact congrArg Prod.fst (Sum.inr.inj e)
  · exact absurd e (by simp)
  · exact absurd e (by simp)
  · have : p = p' := congrArg Prod.fst (Sum.inl.inj e)
    subst this
    exact card_le_one.1 (cl p).1 o (mem_filter.2 ⟨ho, hp⟩) o' (mem_filter.2 ⟨ho', hp'⟩)

/-- The new owners. -/
noncomputable def own' (S : Finset (Op M ι)) (z : Piece M ι) : ι :=
  if h : ∃ o ∈ S, z ∈ gA o then h.choose.1.2 else if h : ∃ o ∈ S, z ∈ gB o then h.choose.1.1 else own z

theorem own_change {S : Finset (Op M ι)} (cl : OpClean S) (row : ∀ o ∈ S, o.1.1 ≠ o.1.2) (z : Piece M ι) (i : ι) :
    ((if own' S z = i then 1 else 0) - (if own z = i then 1 else 0) : ℤ) =
      ∑ o ∈ S, ((if z ∈ gA o then 1 else 0) - if z ∈ gB o then 1 else 0) *
        ((if o.1.2 = i then 1 else 0) - if o.1.1 = i then 1 else 0) := by
  by_cases hA : ∃ o ∈ S, z ∈ gA o
  · have e : own' S z = hA.choose.1.2 := by unfold own'; rw [dif_pos hA]
    obtain ⟨h1, h2⟩ := hA.choose_spec
    generalize hA.choose = o at *
    have nB : z ∉ gB o := fun h => row o h1 (by rw [← gA_own h2, gB_own h])
    rw [e, gA_own h2, sum_eq_single_of_mem o h1]
    · rw [if_pos h2, if_neg nB]; ring
    · intro o' ho' ne
      rw [if_neg fun h => ne (gAB_unique cl ho' h1 (.inl h) (.inl h2)),
        if_neg fun h => ne (gAB_unique cl ho' h1 (.inr h) (.inl h2))]
      ring
  · by_cases hB : ∃ o ∈ S, z ∈ gB o
    · have e : own' S z = hB.choose.1.1 := by unfold own'; rw [dif_neg hA, dif_pos hB]
      obtain ⟨h1, h2⟩ := hB.choose_spec
      generalize hB.choose = o at *
      rw [e, gB_own h2, sum_eq_single_of_mem o h1]
      · rw [if_neg fun h => hA ⟨o, h1, h⟩, if_pos h2]; ring
      · intro o' ho' ne
        rw [if_neg fun h => hA ⟨o', ho', h⟩, if_neg fun h => ne (gAB_unique cl ho' h1 (.inr h) (.inr h2))]
        ring
    · have e : own' S z = own z := by unfold own'; rw [dif_neg hA, dif_neg hB]
      rw [e, sub_self]
      refine (sum_eq_zero fun o ho => ?_).symm
      rw [if_neg fun h => hA ⟨o, ho, h⟩, if_neg fun h => hB ⟨o, ho, h⟩]; ring

include F₁ F₂

theorem deg_gA (ho : o ∈ l) (v : M.Nam) :
    ∑ z ∈ pcs d l, (if z ∈ gA o then (M.deg (body c g z) v : ℤ) else 0) = M.deg (cA c o ∪ (g o).2) v := by
  rw [← sum_filter, show (pcs d l).filter (fun z => z ∈ gA o) = gA o from by
    ext z; exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨gAB_pcs ho (.inl h), h⟩⟩]
  have dis : Disjoint (cA c o) (g o).2 := by
    refine disjoint_left.2 fun x hx hx' => ?_
    exact (F₂.good o ho).1.fresh x (mem_union_left _ hx) (mem_union_right _ hx')
  rw [deg_union dis, gA, sum_insert (by simp)]
  have : (M.deg (cA c o) v : ℤ) = ∑ z ∈ o.2.image fun q => (.inl ((o.1.1, q.1), false) : Piece M ι), (M.deg (body c g z) v : ℤ) := by
    have e : cA c o = (o.2.image fun q => (.inl ((o.1.1, q.1), false) : Piece M ι)).biUnion (body c g) := by
      ext x
      constructor
      · intro h
        obtain ⟨q, hq, rfl⟩ := mem_image.1 h
        exact mem_biUnion.2 ⟨_, mem_image_of_mem _ hq, mem_singleton_self _⟩
      · intro h
        obtain ⟨z, hz, hx⟩ := mem_biUnion.1 h
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
        exact mem_image.2 ⟨q, hq, (mem_singleton.1 hx).symm⟩
    rw [e, deg_eq, sum_biUnion]
    · push_cast
      refine sum_congr rfl fun z _ => ?_
      rw [deg_eq]; push_cast; rfl
    · intro z hz z' hz' ne
      exact body_disj F₁ F₂ z (gAB_pcs ho (.inl (mem_insert_of_mem hz))) z' (gAB_pcs ho (.inl (mem_insert_of_mem hz'))) ne
  rw [← this]; push_cast; simp only [body]; ring

theorem deg_gB (ho : o ∈ l) (v : M.Nam) :
    ∑ z ∈ pcs d l, (if z ∈ gB o then (M.deg (body c g z) v : ℤ) else 0) = M.deg (cB c o ∪ (g o).1) v := by
  rw [← sum_filter, show (pcs d l).filter (fun z => z ∈ gB o) = gB o from by
    ext z; exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨gAB_pcs ho (.inr h), h⟩⟩]
  have dis : Disjoint (cB c o) (g o).1 := by
    refine disjoint_left.2 fun x hx hx' => ?_
    exact (F₂.good o ho).1.fresh x (mem_union_right _ hx) (mem_union_left _ hx')
  rw [deg_union dis, gB, sum_insert (by simp)]
  have : (M.deg (cB c o) v : ℤ) = ∑ z ∈ o.2.image fun q => (.inl ((o.1.2, q.2), false) : Piece M ι), (M.deg (body c g z) v : ℤ) := by
    have e : cB c o = (o.2.image fun q => (.inl ((o.1.2, q.2), false) : Piece M ι)).biUnion (body c g) := by
      ext x
      constructor
      · intro h
        obtain ⟨q, hq, rfl⟩ := mem_image.1 h
        exact mem_biUnion.2 ⟨_, mem_image_of_mem _ hq, mem_singleton_self _⟩
      · intro h
        obtain ⟨z, hz, hx⟩ := mem_biUnion.1 h
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
        exact mem_image.2 ⟨q, hq, (mem_singleton.1 hx).symm⟩
    rw [e, deg_eq, sum_biUnion]
    · push_cast
      refine sum_congr rfl fun z _ => ?_
      rw [deg_eq]; push_cast; rfl
    · intro z hz z' hz' ne
      exact body_disj F₁ F₂ z (gAB_pcs ho (.inr (mem_insert_of_mem hz))) z' (gAB_pcs ho (.inr (mem_insert_of_mem hz'))) ne
  rw [← this]; push_cast; simp only [body]; ring

/-- **The modification**: the owners `own' S` realise `-∑ ent`. -/
theorem swap {S : Finset (Op M ι)} (hS : S ⊆ l) (cl : OpClean S) (row : ∀ o ∈ l, o.1.1 ≠ o.1.2) (i : ι) (v : M.Nam) :
    (M.deg (PP d l c g (own' S) i) v : ℤ) = M.deg (PP d l c g own i) v - ∑ o ∈ S, o.ent (i, v) := by
  have h1 : ∀ f : Piece M ι → ι, (M.deg (PP d l c g f i) v : ℤ) =
      ∑ z ∈ pcs d l, (if f z = i then 1 else 0) * (M.deg (body c g z) v : ℤ) := by
    intro f
    rw [deg_PP F₁ F₂]; push_cast
    exact sum_congr rfl fun z _ => by split_ifs <;> simp
  have h2 : (M.deg (PP d l c g (own' S) i) v : ℤ) - M.deg (PP d l c g own i) v = -∑ o ∈ S, o.ent (i, v) := by
    rw [h1, h1, ← sum_sub_distrib]
    simp only [← sub_mul, own_change cl fun o ho => row o (hS ho), sum_mul]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun o ho => ?_
    have e : ∀ z : Piece M ι, (((if z ∈ gA o then 1 else 0) - if z ∈ gB o then 1 else 0) *
        ((if o.1.2 = i then 1 else 0) - if o.1.1 = i then 1 else 0)) * (M.deg (body c g z) v : ℤ) =
        ((if o.1.2 = i then 1 else 0) - if o.1.1 = i then 1 else 0) *
          ((if z ∈ gA o then (M.deg (body c g z) v : ℤ) else 0) - if z ∈ gB o then (M.deg (body c g z) v : ℤ) else 0) := by
      intro z; split_ifs <;> ring
    simp only [e]
    rw [← mul_sum, sum_sub_distrib, deg_gA F₁ F₂ (hS ho), deg_gB F₁ F₂ (hS ho), (F₂.good o (hS ho)).1.degrees v]
    unfold Op.ent
    simp only [eq_comm (a := i)]
    ring
  linarith

end Groups.Inst
