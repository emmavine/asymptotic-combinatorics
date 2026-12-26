module

public import Resolutions.Install.Tools

/-!
# The installed sets and their modification

`c k`: the initial blocks, one for each place used positively by a balanced operation and a second one for the places of `T i`. `g o`:
the blocks of the exchange of the operation `o`. The moved blocks `x.2`. The sets `P i` are unions of *pieces*; a modification only
changes the owners of some pieces.
-/

@[expose] public section

namespace Resolutions.Inst

open Finset
open Groups.Inst (Fam)
open scoped Classical

variable {W ι : Type} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

/-- A place `(i, x)`; `true` for the second block of a place of `T i`. -/
abbrev Key (W ι : Type) := (ι × W) × Bool

section Defs

variable (E : Finset (Finset W)) (U : ι → Finset W) (d : Draw W ι) (mv : Finset (Move W ι)) (l : Finset (Op W ι))

/-- The points which are used at the index `i`. -/
noncomputable def WW (i : ι) : Finset W :=
  univ.filter fun v => v ∈ d.T i ∨ v ∈ d.R i ∨ (∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)) ∨ ∃ x ∈ mv, x.Pos (i, v) ∨ x.Neg (i, v)

noncomputable def keys : Finset (Key W ι) :=
  univ.filter fun k => k.1.2 ∈ d.T k.1.1 ∨ (k.2 = false ∧ ∃ o ∈ l, o.Pos k.1)

/-- The indices at which the points of the block of `k` are listed. -/
def JJ (k : Key W ι) (j : ι) : Prop := j = k.1.1 ∨ (k.2 = false ∧ ∃ o ∈ l, o.Pos k.1 ∧ o.Rows k.1.1 j)

noncomputable def Bad (j : ι) : Finset W := U j ∪ d.R j ∪ WW d mv l j

/-- The blocks which are reserved or moved. -/
noncomputable def Rs : Finset (Finset W) := d.E₀ ∪ mv.image Prod.snd

/-! Conditions for the initial blocks. -/

def good₁ (k : Key W ι) (b : Finset W) : Prop :=
  k.1.2 ∈ b ∧ b ∈ E ∧ b ∉ Rs d mv ∧ ∀ j v, JJ l k j → Oth b k.1.2 v → v ∉ Bad U d mv l j

def conf₁ (k : Key W ι) (b : Finset W) (k' : Key W ι) (b' : Finset W) : Prop :=
  b = b' ∨ ∃ j v, JJ l k j ∧ JJ l k' j ∧ Oth b k.1.2 v ∧ Oth b' k'.1.2 v

def inc₁ (k : Key W ι) (b : Finset W) (v : W) : Prop := Oth b k.1.2 v

/-! Conditions for the exchanges. -/

variable (c : Key W ι → Finset W)

noncomputable def cA (o : Op W ι) : Finset (Finset W) := o.2.image fun q => c ((o.1.1, q.1), false)
noncomputable def cB (o : Op W ι) : Finset (Finset W) := o.2.image fun q => c ((o.1.2, q.2), false)

/-- The points of the initial blocks of `o`, except for the points `x_l`, `y_l` of the operation. -/
def Imp (o : Op W ι) (v : W) : Prop := ∃ q ∈ o.2, Oth (c ((o.1.1, q.1), false)) q.1 v ∨ Oth (c ((o.1.2, q.2), false)) q.2 v

/-- The blocks `b = (O, I)` realise the operation `o`. -/
structure Real (o : Op W ι) (b : Finset (Finset W) × Finset (Finset W)) : Prop where
  sub : b.1 ∪ b.2 ⊆ E
  disj : Disjoint b.1 b.2
  fresh : ∀ x ∈ cA c o ∪ cB c o, x ∉ b.1 ∪ b.2
  left : Matching (cA c o ∪ b.2)
  right : Matching (cB c o ∪ b.1)
  degrees : ∀ v, (deg (cA c o ∪ b.2) v : ℤ) - deg (cB c o ∪ b.1) v =
    ∑ q ∈ o.2, ((if v = q.1 then 1 else 0) - if v = q.2 then 1 else 0)

def At (o : Op W ι) (i : ι) : Prop := o.1.1 = i ∨ o.1.2 = i

def Free (o : Op W ι) (b : Finset (Finset W) × Finset (Finset W)) (v : W) : Prop := deg (b.1 ∪ b.2) v ≠ 0 ∧ ¬Imp c o v

def Lst (i : ι) (v : W) : Prop := ∃ k ∈ keys d l, JJ l k i ∧ Oth (c k) k.1.2 v

def good₂ (lam : ℕ) (o : Op W ι) (b : Finset (Finset W) × Finset (Finset W)) : Prop :=
  Real E c o b ∧ (b.1 ∪ b.2).card ≤ lam ∧ (∀ i v, At o i → Free c o b v → v ∉ Bad U d mv l i ∧ ¬Lst d l c i v) ∧
    ∀ x ∈ b.1 ∪ b.2, x ∉ Rs d mv ∧ ∀ k ∈ keys d l, x ≠ c k

def conf₂ (o : Op W ι) (b : Finset (Finset W) × Finset (Finset W)) (o' : Op W ι) (b' : Finset (Finset W) × Finset (Finset W)) : Prop :=
  (∃ x, x ∈ b.1 ∪ b.2 ∧ x ∈ b'.1 ∪ b'.2) ∨ ∃ i v, At o i ∧ At o' i ∧ Free c o b v ∧ Free c o' b' v

/-- What is used about the list and the draw. -/
structure Ctx : Prop where
  geo : Geo E
  row : ∀ o ∈ l, o.1.1 ≠ o.1.2
  ne : ∀ o ∈ l, o.2.Nonempty
  diff : ∀ o ∈ l, ∀ q ∈ o.2, q.1 ≠ q.2
  diff' : ∀ o ∈ l, ∀ q ∈ o.2, ∀ q' ∈ o.2, q ≠ q' → q.1 ≠ q'.1 ∧ q.1 ≠ q'.2 ∧ q.2 ≠ q'.2
  pos : ∀ o ∈ l, ∀ p, o.Pos p → p.2 ∉ U p.1 ∧ p.2 ∉ d.R p.1
  uniq : ∀ p j, ∀ o ∈ l, ∀ o' ∈ l, o.Pos p → o.Rows p.1 j → o'.Pos p → o'.Rows p.1 j → o = o'
  T_out : ∀ i, Disjoint (d.T i) (U i)
  disj : ∀ i, Disjoint (d.R i) (d.T i)
  m_row : ∀ x ∈ mv, x.1.1 ≠ x.1.2
  m_block : ∀ x ∈ mv, x.2 ∈ E ∧ x.2 ∉ d.E₀
  m_inj : ∀ x ∈ mv, ∀ y ∈ mv, x.2 = y.2 → x = y
  m_out : ∀ x ∈ mv, ∀ p, x.Pos p → p.2 ∉ U p.1 ∧ p.2 ∉ d.R p.1 ∧ p.2 ∉ d.T p.1
  m_one : ∀ x ∈ mv, ∀ y ∈ mv, ∀ p, x.Pos p → y.Pos p → x = y
  apart : ∀ x ∈ mv, ∀ o ∈ l, ∀ p, x.Pos p → ¬o.Pos p

end Defs

variable {E : Finset (Finset W)} {U : ι → Finset W} {d : Draw W ι} {mv : Finset (Move W ι)} {l : Finset (Op W ι)}
variable {c : Key W ι → Finset W} {o : Op W ι}

omit [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] in
theorem pos_fst {q : W × W} (h : q ∈ o.2) : o.Pos (o.1.1, q.1) := ⟨q, h, .inl rfl⟩
omit [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] in
theorem pos_snd {q : W × W} (h : q ∈ o.2) : o.Pos (o.1.2, q.2) := ⟨q, h, .inr rfl⟩

omit [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] in
theorem neg_of_pos {p : ι × W} {j : ι} (h : o.Pos p) (r : o.Rows p.1 j) : o.Neg (j, p.2) := by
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

theorem mem_WW {i : ι} {v : W} : v ∈ WW d mv l i ↔
    v ∈ d.T i ∨ v ∈ d.R i ∨ (∃ o ∈ l, o.Pos (i, v) ∨ o.Neg (i, v)) ∨ ∃ x ∈ mv, x.Pos (i, v) ∨ x.Neg (i, v) := by simp [WW]

theorem mem_keys {k : Key W ι} : k ∈ keys d l ↔ k.1.2 ∈ d.T k.1.1 ∨ (k.2 = false ∧ ∃ o ∈ l, o.Pos k.1) := by simp [keys]

theorem key_pos (ho : o ∈ l) {p : ι × W} (h : o.Pos p) : ((p, false) : Key W ι) ∈ keys d l :=
  mem_keys.2 (.inr ⟨rfl, o, ho, h⟩)

theorem key_W {k : Key W ι} (h : k ∈ keys d l) : k.1.2 ∈ WW d mv l k.1.1 := by
  rcases mem_keys.1 h with h | ⟨_, o, ho, h⟩
  · exact mem_WW.2 (.inl h)
  · exact mem_WW.2 (.inr (.inr (.inl ⟨o, ho, .inl h⟩)))

omit [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] in
theorem JJ_self (k : Key W ι) : JJ l k k.1.1 := .inl rfl

omit [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] in
/-- The points listed because of an initial block of `o` are listed at both indices of `o`. -/
theorem JJ_at (ho : o ∈ l) {p : ι × W} (h : o.Pos p) {i : ι} (hi : At o i) : JJ l ((p, false) : Key W ι) i := by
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

/-- An imposed point comes from an initial block. -/
theorem imp_key (ho : o ∈ l) {v : W} (h : Imp c o v) :
    ∃ p, o.Pos p ∧ Oth (c (p, false)) p.2 v ∧ ((p, false) : Key W ι) ∈ keys d l ∧
      (p.1 = o.1.1 ∧ c (p, false) ∈ cA c o ∨ p.1 = o.1.2 ∧ c (p, false) ∈ cB c o) := by
  obtain ⟨q, hq, h | h⟩ := h
  · exact ⟨(o.1.1, q.1), pos_fst hq, h, key_pos ho (pos_fst hq), .inl ⟨rfl, mem_image_of_mem _ hq⟩⟩
  · exact ⟨(o.1.2, q.2), pos_snd hq, h, key_pos ho (pos_snd hq), .inr ⟨rfl, mem_image_of_mem _ hq⟩⟩

/-! ## The pieces -/

abbrev Piece (W ι : Type) := Key W ι ⊕ ((Op W ι × Bool) ⊕ Move W ι)

noncomputable def pcs (d : Draw W ι) (mv : Finset (Move W ι)) (l : Finset (Op W ι)) : Finset (Piece W ι) :=
  (keys d l).disjSum ((l ×ˢ univ).disjSum mv)

def body (c : Key W ι → Finset W) (g : Op W ι → Finset (Finset W) × Finset (Finset W)) : Piece W ι → Finset (Finset W)
  | .inl k => {c k}
  | .inr (.inl (o, false)) => (g o).2
  | .inr (.inl (o, true)) => (g o).1
  | .inr (.inr x) => {x.2}

def own : Piece W ι → ι
  | .inl k => k.1.1
  | .inr (.inl (o, false)) => o.1.1
  | .inr (.inl (o, true)) => o.1.2
  | .inr (.inr x) => x.1.1

/-- The union of the pieces with owner `i`. -/
noncomputable def PP (d : Draw W ι) (mv : Finset (Move W ι)) (l : Finset (Op W ι)) (c : Key W ι → Finset W)
    (g : Op W ι → Finset (Finset W) × Finset (Finset W)) (f : Piece W ι → ι) (i : ι) : Finset (Finset W) :=
  ((pcs d mv l).filter fun z => f z = i).biUnion (body c g)

theorem mem_pcs_key {k : Key W ι} : (.inl k : Piece W ι) ∈ pcs d mv l ↔ k ∈ keys d l := by simp [pcs]

theorem mem_pcs_op {b : Bool} : (.inr (.inl (o, b)) : Piece W ι) ∈ pcs d mv l ↔ o ∈ l := by simp [pcs]

theorem mem_pcs_mv {x : Move W ι} : (.inr (.inr x) : Piece W ι) ∈ pcs d mv l ↔ x ∈ mv := by simp [pcs]

variable {g : Op W ι → Finset (Finset W) × Finset (Finset W)} {lam cap₁ cap₂ : ℕ}

omit [Fintype W] [Fintype ι] [DecidableEq ι] in
theorem body_sub (o : Op W ι) (b : Bool) : body c g (.inr (.inl (o, b))) ⊆ (g o).1 ∪ (g o).2 := by
  cases b
  · exact subset_union_right
  · exact subset_union_left

theorem mv_Rs {x : Move W ι} (h : x ∈ mv) : x.2 ∈ Rs d mv := mem_union_right _ (mem_image_of_mem _ h)

variable (X : Ctx E U d mv l) (F₁ : Fam (good₁ E U d mv l) (conf₁ l) inc₁ cap₁ (keys d l) c)
  (F₂ : Fam (good₂ E U d mv l c lam) (conf₂ c) (fun o b v => Free c o b v) cap₂ l g)

include X F₁ F₂

omit X F₂ in
theorem c_inj {k k' : Key W ι} (h : k ∈ keys d l) (h' : k' ∈ keys d l) (e : c k = c k') : k = k' := by
  by_contra ne; exact F₁.conf k h k' h' ne (.inl e)

theorem body_disj : ∀ z ∈ pcs d mv l, ∀ z' ∈ pcs d mv l, z ≠ z' → Disjoint (body c g z) (body c g z') := by
  have kp : ∀ k ∈ keys d l, ∀ o ∈ l, ∀ b, Disjoint (body c g (.inl k)) (body c g (.inr (.inl (o, b)))) := by
    intro k hk o ho b
    refine disjoint_singleton_left.2 fun h => ?_
    exact ((F₂.good o ho).2.2.2 _ (body_sub o b h)).2 k hk rfl
  have km : ∀ k ∈ keys d l, ∀ x ∈ mv, Disjoint (body c g (.inl k)) (body c g (.inr (.inr x))) := by
    intro k hk x hx
    refine disjoint_singleton.2 fun e => (F₁.good k hk).2.2.1 ?_
    rw [e]; exact mv_Rs hx
  have pm : ∀ o ∈ l, ∀ b, ∀ x ∈ mv, Disjoint (body c g (.inr (.inl (o, b)))) (body c g (.inr (.inr x))) := by
    intro o ho b x hx
    refine disjoint_singleton_right.2 fun h => ?_
    exact ((F₂.good o ho).2.2.2 _ (body_sub o b h)).1 (mv_Rs hx)
  intro z hz z' hz' ne
  rcases z with k | ⟨o, b⟩ | x <;> rcases z' with k' | ⟨o', b'⟩ | x'
  · refine disjoint_singleton.2 fun e => ne ?_
    rw [c_inj F₁ (mem_pcs_key.1 hz) (mem_pcs_key.1 hz') e]
  · exact kp k (mem_pcs_key.1 hz) o' (mem_pcs_op.1 hz') b'
  · exact km k (mem_pcs_key.1 hz) x' (mem_pcs_mv.1 hz')
  · exact (kp k' (mem_pcs_key.1 hz') o (mem_pcs_op.1 hz) b).symm
  · have ho := mem_pcs_op.1 hz
    have ho' := mem_pcs_op.1 hz'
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
  · exact pm o (mem_pcs_op.1 hz) b x' (mem_pcs_mv.1 hz')
  · exact (km k' (mem_pcs_key.1 hz') x (mem_pcs_mv.1 hz)).symm
  · exact (pm o' (mem_pcs_op.1 hz') b' x (mem_pcs_mv.1 hz)).symm
  · refine disjoint_singleton.2 fun e => ne ?_
    rw [X.m_inj x (mem_pcs_mv.1 hz) x' (mem_pcs_mv.1 hz') e]

theorem PP_disj (f : Piece W ι → ι) {i j : ι} (h : i ≠ j) : Disjoint (PP d mv l c g f i) (PP d mv l c g f j) := by
  refine (disjoint_biUnion_left _ _ _).2 fun z hz => (disjoint_biUnion_right _ _ _).2 fun z' hz' => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hz
  obtain ⟨h3, h4⟩ := mem_filter.1 hz'
  exact body_disj X F₁ F₂ z h1 z' h3 fun e => h (by rw [← h2, ← h4, e])

omit X F₁ F₂ in
theorem PP_union (f : Piece W ι → ι) : univ.biUnion (PP d mv l c g f) = (pcs d mv l).biUnion (body c g) := by
  ext x
  simp only [PP, mem_biUnion, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨i, z, ⟨h1, _⟩, h2⟩; exact ⟨z, h1, h2⟩
  · rintro ⟨z, h1, h2⟩; exact ⟨f z, z, ⟨h1, rfl⟩, h2⟩

theorem deg_PP (f : Piece W ι → ι) (i : ι) (v : W) :
    deg (PP d mv l c g f i) v = ∑ z ∈ pcs d mv l, if f z = i then deg (body c g z) v else 0 := by
  rw [deg_eq, PP, sum_biUnion]
  · rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs
    · rw [deg_eq]
    · rfl
  · intro z hz z' hz' ne
    exact body_disj X F₁ F₂ z (mem_filter.1 hz).1 z' (mem_filter.1 hz').1 ne

/-! ## The modification -/

omit X F₁ F₂

/-- A correction: a balanced operation or a move. -/
abbrev Cr (W ι : Type) := Op W ι ⊕ Move W ι

def r1 : Cr W ι → ι
  | .inl o => o.1.1
  | .inr x => x.1.1

def r2 : Cr W ι → ι
  | .inl o => o.1.2
  | .inr x => x.1.2

def cent : Cr W ι → ι × W → ℤ
  | .inl o => o.ent
  | .inr x => x.ent

/-- The pieces of the class `r1 κ` which `κ` moves. -/
noncomputable def gA : Cr W ι → Finset (Piece W ι)
  | .inl o => insert (.inr (.inl (o, false))) (o.2.image fun q => .inl ((o.1.1, q.1), false))
  | .inr x => {.inr (.inr x)}

/-- The pieces of the class `r2 κ` which `κ` moves. -/
noncomputable def gB : Cr W ι → Finset (Piece W ι)
  | .inl o => insert (.inr (.inl (o, true))) (o.2.image fun q => .inl ((o.1.2, q.2), false))
  | .inr _ => ∅

theorem gA_own {κ : Cr W ι} {z : Piece W ι} (h : z ∈ gA κ) : own z = r1 κ := by
  rcases κ with o | x
  · rcases mem_insert.1 h with e | h
    · rw [e]; rfl
    · obtain ⟨q, _, rfl⟩ := mem_image.1 h; rfl
  · rw [mem_singleton.1 h]; rfl

theorem gB_own {κ : Cr W ι} {z : Piece W ι} (h : z ∈ gB κ) : own z = r2 κ := by
  rcases κ with o | x
  · rcases mem_insert.1 h with e | h
    · rw [e]; rfl
    · obtain ⟨q, _, rfl⟩ := mem_image.1 h; rfl
  · exact absurd h (notMem_empty _)

/-- A piece moved by `κ` is an exchange or the block of `κ`, or the first block of a place which `κ` uses positively. -/
theorem gAB_cases {κ : Cr W ι} {z : Piece W ι} (h : z ∈ gA κ ∨ z ∈ gB κ) :
    (∃ o b, κ = .inl o ∧ z = .inr (.inl (o, b))) ∨ (∃ o p, κ = .inl o ∧ z = .inl (p, false) ∧ o.Pos p) ∨
      ∃ x, κ = .inr x ∧ z = .inr (.inr x) := by
  rcases κ with o | x
  · rcases h with h | h <;> rcases mem_insert.1 h with e | h
    · exact .inl ⟨o, _, rfl, e⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 h; exact .inr (.inl ⟨o, _, rfl, rfl, pos_fst hq⟩)
    · exact .inl ⟨o, _, rfl, e⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 h; exact .inr (.inl ⟨o, _, rfl, rfl, pos_snd hq⟩)
  · rcases h with h | h
    · exact .inr (.inr ⟨x, rfl, mem_singleton.1 h⟩)
    · exact absurd h (notMem_empty _)

/-- The corrections of the list. -/
noncomputable def crs (mv : Finset (Move W ι)) (l : Finset (Op W ι)) : Finset (Cr W ι) := l.disjSum mv

theorem gAB_pcs {κ : Cr W ι} (hκ : κ ∈ crs mv l) {z : Piece W ι} (h : z ∈ gA κ ∨ z ∈ gB κ) : z ∈ pcs d mv l := by
  rcases gAB_cases h with ⟨o, b, rfl, rfl⟩ | ⟨o, p, rfl, rfl, hp⟩ | ⟨x, rfl, rfl⟩
  · exact mem_pcs_op.2 (inl_mem_disjSum.1 hκ)
  · exact mem_pcs_key.2 (key_pos (inl_mem_disjSum.1 hκ) hp)
  · exact mem_pcs_mv.2 (inr_mem_disjSum.1 hκ)

/-- No place is used positively by two operations. -/
def Cl (S : Finset (Cr W ι)) : Prop := ∀ p, ∀ o o' : Op W ι, .inl o ∈ S → .inl o' ∈ S → o.Pos p → o'.Pos p → o = o'

/-- In a clean list, a piece is moved by at most one correction. -/
theorem gAB_unique {S : Finset (Cr W ι)} (cl : Cl S) {κ κ' : Cr W ι} (hκ : κ ∈ S) (hκ' : κ' ∈ S) {z : Piece W ι}
    (h : z ∈ gA κ ∨ z ∈ gB κ) (h' : z ∈ gA κ' ∨ z ∈ gB κ') : κ = κ' := by
  rcases gAB_cases h with ⟨o, b, rfl, rfl⟩ | ⟨o, p, rfl, rfl, hp⟩ | ⟨x, rfl, rfl⟩ <;>
    rcases gAB_cases h' with ⟨o', b', rfl, e⟩ | ⟨o', p', rfl, e, hp'⟩ | ⟨x', rfl, e⟩
  · have : o = o' := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj e))
    rw [this]
  · exact absurd e (by simp)
  · exact absurd e (by simp)
  · exact absurd e (by simp)
  · have : p = p' := congrArg Prod.fst (Sum.inl.inj e)
    subst this
    rw [cl p o o' hκ hκ' hp hp']
  · exact absurd e (by simp)
  · exact absurd e (by simp)
  · exact absurd e (by simp)
  · rw [Sum.inr.inj (Sum.inr.inj e)]

/-- The new owners. -/
noncomputable def own' (S : Finset (Cr W ι)) (z : Piece W ι) : ι :=
  if h : ∃ κ ∈ S, z ∈ gA κ then r2 h.choose else if h : ∃ κ ∈ S, z ∈ gB κ then r1 h.choose else own z

theorem own_change {S : Finset (Cr W ι)} (cl : Cl S) (row : ∀ κ ∈ S, r1 κ ≠ r2 κ) (z : Piece W ι) (i : ι) :
    ((if own' S z = i then 1 else 0) - (if own z = i then 1 else 0) : ℤ) =
      ∑ κ ∈ S, ((if z ∈ gA κ then 1 else 0) - if z ∈ gB κ then 1 else 0) *
        ((if r2 κ = i then 1 else 0) - if r1 κ = i then 1 else 0) := by
  by_cases hA : ∃ κ ∈ S, z ∈ gA κ
  · have e : own' S z = r2 hA.choose := by unfold own'; rw [dif_pos hA]
    obtain ⟨h1, h2⟩ := hA.choose_spec
    generalize hA.choose = κ at *
    have nB : z ∉ gB κ := fun h => row κ h1 (by rw [← gA_own h2, gB_own h])
    rw [e, gA_own h2, sum_eq_single_of_mem κ h1]
    · rw [if_pos h2, if_neg nB]; ring
    · intro κ' hκ' ne
      rw [if_neg fun h => ne (gAB_unique cl hκ' h1 (.inl h) (.inl h2)),
        if_neg fun h => ne (gAB_unique cl hκ' h1 (.inr h) (.inl h2))]
      ring
  · by_cases hB : ∃ κ ∈ S, z ∈ gB κ
    · have e : own' S z = r1 hB.choose := by unfold own'; rw [dif_neg hA, dif_pos hB]
      obtain ⟨h1, h2⟩ := hB.choose_spec
      generalize hB.choose = κ at *
      rw [e, gB_own h2, sum_eq_single_of_mem κ h1]
      · rw [if_neg fun h => hA ⟨κ, h1, h⟩, if_pos h2]; ring
      · intro κ' hκ' ne
        rw [if_neg fun h => hA ⟨κ', hκ', h⟩, if_neg fun h => ne (gAB_unique cl hκ' h1 (.inr h) (.inr h2))]
        ring
    · have e : own' S z = own z := by unfold own'; rw [dif_neg hA, dif_neg hB]
      rw [e, sub_self]
      refine (sum_eq_zero fun κ hκ => ?_).symm
      rw [if_neg fun h => hA ⟨κ, hκ, h⟩, if_neg fun h => hB ⟨κ, hκ, h⟩]; ring

include X F₁ F₂

/-- The degrees of a set of first blocks. -/
theorem deg_firsts (ho : o ∈ l) (f : W × W → ι × W) (hf : ∀ q ∈ o.2, o.Pos (f q)) (v : W) :
    (deg (o.2.image fun q => c (f q, false)) v : ℤ) =
      ∑ z ∈ o.2.image fun q => (.inl (f q, false) : Piece W ι), (deg (body c g z) v : ℤ) := by
  have e : (o.2.image fun q => c (f q, false)) = (o.2.image fun q => (.inl (f q, false) : Piece W ι)).biUnion (body c g) := by
    ext x
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      exact mem_biUnion.2 ⟨_, mem_image_of_mem _ hq, mem_singleton_self _⟩
    · intro h
      obtain ⟨z, hz, hx⟩ := mem_biUnion.1 h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
      exact mem_image.2 ⟨q, hq, (mem_singleton.1 hx).symm⟩
  have inP : ∀ z ∈ o.2.image fun q => (.inl (f q, false) : Piece W ι), z ∈ pcs d mv l := fun z hz => by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
    exact mem_pcs_key.2 (key_pos ho (hf q hq))
  rw [e, deg_eq, sum_biUnion]
  · push_cast
    refine sum_congr rfl fun z _ => ?_
    rw [deg_eq]; push_cast; rfl
  · intro z hz z' hz' ne
    exact body_disj X F₁ F₂ z (inP z hz) z' (inP z' hz') ne

theorem deg_gA (ho : o ∈ l) (v : W) :
    ∑ z ∈ pcs d mv l, (if z ∈ gA (.inl o) then (deg (body c g z) v : ℤ) else 0) = deg (cA c o ∪ (g o).2) v := by
  have hκ : (.inl o : Cr W ι) ∈ crs mv l := inl_mem_disjSum.2 ho
  rw [← sum_filter, show (pcs d mv l).filter (fun z => z ∈ gA (.inl o)) = gA (.inl o) from by
    ext z; exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨gAB_pcs hκ (.inl h), h⟩⟩]
  have dis : Disjoint (cA c o) (g o).2 := by
    refine disjoint_left.2 fun x hx hx' => ?_
    exact (F₂.good o ho).1.fresh x (mem_union_left _ hx) (mem_union_right _ hx')
  have h := deg_firsts X F₁ F₂ ho (fun q => (o.1.1, q.1)) (fun q hq => pos_fst hq) v
  rw [deg_union dis, gA, sum_insert (by simp), ← h]
  push_cast; simp only [body, cA]; ring

theorem deg_gB (ho : o ∈ l) (v : W) :
    ∑ z ∈ pcs d mv l, (if z ∈ gB (.inl o) then (deg (body c g z) v : ℤ) else 0) = deg (cB c o ∪ (g o).1) v := by
  have hκ : (.inl o : Cr W ι) ∈ crs mv l := inl_mem_disjSum.2 ho
  rw [← sum_filter, show (pcs d mv l).filter (fun z => z ∈ gB (.inl o)) = gB (.inl o) from by
    ext z; exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨gAB_pcs hκ (.inr h), h⟩⟩]
  have dis : Disjoint (cB c o) (g o).1 := by
    refine disjoint_left.2 fun x hx hx' => ?_
    exact (F₂.good o ho).1.fresh x (mem_union_right _ hx) (mem_union_left _ hx')
  have h := deg_firsts X F₁ F₂ ho (fun q => (o.1.2, q.2)) (fun q hq => pos_snd hq) v
  rw [deg_union dis, gB, sum_insert (by simp), ← h]
  push_cast; simp only [body, cB]; ring

/-- What a correction changes. -/
theorem deg_cr {κ : Cr W ι} (hκ : κ ∈ crs mv l) (i : ι) (v : W) :
    ((if r2 κ = i then 1 else 0) - if r1 κ = i then 1 else 0) *
      (∑ z ∈ pcs d mv l, (if z ∈ gA κ then (deg (body c g z) v : ℤ) else 0) -
        ∑ z ∈ pcs d mv l, (if z ∈ gB κ then (deg (body c g z) v : ℤ) else 0)) = -cent κ (i, v) := by
  rcases κ with o | x
  · have ho := inl_mem_disjSum.1 hκ
    rw [deg_gA X F₁ F₂ ho, deg_gB X F₁ F₂ ho, (F₂.good o ho).1.degrees v]
    unfold cent Op.ent r1 r2
    simp only [eq_comm (a := i)]
    ring
  · have hx := inr_mem_disjSum.1 hκ
    have e1 : ∑ z ∈ pcs d mv l, (if z ∈ gA (.inr x) then (deg (body c g z) v : ℤ) else 0) = if v ∈ x.2 then 1 else 0 := by
      rw [sum_eq_single_of_mem (.inr (.inr x)) (mem_pcs_mv.2 hx)]
      · have h : (.inr (.inr x) : Piece W ι) ∈ gA (.inr x) := mem_singleton_self _
        rw [if_pos h]
        change (deg {x.2} v : ℤ) = _
        rw [deg_eq, sum_singleton]; push_cast; rfl
      · exact fun z _ ne => if_neg fun h => ne (mem_singleton.1 h)
    have e2 : ∑ z ∈ pcs d mv l, (if z ∈ gB (.inr x) then (deg (body c g z) v : ℤ) else 0) = 0 :=
      sum_eq_zero fun z _ => if_neg (notMem_empty z)
    rw [e1, e2]
    unfold cent Move.ent r1 r2
    simp only [eq_comm (a := i)]
    ring

/-- **The modification**: the owners `own' S` realise `-∑ ent`. -/
theorem swap {S : Finset (Cr W ι)} (hS : S ⊆ crs mv l) (cl : Cl S) (i : ι) (v : W) :
    (deg (PP d mv l c g (own' S) i) v : ℤ) = deg (PP d mv l c g own i) v - ∑ κ ∈ S, cent κ (i, v) := by
  have row : ∀ κ ∈ S, r1 κ ≠ r2 κ := by
    rintro (o | x) h
    · exact X.row o (inl_mem_disjSum.1 (hS h))
    · exact X.m_row x (inr_mem_disjSum.1 (hS h))
  have h1 : ∀ f : Piece W ι → ι, (deg (PP d mv l c g f i) v : ℤ) =
      ∑ z ∈ pcs d mv l, (if f z = i then 1 else 0) * (deg (body c g z) v : ℤ) := by
    intro f
    rw [deg_PP X F₁ F₂]; push_cast
    exact sum_congr rfl fun z _ => by split_ifs <;> simp
  have h2 : (deg (PP d mv l c g (own' S) i) v : ℤ) - deg (PP d mv l c g own i) v = -∑ κ ∈ S, cent κ (i, v) := by
    rw [h1, h1, ← sum_sub_distrib]
    simp only [← sub_mul, own_change cl row, sum_mul]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun κ hκ => ?_
    rw [← deg_cr X F₁ F₂ (hS hκ) i v, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  linarith

end Resolutions.Inst
