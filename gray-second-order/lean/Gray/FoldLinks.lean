module

public import Gray.FoldBlocks

/-!
# Choosing the auxiliary tree with prescribed links
-/

@[expose] public section

namespace GrayFold.Ports

open SimpleGraph

variable {N E : Type*}

structure Links (N E : Type*) where
  ends : E → Sym2 N
  free : ∀ e, ¬ (ends e).IsDiag

namespace Links

variable (L : Links N E)

def incident (x : N) : Set E := {e | x ∈ L.ends e}

def graph : SimpleGraph N where
  Adj x y := ∃ e, L.ends e = s(x,y)
  symm := ⟨fun _ _ ⟨e,h⟩ => ⟨e,h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨e,h⟩ => L.free e (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)⟩

lemma descent (hc : L.graph.Connected) {x r : N} (hne : x ≠ r) :
    ∃ (e : E) (y : N), L.ends e = s(y,x) ∧ L.graph.dist y r < L.graph.dist x r := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x r
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ y _ h p =>
    obtain ⟨e,he⟩ := h.symm
    refine ⟨e,y,he,?_⟩
    rw [← hp, Walk.length_cons]
    exact Nat.lt_succ_of_le (SimpleGraph.dist_le p)

variable [Fintype N]

noncomputable def rank (r x : N) :=
  L.graph.dist x r * Fintype.card N + ((Fintype.equivFin N) x).val

lemma rank_lt {r x y : N} (h : L.graph.dist x r < L.graph.dist y r) :
    L.rank r x < L.rank r y := by
  have hm := Nat.mul_le_mul_right (Fintype.card N) h
  change (L.graph.dist x r + 1) * _ ≤ _ at hm
  rw [Nat.add_mul,one_mul] at hm
  have := ((Fintype.equivFin N) x).isLt
  unfold rank
  omega

lemma rank_injective (r : N) : Function.Injective (L.rank r) := by
  intro x y he
  rcases lt_trichotomy (L.graph.dist x r) (L.graph.dist y r) with h|h|h
  · exact ((L.rank_lt h).ne he).elim
  · apply (Fintype.equivFin N).injective
    apply Fin.ext
    unfold rank at he
    rw [h] at he
    exact Nat.add_left_cancel he
  · exact ((L.rank_lt h).ne he.symm).elim

lemma rank_root (hc : L.graph.Connected) (r y : N) : L.rank r r ≤ L.rank r y := by
  by_cases h : y = r
  · exact le_of_eq (by rw [h])
  obtain ⟨_,_,_,hl⟩ := L.descent hc h
  apply le_of_lt
  apply L.rank_lt
  rw [dist_self]
  omega

structure Selection (R : Set E) (r : N) where
  tree : Forest N {x : N // x ≠ r}
  dst : ∀ x, tree.dst x = x.val
  label : {x : N // x ≠ r} ↪ E
  ends : ∀ x, L.ends (label x) = s(tree.src x,tree.dst x)
  keeps : R ⊆ Set.range label

theorem select (hc : L.graph.Connected) (R : Set E)
    (hR : ∀ x, (L.incident x ∩ R).Subsingleton) (r : N) :
    Nonempty (L.Selection R r) := by
  classical
  have aux : ∀ x : {x : N // x ≠ r}, ∃ (e : E) (y : N),
      L.ends e = s(y,x.val) ∧ L.rank r y < L.rank r x.val ∧
      ∀ f ∈ R, ∀ z, L.ends f = s(z,x.val) → L.rank r z < L.rank r x.val → f = e := by
    intro x
    by_cases h : ∃ f ∈ R, ∃ z, L.ends f = s(z,x.val) ∧ L.rank r z < L.rank r x.val
    · obtain ⟨e,he,y,hy,hl⟩ := h
      refine ⟨e,y,hy,hl,fun f hf z hz _ => ?_⟩
      exact hR x.val (show f ∈ L.incident x.val ∩ R from
        ⟨show x.val ∈ L.ends f by rw [hz]; simp,hf⟩)
        (show e ∈ L.incident x.val ∩ R from ⟨show x.val ∈ L.ends e by rw [hy]; simp,he⟩)
    · obtain ⟨e,y,hy,hl⟩ := L.descent hc x.property
      exact ⟨e,y,hy,L.rank_lt hl,fun f hf z hz hlt => (h ⟨f,hf,z,hz,hlt⟩).elim⟩
  choose edge prev he hr hp using aux
  have hi : Function.Injective edge := by
    intro x y h
    have hh := he x
    rw [h,he] at hh
    rcases Sym2.eq_iff.mp hh with ⟨_,hxy⟩|⟨h1,h2⟩
    · exact Subtype.ext hxy.symm
    · have hlt := hr y
      rw [h1,h2] at hlt
      exact (not_lt_of_ge (hr x).le hlt).elim
  refine ⟨⟨⟨prev,Subtype.val,L.rank r,hr,Subtype.val_injective⟩,
    fun _ => rfl,⟨edge,hi⟩,he,?_⟩⟩
  intro f hf
  obtain ⟨x,y,hxy⟩ : ∃ x y, L.ends f = s(x,y) := by
    induction L.ends f using Sym2.ind with
    | h x y => exact ⟨x,y,rfl⟩
  have hn : x ≠ y := fun h => L.free f (by rw [hxy]; exact Sym2.mk_isDiag_iff.mpr h)
  rcases lt_or_gt_of_ne ((L.rank_injective r).ne hn) with h|h
  · have hy : y ≠ r := fun heq => (not_lt_of_ge (L.rank_root hc r x)) (heq ▸ h)
    exact ⟨⟨y,hy⟩,(hp ⟨y,hy⟩ f hf x hxy h).symm⟩
  · have hx : x ≠ r := fun heq => (not_lt_of_ge (L.rank_root hc r y)) (heq ▸ h)
    exact ⟨⟨x,hx⟩,(hp ⟨x,hx⟩ f hf y (hxy.trans Sym2.eq_swap) h).symm⟩

namespace Selection

variable {L : Links N E} {r : N} {R : Set E} (U : L.Selection R r)

omit [Fintype N] in
lemma noParent (x) : U.tree.dst x ≠ r := by rw [U.dst]; exact x.property

omit [Fintype N] in
lemma parent (n : N) (hn : n ≠ r) : ∃ e, U.tree.dst e = n :=
  ⟨⟨n,hn⟩,U.dst _⟩

omit [Fintype N] in
lemma incidence (n : N) : Set.MapsTo U.label (U.tree.incident n) (L.incident n) := by
  intro x hx
  change n ∈ L.ends (U.label x)
  rw [U.ends,Sym2.mem_iff]
  exact hx.imp Eq.symm Eq.symm

def restrict (n : N) : U.tree.incident n ↪ L.incident n where
  toFun x := ⟨U.label x,U.incidence n x.property⟩
  inj' _ _ h := Subtype.ext (U.label.injective (congrArg Subtype.val h))

omit [Fintype N] in
lemma degree (n : N) [Finite E] :
    (U.tree.incident n).ncard ≤ (L.incident n).ncard := by
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective (U.restrict n) (U.restrict n).injective

end Selection

variable {V : Type*} {X : SimpleGraph V} {P : N → Type*}

structure Network (X : SimpleGraph V) (L : Links N E) (P : N → Type*) where
  conn : L.graph.Connected
  marks : Set N
  pos : N → V
  loc : N → E → V
  S : N → Set (V × Layer)
  disjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  cover : ∀ w, ∃ n, w ∈ S n
  H : N → Layer → SimpleGraph V
  atMark : ∀ n ∈ marks, S n = {w | w.1 = pos n} ∧ (∀ i, H n i = ⊥) ∧
    ∀ e ∈ L.incident n, loc n e = pos n
  degree : ∀ n ∈ marks, (L.incident n).ncard ≤ 4
  matchings : ∀ n, n ∉ marks → Pairings (P n)
  systems : ∀ n (h : n ∉ marks), Systems X (matchings n h)
  nonempty : ∀ n, n ∉ marks → Nonempty (P n)
  connected : ∀ n (h : n ∉ marks), ∀ p q, Linked (matchings n h) p q
  contact : ∀ n, n ∉ marks → L.incident n ↪ P n
  atComponent : ∀ n (h : n ∉ marks), S n = (systems n h).support ∧
    H n = (systems n h).H ∧ ∀ e : L.incident n,
      loc n e = (systems n h).pos (contact n h e)
  adj : ∀ e i j, L.ends e = s(i,j) → X.Adj (loc i e) (loc j e)
  R : Set E
  matchR : ∀ n, (L.incident n ∩ R).Subsingleton
  markR : ∀ n, n ∉ marks → ∀ e ∈ L.incident n, e ∉ R

namespace Network

variable {L : Links N E} (B : Network X L P) [Finite E]

noncomputable def restrict {r : N} (U : L.Selection B.R r) : Blocks X U.tree P where
  root := r
  noParent := U.noParent
  parent := U.parent
  marks := B.marks
  pos := B.pos
  loc n e := B.loc n (U.label e)
  S := B.S
  disjoint := B.disjoint
  cover := B.cover
  H := B.H
  atMark n h := ⟨(B.atMark n h).1,(B.atMark n h).2.1,
    fun _ he => (B.atMark n h).2.2 _ (U.incidence n he)⟩
  degree n h := (U.degree n).trans (B.degree n h)
  matchings := B.matchings
  systems := B.systems
  nonempty := B.nonempty
  connected := B.connected
  contact n h := (U.restrict n).trans (B.contact n h)
  atComponent n h := ⟨(B.atComponent n h).1,(B.atComponent n h).2.1,
    fun e => (B.atComponent n h).2.2 (U.restrict n e)⟩
  adj e := B.adj _ _ _ (U.ends e)
  R := U.label ⁻¹' B.R
  matchR n _ := fun _ hx _ hy =>
    U.label.injective (B.matchR n ⟨U.incidence n hx.1,hx.2⟩ ⟨U.incidence n hy.1,hy.2⟩)
  markR n h _ he := B.markR n h _ (U.incidence n he)

def IsLink (e : E) (z : Sym2 V) :=
  ∃ i j, L.ends e = s(i,j) ∧ z = s(B.loc i e,B.loc j e)

omit [Fintype N] [Finite E] in
lemma linkUnique {e : E} {z z' : Sym2 V} (hz : B.IsLink e z) (hz' : B.IsLink e z') :
    z = z' := by
  obtain ⟨i,j,hij,rfl⟩ := hz
  obtain ⟨i',j',hij',rfl⟩ := hz'
  rcases Sym2.eq_iff.mp (hij.symm.trans hij') with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact Sym2.eq_swap

end Network

theorem realizable {V N E : Type} {X : SimpleGraph V} {P : N → Type}
    [Fintype N] [Finite E] [∀ n, Finite (P n)] {L : Links N E}
    (B : Network X L P) (free R : Set (Sym2 V)) (A : Layer → Set (Sym2 V))
    (hr : ∀ z ∈ R, ∃ e ∈ B.R, B.IsLink e z)
    (hf : ∀ e z, B.IsLink e z → z ∉ free)
    (ha : ∀ k x y, s(x,y) ∈ free → (s(x,y) ∈ A k ↔ ∃ n, (B.H n k).Adj x y)) :
    Realizable X free R A := by
  obtain ⟨r⟩ := B.conn.nonempty
  obtain ⟨U⟩ := L.select B.conn B.R B.matchR r
  refine ⟨N,_,P,U.tree,B.restrict U,inferInstance,inferInstance,fun _ => inferInstance,?_,?_,ha⟩
  · intro z hz
    obtain ⟨e,he,hz⟩ := hr z hz
    obtain ⟨x,rfl⟩ := U.keeps he
    exact ⟨x,he,B.linkUnique hz ⟨_,_,U.ends x,rfl⟩⟩
  · exact fun e => hf _ _ ⟨_,_,U.ends e,rfl⟩

end Links

end GrayFold.Ports
