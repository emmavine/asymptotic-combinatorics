module

public import Gray.FoldExpand

/-!
# Splitting four systems of paths into components
-/

@[expose] public section

namespace GrayFold.Ports

open SimpleGraph

variable {P V : Type*} (M : Pairings P)

def groupSetoid : Setoid P where
  r := Linked M
  iseqv := ⟨fun _ => Relation.EqvGen.refl _,fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

abbrev GroupId := Quotient (groupSetoid M)

def group (x : P) : GroupId M := Quotient.mk _ x

lemma sameGroup {x y : P} : group M x = group M y ↔ Linked M x y :=
  by
    change Quotient.mk (groupSetoid M) x = Quotient.mk _ y ↔ _
    exact Quotient.eq

lemma partnerGroup (x : P) (i : Layer) : group M (M.partner i x) = group M x :=
  ((sameGroup M).mpr (Relation.EqvGen.rel _ _ ⟨i,rfl⟩)).symm

abbrev Members (t : GroupId M) := {x : P // group M x = t}

lemma hasMember (t : GroupId M) : Nonempty (Members M t) := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep t
  exact ⟨x,rfl⟩

def grouped (t : GroupId M) : Pairings (Members M t) where
  partner i x := ⟨M.partner i x.val,(partnerGroup M _ _).trans x.property⟩
  inv i _ := Subtype.ext (M.inv i _)
  free i _ h := M.free i _ (congrArg Subtype.val h)

lemma groupConnected (t : GroupId M) (x y : Members M t) :
    Linked (grouped M t) x y := by
  have aux : ∀ a b, Linked M a b → ∀ ha : group M a = t, ∀ hb : group M b = t,
      Linked (grouped M t) ⟨a,ha⟩ ⟨b,hb⟩ := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨i,rfl⟩ := h
      exact fun _ _ => Relation.EqvGen.rel _ _ ⟨i,Subtype.ext rfl⟩
    | refl a => exact fun _ _ => Relation.EqvGen.refl _
    | symm _ _ _ ih => exact fun ha hb => Relation.EqvGen.symm _ _ (ih hb ha)
    | trans a b c hab _ ih ih' =>
      intro ha hc
      have hb := ((sameGroup M).mpr hab).symm.trans ha
      exact Relation.EqvGen.trans _ _ _ (ih ha hb) (ih' hb hc)
  exact aux _ _ ((sameGroup M).mp (x.property.trans y.property.symm)) x.property y.property

namespace Systems

variable {M} {X : SimpleGraph V} (B : Systems X M)

def Exact : Prop :=
  ∀ p q i, (B.H i).Reachable (B.pos p) (B.pos q) → q = p ∨ q = M.partner i p

def belongs (t : GroupId M) (i : Layer) (x : V) :=
  ∃ p : Members M t, (B.H i).Reachable x (B.pos p.val)

lemma uniqueGroup (h : B.Exact) {s t : GroupId M} {x : V} {i : Layer}
    (hs : B.belongs s i x) (ht : B.belongs t i x) : s = t := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq⟩ := ht
  rw [← p.property,← q.property]
  rcases h _ _ _ (hp.symm.trans hq) with he|he
  · rw [he]
  · rw [he,partnerGroup]

def part (t : GroupId M) (i : Layer) : SimpleGraph V where
  Adj x y := (B.H i).Adj x y ∧ B.belongs t i x
  symm := by
    constructor
    rintro x y ⟨h,p,hp⟩
    exact ⟨h.symm,p,h.symm.reachable.trans hp⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma partNeighbors {t : GroupId M} {i : Layer} {x : V} (h : B.belongs t i x) :
    (B.part t i).neighborSet x = (B.H i).neighborSet x := by
  ext y
  exact and_iff_left h

lemma partReach {t : GroupId M} {i : Layer} {x y : V}
    (hx : B.belongs t i x) (h : (B.H i).Reachable x y) :
    (B.part t i).Reachable x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons h p ih =>
    obtain ⟨a,ha⟩ := hx
    exact Adj.reachable (G := B.part t i) ⟨h,a,ha⟩ |>.trans
      (ih ⟨a,h.symm.reachable.trans ha⟩)

def split (h : B.Exact) (t : GroupId M) : Systems X (grouped M t) where
  pos := (Function.Embedding.subtype _).trans B.pos
  H := B.part t
  sub i _ _ h := B.sub i h.1
  endDeg p i := by
    change ∃ y, (B.part t i).neighborSet (B.pos p.val) = {y}
    rw [B.partNeighbors (show B.belongs t i (B.pos p.val) from ⟨p,Reachable.refl _⟩)]
    exact B.endDeg _ _
  midDeg x i hx hn := by
    obtain ⟨y,hy⟩ := hn
    have hh := hy.2
    rw [B.partNeighbors hh]
    refine B.midDeg _ _ ?_ ⟨y,hy.1⟩
    rintro ⟨p,rfl⟩
    have hp : B.belongs (group M p) i (B.pos p) := ⟨⟨p,rfl⟩,Reachable.refl _⟩
    exact hx ⟨⟨p,B.uniqueGroup h hp hh⟩,rfl⟩
  path p i := B.partReach ⟨p,Reachable.refl _⟩ (B.path _ _)
  touch x i hn := by
    obtain ⟨y,hy⟩ := hn
    obtain ⟨p,hp⟩ := hy.2
    exact ⟨p,B.partReach hy.2 hp⟩

lemma supportSplit (h : B.Exact) (t : GroupId M) (x : V × Layer) :
    x ∈ (B.split h t).support ↔ x ∈ B.support ∧ B.belongs t x.2 x.1 := by
  change ((B.part t x.2).neighborSet x.1).Nonempty ↔ _
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨⟨y,hy.1⟩,hy.2⟩
  · rintro ⟨hx,hh⟩
    rwa [B.partNeighbors hh]

lemma splitDisjoint (h : B.Exact) {s t : GroupId M} (hn : s ≠ t) :
    Disjoint (B.split h s).support (B.split h t).support := by
  rw [Set.disjoint_left]
  exact fun x hs ht => hn (B.uniqueGroup h ((B.supportSplit h s x).mp hs).2
    ((B.supportSplit h t x).mp ht).2)

lemma splitCover (h : B.Exact) (x : V × Layer) (hx : x ∈ B.support) :
    ∃ t, x ∈ (B.split h t).support := by
  obtain ⟨p,hp⟩ := B.touch x.1 x.2 hx
  exact ⟨group M p,(B.supportSplit _ _ _).mpr ⟨hx,⟨p,rfl⟩,hp⟩⟩

lemma splitAdj (h : B.Exact) (i : Layer) (x y : V) :
    (B.H i).Adj x y ↔ ∃ t, ((B.split h t).H i).Adj x y := by
  constructor
  · intro ha
    obtain ⟨p,hp⟩ := B.touch x i ⟨y,ha⟩
    exact ⟨group M p,ha,⟨p,rfl⟩,hp⟩
  · exact fun ⟨_,ha⟩ => ha.1

end Systems

end GrayFold.Ports
