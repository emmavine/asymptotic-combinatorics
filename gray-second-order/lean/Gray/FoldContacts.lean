module

public import Gray.FoldLinks
public import Gray.FoldGroups

/-!
# From the common lift to the four layers
-/

@[expose] public section

namespace GrayFold.Ports

open SimpleGraph Splicing Sum

variable {V K E P : Type}

structure Record (X : SimpleGraph V) (K E P : Type) where
  mark : K ↪ V
  root : K
  pos : P ↪ V
  attach : P → K
  contact : ∀ p, X.Adj (mark (attach p)) (pos p)
  first : E → K
  last : E → K
  link : ∀ e, X.Adj (mark (first e)) (mark (last e))
  degree : ∀ k, {e : E ⊕ P | Sum.elim (fun j => k = first j ∨ k = last j)
    (fun p => k = attach p) e}.ncard ≤ 4
  imposed : Set E
  matching : ∀ k, {e | (k = first e ∨ k = last e) ∧ e ∈ imposed}.Subsingleton

namespace Record

variable {X : SimpleGraph V} (D : Record X K E P)

structure Row where
  H : SimpleGraph V
  sub : H ≤ X
  partner : P → P
  inv : Function.Involutive partner
  fixed : ∀ p, partner p ≠ p
  support : ∀ x, (H.neighborSet x).Nonempty ↔ x ∉ Set.range D.mark
  endDeg : ∀ p, ∃ y, H.neighborSet (D.pos p) = {y}
  midDeg : ∀ x, x ∉ Set.range D.pos → (H.neighborSet x).Nonempty →
    (H.neighborSet x).ncard = 2
  path : ∀ p, H.Reachable (D.pos p) (D.pos (partner p))
  touch : ∀ x, (H.neighborSet x).Nonempty → ∃ p, H.Reachable x (D.pos p)
  exactEnds : ∀ p q, H.Reachable (D.pos p) (D.pos q) → q = p ∨ q = partner p
  conn : ∀ x y, Relation.EqvGen (fun i j =>
    (∃ e, i = D.first e ∧ j = D.last e) ∨
    (∃ p, i = D.attach p ∧ j = D.attach (partner p))) x y

def free : Set (Sym2 V) := {z | ∀ k, D.mark k ∉ z}

def prescribed : Set (Sym2 V) := (fun e => s(D.mark (D.first e),D.mark (D.last e))) '' D.imposed

lemma clean (f : D.Row) : f.H.edgeSet ⊆ D.free := by
  intro z hz k hk
  obtain ⟨x,rfl⟩ := Sym2.mem_iff_exists.mp hk
  exact (f.support _).mp ⟨x,hz⟩ ⟨k,rfl⟩

variable (f : Layer → D.Row)

def pairs : Pairings P where
  partner i := (f i).partner
  inv i := (f i).inv
  free i := (f i).fixed

def systems : Systems X (D.pairs f) where
  pos := D.pos
  H i := (f i).H
  sub i := (f i).sub
  endDeg p i := (f i).endDeg p
  midDeg x i := (f i).midDeg x
  path p i := (f i).path p
  touch x i := (f i).touch x

lemma exactPairs : (D.systems f).Exact := fun p q i => (f i).exactEnds p q

abbrev Node := K ⊕ GroupId (D.pairs f)

def links : Links (D.Node f) (E ⊕ P) where
  ends
    | inl e => s(inl (D.first e),inl (D.last e))
    | inr p => s(inl (D.attach p),inr (group (D.pairs f) p))
  free := by
    rintro (e|p)
    · rw [Sym2.mk_isDiag_iff]
      exact fun he => (D.link e).ne (congrArg D.mark (Sum.inl.inj he))
    · simp

lemma connected : (D.links f).graph.Connected := by
  have contact : ∀ p, (D.links f).graph.Reachable (inl (D.attach p))
      (inr (group (D.pairs f) p)) := fun p => Adj.reachable ⟨inr p,rfl⟩
  have main : ∀ k j, (D.links f).graph.Reachable (inl k) (inl j) := by
    intro k j
    have h := (f 0).conn k j
    induction h with
    | rel _ _ h =>
      rcases h with ⟨e,rfl,rfl⟩|⟨p,rfl,rfl⟩
      · exact Adj.reachable ⟨inl e,rfl⟩
      · have hh := contact ((D.pairs f).partner 0 p)
        rw [partnerGroup] at hh
        exact (contact p).trans hh.symm
    | refl _ => exact Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have all : ∀ n, (D.links f).graph.Reachable (inl D.root) n := by
    rintro (k|t)
    · exact main _ k
    · obtain ⟨p,rfl⟩ := Quotient.exists_rep t
      exact (main _ _).trans (contact p)
  exact { preconnected := fun x y => (all x).symm.trans (all y), nonempty := ⟨inl D.root⟩ }

lemma markIncidence (k : K) :
    (D.links f).incident (inl k) = {e : E ⊕ P | Sum.elim
      (fun j => k = D.first j ∨ k = D.last j) (fun p => k = D.attach p) e} := by
  ext e
  cases e <;> simp [Links.incident,links,Sym2.mem_iff]

lemma componentIncidence (t : GroupId (D.pairs f))
    (e : (D.links f).incident (inr t)) :
    ∃ p : Members (D.pairs f) t, e.val = inr p.val := by
  rcases e with ⟨e|p,h⟩
  · simp [Links.incident,links,Sym2.mem_iff] at h
  · simp [Links.incident,links,Sym2.mem_iff] at h
    exact ⟨⟨p,h.symm⟩,rfl⟩

noncomputable def ports (t : GroupId (D.pairs f)) :
    (D.links f).incident (inr t) ↪ Members (D.pairs f) t where
  toFun e := (D.componentIncidence f t e).choose
  inj' i j h := Subtype.ext ((D.componentIncidence f t i).choose_spec.trans
    ((congrArg (fun p => inr p.val) h).trans (D.componentIncidence f t j).choose_spec.symm))

def isMark : Set (D.Node f) := Set.range Sum.inl

def points : D.Node f → Type
  | inl _ => Empty
  | inr t => Members (D.pairs f) t

def posAt : D.Node f → V
  | inl k => D.mark k
  | inr _ => D.mark D.root

def loc : D.Node f → E ⊕ P → V
  | inl k, _ => D.mark k
  | inr _, inr p => D.pos p
  | inr _, inl _ => D.mark D.root

def block : D.Node f → Set (V × Layer)
  | inl k => {x | x.1 = D.mark k}
  | inr t => ((D.systems f).split (D.exactPairs f) t).support

def horiz : D.Node f → Layer → SimpleGraph V
  | inl _ => fun _ => ⊥
  | inr t => ((D.systems f).split (D.exactPairs f) t).H

lemma mixed (k : K) (t : GroupId (D.pairs f)) :
    Disjoint (D.block f (inl k)) (D.block f (inr t)) := by
  rw [Set.disjoint_left]
  intro x hx ht
  have hh := (((D.systems f).supportSplit (D.exactPairs f) t x).mp ht).1
  exact ((f x.2).support x.1).mp hh ⟨k,Eq.symm hx⟩

lemma partition (x : V × Layer) : ∃ n, x ∈ D.block f n := by
  by_cases h : x.1 ∈ Set.range D.mark
  · obtain ⟨k,hk⟩ := h
    exact ⟨inl k,hk.symm⟩
  · obtain ⟨t,ht⟩ := (D.systems f).splitCover (D.exactPairs f) x (((f x.2).support x.1).mpr h)
    exact ⟨inr t,ht⟩

def cell : ∀ n, n ∉ D.isMark f → Pairings (D.points f n)
  | inl k,h => (h ⟨k,rfl⟩).elim
  | inr t,_ => grouped (D.pairs f) t

def piece : ∀ n (h : n ∉ D.isMark f), Systems X (D.cell f n h)
  | inl k,h => (h ⟨k,rfl⟩).elim
  | inr t,_ => (D.systems f).split (D.exactPairs f) t

noncomputable def portsAt : ∀ n, n ∉ D.isMark f →
    (D.links f).incident n ↪ D.points f n
  | inl k,h => (h ⟨k,rfl⟩).elim
  | inr t,_ => D.ports f t

noncomputable def network : Links.Network X (D.links f) (D.points f) where
  conn := D.connected f
  marks := D.isMark f
  pos := D.posAt f
  loc := D.loc f
  S := D.block f
  disjoint := by
    rintro (k|t) (j|s) hn
    · rw [Set.disjoint_left]
      exact fun _ hx hy => hn (congrArg Sum.inl (D.mark.injective (Eq.trans (Eq.symm hx) hy)))
    · exact D.mixed f k s
    · exact (D.mixed f j t).symm
    · exact (D.systems f).splitDisjoint (D.exactPairs f) (fun h => hn (congrArg Sum.inr h))
  cover := D.partition f
  H := D.horiz f
  atMark := by
    rintro _ ⟨k,rfl⟩
    exact ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩
  degree := by
    rintro _ ⟨k,rfl⟩
    rw [D.markIncidence f]
    exact D.degree k
  matchings := D.cell f
  systems := D.piece f
  nonempty := by
    rintro (k|t) h
    · exact (h ⟨k,rfl⟩).elim
    · exact hasMember _ t
  connected := by
    rintro (k|t) h
    · exact (h ⟨k,rfl⟩).elim
    · exact groupConnected _ t
  contact := D.portsAt f
  atComponent := by
    rintro (k|t) h
    · exact (h ⟨k,rfl⟩).elim
    · refine ⟨rfl,rfl,fun e => ?_⟩
      change D.loc f (inr t) e.val = D.pos (D.ports f t e).val
      rw [(D.componentIncidence f t e).choose_spec]
      rfl
  adj := by
    rintro (e|p) i j h
    · change s(inl (D.first e),inl (D.last e)) = _ at h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact D.link e
      · exact (D.link e).symm
    · change s(inl (D.attach p),inr (group (D.pairs f) p)) = _ at h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact D.contact p
      · exact (D.contact p).symm
  R := Sum.inl '' D.imposed
  matchR := by
    rintro (k|t) _ ⟨hi,e,he,rfl⟩ _ ⟨hj,e',he',rfl⟩
    · rw [D.markIncidence f] at hi hj
      exact congrArg Sum.inl (D.matching k ⟨hi,he⟩ ⟨hj,he'⟩)
    · simp [Links.incident,links,Sym2.mem_iff] at hi
  markR := by
    rintro (k|t) h _ hi ⟨e,_,rfl⟩
    · exact h ⟨k,rfl⟩
    · simp [Links.incident,links,Sym2.mem_iff] at hi

variable [Finite E] [Finite K] [Finite P]

theorem realizeRows :
    Realizable X D.free D.prescribed (fun i => (f i).H.edgeSet) := by
  classical
  let := Fintype.ofFinite (D.Node f)
  let : ∀ n, Finite (D.points f n) := by
    rintro (k|t)
    · exact inferInstanceAs (Finite Empty)
    · exact inferInstanceAs (Finite (Members _ t))
  apply Links.realizable (D.network f)
  · rintro _ ⟨e,he,rfl⟩
    exact ⟨inl e,⟨e,he,rfl⟩,inl (D.first e),inl (D.last e),rfl,rfl⟩
  · rintro (e|p) _ ⟨i,j,hij,rfl⟩ hz
    · change s(inl (D.first e),inl (D.last e)) = _ at hij
      rcases Sym2.eq_iff.mp hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hz (D.first e) (Sym2.mem_mk_left _ _)
      · exact hz (D.first e) (Sym2.mem_mk_right _ _)
    · change s(inl (D.attach p),inr (group (D.pairs f) p)) = _ at hij
      rcases Sym2.eq_iff.mp hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hz (D.attach p) (Sym2.mem_mk_left _ _)
      · exact hz (D.attach p) (Sym2.mem_mk_right _ _)
  · intro i x y _
    have he := (D.systems f).splitAdj (D.exactPairs f) i x y
    constructor
    · intro h
      obtain ⟨t,ht⟩ := he.mp h
      exact ⟨inr t,ht⟩
    · rintro ⟨k|t,h⟩
      · exact False.elim h
      · exact he.mpr ⟨t,h⟩

theorem count [Fintype V] [DecidableEq V] (A : Finset (Set (Sym2 V)))
    (ha : ∀ F ∈ A, ∃ row : D.Row, row.H.edgeSet = F) (a : Bits 2) :
    A.card ^ 4 ≤ {H ∈ hamCycleSet (X □ Gray3.Q 2) |
      ∀ z ∈ D.prescribed, Sym2.map (·,a) z ∈ H}.ncard := by
  apply fourthPower X D.free D.prescribed A a
  · intro F hF
    obtain ⟨row,rfl⟩ := ha F hF
    exact D.clean row
  · intro g
    choose rows hrow using fun i => ha (g i).val (g i).property
    rw [show (fun i => (g i).val) = (fun i => (rows i).H.edgeSet) from (funext hrow).symm]
    exact D.realizeRows rows

end Record

end GrayFold.Ports
