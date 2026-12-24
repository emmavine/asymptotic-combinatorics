module

public import Gray.FoldEnds

/-!
# The common frame of the paths after removal of the marks
-/

@[expose] public section

namespace GrayFold.Ports

open SimpleGraph Splicing Sum

variable {V : Type} {X R : SimpleGraph V}

structure Frame (X R : SimpleGraph V) where
  S : Set V
  root : S.Nonempty
  J : SimpleGraph V
  sub : J ≤ X
  covers : ∀ x y, J.Adj x y → x ∈ S ∨ y ∈ S
  few : ∀ x ∈ S, deg J x ≤ 4
  one : ∀ x ∉ S, deg J x ≤ 1
  prescribed : R ≤ J
  marked : ∀ x y, R.Adj x y → x ∈ S
  matching : ∀ x, deg R x ≤ 1

namespace Frame

variable (B : Frame X R)

abbrev Tip := {x : V // x ∉ B.S ∧ (B.J.neighborSet x).Nonempty}

abbrev Bond := {z : Sym2 V // z ∈ B.J.edgeSet ∧ ∀ x ∈ z, x ∈ B.S}

noncomputable def src (e : B.Bond) : B.S := ⟨e.val.out.1,e.property.2 _ (Sym2.out_fst_mem _)⟩

noncomputable def dst (e : B.Bond) : B.S := ⟨e.val.out.2,e.property.2 _ (Sym2.out_snd_mem _)⟩

lemma bondEq (e : B.Bond) : s((B.src e).val,(B.dst e).val) = e.val :=
  Sym2.mk_fst_out_snd_out _

lemma bondAdj (e : B.Bond) : B.J.Adj (B.src e).val (B.dst e).val := by
  rw [← mem_edgeSet,B.bondEq]
  exact e.property.1

lemma hasAttachment (p : B.Tip) : ∃ k : B.S, B.J.Adj k.val p.val := by
  obtain ⟨k,hk⟩ := p.property.2
  exact ⟨⟨k,(B.covers _ _ hk).resolve_left p.property.1⟩,Adj.symm hk⟩

noncomputable def attach (p : B.Tip) := (B.hasAttachment p).choose

lemma attachAdj (p : B.Tip) : B.J.Adj (B.attach p).val p.val :=
  (B.hasAttachment p).choose_spec

def incident (k : B.S) : Set (B.Bond ⊕ B.Tip) :=
  {e | Sum.elim (fun j => k = B.src j ∨ k = B.dst j) (fun p => k = B.attach p) e}

noncomputable def refEdge : B.Bond ⊕ B.Tip → Sym2 V
  | inl e => e.val
  | inr p => s((B.attach p).val,p.val)

lemma refInjective : Function.Injective B.refEdge := by
  rintro (e|p) (f|q) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · change e.val = s(_,q.val) at h
    exact (q.property.1 (e.property.2 _ (h.symm ▸ Sym2.mem_mk_right _ _))).elim
  · change s(_,p.val) = f.val at h
    exact (p.property.1 (f.property.2 _ (h ▸ Sym2.mem_mk_right _ _))).elim
  · rcases Sym2.eq_iff.mp h with ⟨_,h⟩|⟨h,_⟩
    · exact congrArg Sum.inr (Subtype.ext h)
    · exact (q.property.1 (h ▸ (B.attach p).property)).elim

lemma bounded [Finite V] (k : B.S) : (B.incident k).ncard ≤ 4 := by
  classical
  have hh : ∀ e ∈ B.incident k, ∃ y ∈ B.J.neighborSet k.val, B.refEdge e = s(k.val,y) := by
    rintro (e|p) he
    · change k = B.src e ∨ k = B.dst e at he
      rcases he with rfl|rfl
      · exact ⟨_,B.bondAdj e,(B.bondEq e).symm⟩
      · exact ⟨_,(B.bondAdj e).symm,(B.bondEq e).symm.trans Sym2.eq_swap⟩
    · change k = B.attach p at he
      subst k
      exact ⟨_,B.attachAdj p,rfl⟩
  let D := fun y => s(k.val,y)
  have hs : B.refEdge '' B.incident k ⊆ D '' (B.J.neighborSet k.val) := by
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨y,hy,h⟩ := hh _ he
    exact ⟨y,hy,h.symm⟩
  rw [← Set.ncard_image_of_injective _ B.refInjective]
  exact (Set.ncard_le_ncard hs).trans ((Set.ncard_image_le (Set.toFinite _)).trans (B.few _ k.property))

variable [Finite V]

lemma markedUnique (k : B.S) :
    {e | (k = B.src e ∨ k = B.dst e) ∧ e.val ∈ R.edgeSet}.Subsingleton := by
  have hh : ∀ e : B.Bond, (k = B.src e ∨ k = B.dst e) → e.val ∈ R.edgeSet →
      ∃ y ∈ R.neighborSet k.val, e.val = s(k.val,y) := by
    intro e he hm
    rw [← B.bondEq] at hm
    rcases he with rfl|rfl
    · exact ⟨_,hm,(B.bondEq e).symm⟩
    · exact ⟨_,Adj.symm hm,(B.bondEq e).symm.trans Sym2.eq_swap⟩
  rintro e ⟨he,hm⟩ f ⟨hf,hn⟩
  obtain ⟨y,hy,hy'⟩ := hh _ he hm
  obtain ⟨z,hz,hz'⟩ := hh _ hf hn
  have heq : y = z := (Set.ncard_le_one_iff_subsingleton.mp (B.matching k.val)) hy hz
  exact Subtype.ext (by rw [hy',hz',heq])

noncomputable def data : Record X B.S B.Bond B.Tip where
  mark := Function.Embedding.subtype _
  root := ⟨B.root.choose,B.root.choose_spec⟩
  pos := Function.Embedding.subtype _
  attach := B.attach
  contact p := B.sub (B.attachAdj p)
  first := B.src
  last := B.dst
  link e := B.sub (B.bondAdj e)
  degree := B.bounded
  imposed := {e | e.val ∈ R.edgeSet}
  matching := B.markedUnique

lemma imposedEq : B.data.prescribed = R.edgeSet := by
  ext z
  constructor
  · rintro ⟨e,he,rfl⟩
    dsimp only
    rw [show s(B.data.mark (B.data.first e),B.data.mark (B.data.last e)) = e.val from B.bondEq e]
    exact he
  · intro hz
    have hm : ∀ x ∈ z, x ∈ B.S := by
      intro x hx
      obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
      exact B.marked x y hz
    have hj : z ∈ B.J.edgeSet := edgeSet_mono B.prescribed hz
    exact ⟨⟨z,hj,hm⟩,hz,B.bondEq _⟩

lemma attachUnique (p : B.Tip) (k : B.S) (h : B.J.Adj k.val p.val) :
    k = B.attach p := by
  apply Subtype.ext
  exact (Set.ncard_le_one_iff_subsingleton.mp (B.one _ p.property.1)) h.symm (B.attachAdj p).symm

structure Fits (H : SimpleGraph V) : Prop where
  sub : H ≤ X
  zero : ∀ x ∈ B.S, deg H x = 0
  full : ∀ x ∉ B.S, deg H x + deg B.J x = 2
  connected : (H ⊔ B.J).Connected

variable {B} {H : SimpleGraph V}

lemma Fits.support (h : B.Fits H) (x : V) :
    (H.neighborSet x).Nonempty ↔ x ∉ B.S := by
  rw [← Set.ncard_pos (Set.toFinite _)]
  change 0 < deg H x ↔ _
  by_cases hx : x ∈ B.S
  · simp [hx,h.zero _ hx]
  · have h1 := h.full x hx
    have h2 := B.one x hx
    exact iff_of_true (by omega) hx

omit [Finite V] in
lemma Fits.bound (h : B.Fits H) (x : V) : deg H x ≤ 2 := by
  by_cases hx : x ∈ B.S
  · rw [h.zero _ hx]; decide
  · have := h.full _ hx; omega

lemma Fits.tips (h : B.Fits H) (x : V) :
    deg H x = 1 ↔ x ∈ Set.range B.data.pos := by
  constructor
  · intro he
    have hx : x ∉ B.S := fun hx => by have := h.zero _ hx; omega
    have := h.full _ hx
    have hm : (B.J.neighborSet x).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp
      (show 0 < deg B.J x by omega)
    exact ⟨⟨x,hx,hm⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    have hp : 0 < deg B.J p.val := (Set.ncard_pos (Set.toFinite _)).mpr p.property.2
    have := h.full _ p.property.1
    have := B.one _ p.property.1
    change deg H p.val = _
    omega

omit [Finite V] in
lemma reachClosed {G : SimpleGraph V} (D : V → Prop)
    (step : ∀ x y, G.Adj x y → D x → D y) {x y : V} (hr : G.Reachable x y) :
    D x → D y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hx => ih (step _ _ h hx)

lemma Fits.touch (h : B.Fits H) (x : V) (hx : (H.neighborSet x).Nonempty) :
    ∃ p : B.Tip, H.Reachable x p.val := by
  by_contra hn
  have hoff : ∀ y, H.Reachable x y → y ∉ B.S := by
    intro y hy
    apply (h.support y).mp
    exact reachClosed (fun z => (H.neighborSet z).Nonempty)
      (fun a _ h _ => ⟨a,h.symm⟩) hy hx
  obtain ⟨r,hr⟩ := B.root
  apply hoff r _ hr
  refine reachClosed (H.Reachable x) ?_ (h.connected x r) (Reachable.refl _)
  rintro y z (ha|ha) hy
  · exact hy.trans ha.reachable
  · exact (hn ⟨⟨y,hoff _ hy,z,ha⟩,hy⟩).elim

def Join (B : Frame X R) (f : B.Tip → B.Tip) (i j : B.S) :=
  (∃ e, i = B.src e ∧ j = B.dst e) ∨ (∃ p, i = B.attach p ∧ j = B.attach (f p))

omit [Finite V] in
lemma Join.of_adj (f : B.Tip → B.Tip) (i j : B.S) (h : B.J.Adj i.val j.val) :
    Relation.EqvGen (B.Join f) i j := by
  let e : B.Bond := ⟨s(i.val,j.val),h,by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl|rfl
    · exact i.property
    · exact j.property⟩
  have hr : Relation.EqvGen (B.Join f) (B.src e) (B.dst e) :=
    Relation.EqvGen.rel _ _ (Or.inl ⟨e,rfl,rfl⟩)
  have he : s((B.src e).val,(B.dst e).val) = s(i.val,j.val) := B.bondEq e
  rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
  · rwa [Subtype.ext h1,Subtype.ext h2] at hr
  · rw [Subtype.ext h1,Subtype.ext h2] at hr
    exact Relation.EqvGen.symm _ _ hr

lemma Fits.join (h : B.Fits H) (f : B.Tip → B.Tip)
    (hf : ∀ p q : B.Tip, H.Reachable p.val q.val ↔ q = p ∨ q = f p)
    (i j : B.S) : Relation.EqvGen (B.Join f) i j := by
  let C := Relation.EqvGen (B.Join f) i
  let D := fun x : V => (∃ k : B.S, x = k.val ∧ C k) ∨
    (∃ p : B.Tip, H.Reachable p.val x ∧ C (B.attach p))
  have off : ∀ x, (∃ p : B.Tip, H.Reachable p.val x ∧ C (B.attach p)) → x ∉ B.S := by
    rintro x ⟨p,hp,_⟩
    exact reachClosed (fun z => z ∉ B.S)
      (fun y z h' _ => (h.support z).mp ⟨y,h'.symm⟩) hp p.property.1
  have step : ∀ x y, (H ⊔ B.J).Adj x y → D x → D y := by
    rintro x y (ha|ha) hx
    · rcases hx with ⟨k,rfl,_⟩ | ⟨p,hp,hc⟩
      · exact ((h.support k.val).mp ⟨y,ha⟩ k.property).elim
      · exact Or.inr ⟨p,hp.trans ha.reachable,hc⟩
    · rcases hx with ⟨k,rfl,hc⟩|ht
      · by_cases hy : y ∈ B.S
        · exact Or.inl ⟨⟨y,hy⟩,rfl,Relation.EqvGen.trans _ _ _ hc
            (Join.of_adj f k ⟨y,hy⟩ ha)⟩
        · let p : B.Tip := ⟨y,hy,k.val,ha.symm⟩
          exact Or.inr ⟨p,Reachable.refl _,(B.attachUnique p k ha) ▸ hc⟩
      · have hx' := off x ht
        let q : B.Tip := ⟨x,hx',y,ha⟩
        let k : B.S := ⟨y,(B.covers _ _ ha).resolve_left hx'⟩
        obtain ⟨p,hp,hc⟩ := ht
        refine Or.inl ⟨k,rfl,?_⟩
        rw [B.attachUnique q k ha.symm]
        rcases (hf p q).mp hp with hq|hq
        · rw [hq]; exact hc
        · rw [hq]
          exact Relation.EqvGen.trans _ _ _ hc
            (Relation.EqvGen.rel _ _ (Or.inr ⟨p,rfl,rfl⟩))
  have hh : D j.val := reachClosed D step (h.connected i.val j.val)
    (Or.inl ⟨i,rfl,Relation.EqvGen.refl _⟩)
  rcases hh with ⟨k,he,hk⟩|ht
  · exact (show j = k from Subtype.ext he).symm ▸ hk
  · exact (off _ ht j.property).elim

lemma Fits.row (h : B.Fits H) : ∃ f : B.data.Row, f.H = H := by
  obtain ⟨f,hi,hne,hf⟩ := pairEnds H h.bound B.data.pos h.tips
  refine ⟨⟨H,h.sub,f,hi,hne,?_,?_,?_,fun p => (hf p _).mpr (Or.inr rfl),
    h.touch,fun p q => (hf p q).mp,h.join f hf⟩,rfl⟩
  · intro x
    rw [h.support]
    change x ∉ B.S ↔ x ∉ Set.range (fun k : B.S => k.val)
    simp
  · intro p
    exact Set.ncard_eq_one.mp ((h.tips _).mpr ⟨p,rfl⟩)
  · intro x hx hn
    have := mt (h.tips x).mp hx
    have := h.bound x
    have hp : 0 < deg H x := (Set.ncard_pos (Set.toFinite _)).mpr hn
    change deg H x = 2
    omega

omit [Finite V] in
theorem count [Fintype V] [DecidableEq V] (B : Frame X R) (A : Finset (SimpleGraph V))
    (ha : ∀ F ∈ A, B.Fits F) (a : Bits 2) :
    A.card ^ 4 ≤ {H ∈ hamCycleSet (X □ Gray3.Q 2) |
      ∀ z ∈ R.edgeSet, Sym2.map (·,a) z ∈ H}.ncard := by
  classical
  let g : SimpleGraph V ↪ Set (Sym2 V) := ⟨SimpleGraph.edgeSet,SimpleGraph.edgeSet_injective⟩
  rw [← B.imposedEq,← Finset.card_map (f := g)]
  apply B.data.count
  intro F hF
  obtain ⟨H,hH,rfl⟩ := Finset.mem_map.mp hF
  obtain ⟨f,hf⟩ := (ha H hH).row
  exact ⟨f,congrArg SimpleGraph.edgeSet hf⟩

end Frame

end GrayFold.Ports
