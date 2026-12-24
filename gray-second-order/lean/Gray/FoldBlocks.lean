module

public import Gray.FoldExpand
public import Gray.FoldSwitch

/-!
# Joining four layers once the data of the lift are fixed
-/

@[expose] public section

namespace GrayFold.Ports

open CycleLists Splicing SimpleGraph Forest

variable {V N E : Type*} {X : SimpleGraph V} {T : Forest N E} {P : N → Type*}

structure Blocks (X : SimpleGraph V) (T : Forest N E) (P : N → Type*) where
  root : N
  noParent : ∀ e, T.dst e ≠ root
  parent : ∀ n, n ≠ root → ∃ e, T.dst e = n
  marks : Set N
  pos : N → V
  loc : N → E → V
  S : N → Set (V × Layer)
  disjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  cover : ∀ w, ∃ n, w ∈ S n
  H : N → Layer → SimpleGraph V
  atMark : ∀ n ∈ marks, S n = {w | w.1 = pos n} ∧ (∀ i, H n i = ⊥) ∧
    ∀ e ∈ T.incident n, loc n e = pos n
  degree : ∀ n ∈ marks, (T.incident n).ncard ≤ 4
  matchings : ∀ n, n ∉ marks → Pairings (P n)
  systems : ∀ n (h : n ∉ marks), Systems X (matchings n h)
  nonempty : ∀ n, n ∉ marks → Nonempty (P n)
  connected : ∀ n (h : n ∉ marks), ∀ p q, Linked (matchings n h) p q
  contact : ∀ n, n ∉ marks → T.incident n ↪ P n
  atComponent : ∀ n (h : n ∉ marks), S n = (systems n h).support ∧
    H n = (systems n h).H ∧ ∀ e : T.incident n,
      loc n e = (systems n h).pos (contact n h e)
  adj : ∀ e, X.Adj (loc (T.src e) e) (loc (T.dst e) e)
  R : Set E
  matchR : ∀ n ∈ marks, (T.incident n ∩ R).Subsingleton
  markR : ∀ n, n ∉ marks → ∀ e ∈ T.incident n, e ∉ R

namespace Blocks

variable (B : Blocks X T P)

def u (e : E) := B.loc (T.src e) e
def v (e : E) := B.loc (T.dst e) e
def link (e : E) := s(B.u e,B.v e)

def vertical (n : N) (e : E) (c : E → Layer) :=
  s((B.loc n e,c e),(B.loc n e,c e + 1))

lemma localDistinct (c : E → Layer)
    (hc : ∀ n ∈ B.marks, (T.incident n).InjOn (colourEdge ∘ c))
    (n : N) : (T.incident n).InjOn (fun e => B.vertical n e c) := by
  intro i hi j hj he
  by_cases h : n ∈ B.marks
  · apply hc n h hi hj
    exact congrArg (Sym2.map Prod.snd) he
  · have hh : B.loc n i = B.loc n j := by
      rcases Sym2.eq_iff.mp he with ⟨he,_⟩|⟨he,_⟩ <;> exact congrArg Prod.fst he
    have hl := (B.atComponent n h).2.2
    rw [hl ⟨i,hi⟩,hl ⟨j,hj⟩] at hh
    exact congrArg Subtype.val ((B.contact n h).injective ((B.systems n h).pos.injective hh))

lemma markSquare (x : V) :
    ∃ l, IsCycOn (X □ cycleGraph 4) {w | w.1 = x} l ∧
      (∀ k y z, s((y,k),(z,k)) ∉ cE l) ∧
      ∀ k : Layer, s((x,k),(x,k+1)) ∈ cE l := by
  refine ⟨[(x,0),(x,1),(x,2),(x,3)],⟨by simp,?_,?_,by simp⟩,?_,?_⟩
  · rintro ⟨y,i⟩
    fin_cases i <;> simp
  · simp [ProductBound.C4_01,ProductBound.C4_12,ProductBound.C4_23,ProductBound.C4_30]
  · intro k y z
    fin_cases k <;> simp [cE]
  · intro k
    fin_cases k <;> simp [cE]

variable [Finite V] [Fintype N] [Finite E] [∀ n, Fintype (P n)]

lemma localCycles (a : Layer) :
    ∃ (c : E → Layer) (C : N → List (V × Layer)),
      (∀ e ∈ B.R, a ∈ colourEdge (c e)) ∧
      (∀ n ∈ B.marks, (T.incident n).InjOn (colourEdge ∘ c)) ∧
      ∀ n, IsCycOn (X □ cycleGraph 4) (B.S n) (C n) ∧
        (∀ k y z, s((y,k),(z,k)) ∈ cE (C n) ↔ (B.H n k).Adj y z) ∧
        ∀ e ∈ T.incident n, B.vertical n e c ∈ cE (C n) := by
  obtain ⟨c,hr,hmark,hcomp⟩ := T.colourTree B.marks B.R a P B.matchings
    (fun n h => B.contact n h) B.degree B.matchR B.markR
  have hex : ∀ n, ∃ l, IsCycOn (X □ cycleGraph 4) (B.S n) l ∧
      (∀ k y z, s((y,k),(z,k)) ∈ cE l ↔ (B.H n k).Adj y z) ∧
      ∀ e ∈ T.incident n, B.vertical n e c ∈ cE l := by
    intro n
    by_cases h : n ∈ B.marks
    · obtain ⟨hs,hh,hl⟩ := B.atMark n h
      obtain ⟨l,hc,hn,hv⟩ := markSquare (X := X) (B.pos n)
      refine ⟨l,hs.symm ▸ hc,?_,?_⟩
      · intro k y z
        rw [hh]
        exact iff_of_false (hn k y z) (by simp)
      · intro e he
        rw [vertical,hl e he]
        exact hv _
    · obtain ⟨hs,hh,hl⟩ := B.atComponent n h
      obtain ⟨d,hc,hpres⟩ := hcomp n h
      let := B.nonempty n h
      obtain ⟨l,hcy,hhor,hv⟩ := (B.systems n h).expandCircuit d
        (fun x y i j => (hc x y i j).mpr (B.connected n h x y))
      rw [hs,hh]
      refine ⟨l,hcy,hhor,fun e he => ?_⟩
      have hp := hv (B.contact n h ⟨e,he⟩) (c e)
      rw [hpres ⟨e,he⟩] at hp
      rw [vertical,hl ⟨e,he⟩]
      exact hp
  choose C hC using hex
  exact ⟨c,C,hr,hmark,hC⟩

omit [Finite V] in
lemma endpoint {G : SimpleGraph V} {s : Set V} {l : List V} (hl : IsCycOn G s l)
    {z : Sym2 V} (hz : z ∈ cE l) {x : V} (hx : x ∈ z) : x ∈ s := by
  have h : x ∈ l ++ l.take 1 := mem_of_mem_pE hz hx
  exact (hl.mem _).mp ((List.mem_append.mp h).elim id (fun h => List.mem_of_mem_take h))

theorem assemble [DecidableEq V] (a : Layer) :
    ∃ H ∈ hamCycleSet (X □ cycleGraph 4), ∃ c : E → Layer,
      (∀ e ∈ B.R, Sym2.map (·,a) (B.link e) ∈ H) ∧
      ∀ k x y, s((x,k),(y,k)) ∈ H ↔ (∃ n, (B.H n k).Adj x y) ∨
        ∃ e, s(x,y) = B.link e ∧ k ∈ colourEdge (c e) := by
  obtain ⟨c,C,hr,hm,hc⟩ := B.localCycles a
  have hd := B.localDistinct c hm
  let D := squarePlan B.u B.v c T B.adj
  have hsrc : ∀ e, D.outEdge e ∈ cE (C (T.src e)) :=
    fun e => (hc _).2.2 e (Or.inl rfl)
  have hdst : ∀ e, D.inEdge e ∈ cE (C (T.dst e)) :=
    fun e => (hc _).2.2 e (Or.inr rfl)
  have hi : Function.Injective D.outEdge := by
    intro e f hef
    have hs : T.src e = T.src f := by
      by_contra hn
      have hx : D.a e ∈ D.outEdge f := hef ▸ Sym2.mem_mk_left _ _
      exact Set.disjoint_left.mp (B.disjoint _ _ hn)
        (endpoint (hc _).1 (hsrc e) (Sym2.mem_mk_left _ _))
        (endpoint (hc _).1 (hsrc f) hx)
    apply hd (T.src f) (Or.inl hs) (Or.inl rfl)
    change B.vertical (T.src e) e c = B.vertical (T.src f) f c at hef
    rwa [hs] at hef
  have hcompat : ∀ e f, T.src e = T.dst f → D.outEdge e ≠ D.inEdge f := by
    intro e f h he
    change B.vertical (T.src e) e c = B.vertical (T.dst f) f c at he
    rw [h] at he
    have hef := hd (T.dst f) (Or.inl h) (Or.inr rfl) he
    subst f
    exact (T.inc e).ne (congrArg T.rank h)
  have hav : Available D B.S C :=
    ⟨fun n => (hc n).1,B.disjoint,B.cover,hsrc,hdst,hi,hcompat⟩
  obtain ⟨H,hH,hread⟩ := squareSwitch B.u B.v c B.adj hav B.root B.noParent B.parent
  refine ⟨H,hH,c,fun e he => (hread a _).mpr (Or.inr ⟨e,rfl,hr e he⟩),?_⟩
  intro k x y
  have he := hread k s(x,y)
  simp only [Sym2.map_mk] at he
  rw [he]
  exact or_congr (exists_congr (fun n => (hc n).2.1 k x y)) Iff.rfl

end Blocks

def Realizable (X : SimpleGraph V) (free R : Set (Sym2 V)) (A : Layer → Set (Sym2 V)) :=
  ∃ (N E : Type) (P : N → Type) (T : Forest N E) (B : Blocks X T P),
    Finite N ∧ Finite E ∧ (∀ n, Finite (P n)) ∧
    (∀ z ∈ R, ∃ e ∈ B.R, z = B.link e) ∧ (∀ e, B.link e ∉ free) ∧
    ∀ k x y, s(x,y) ∈ free → (s(x,y) ∈ A k ↔ ∃ n, (B.H n k).Adj x y)

open Gray3

variable [Fintype V] [DecidableEq V]

lemma realize {free R : Set (Sym2 V)} {A : Layer → Set (Sym2 V)}
    (h : Realizable X free R A) (a : Bits 2) :
    ∃ H ∈ hamCycleSet (X □ Q 2), (∀ z ∈ R, Sym2.map (·,a) z ∈ H) ∧
      ∀ k : Layer, ∀ z ∈ free, Sym2.map (·,c4Iso k) z ∈ H ↔ z ∈ A k := by
  classical
  obtain ⟨N,E,P,T,B,hN,hE,hP,hR,hfree,hA⟩ := h
  let := Fintype.ofFinite N
  let : ∀ n, Fintype (P n) := fun _ => Fintype.ofFinite _
  obtain ⟨i,rfl⟩ := c4Iso.surjective a
  obtain ⟨_,⟨l,hl,rfl⟩,c,hr,he⟩ := B.assemble i
  obtain ⟨H,hH,hm⟩ := moveLayers c4Iso hl
  refine ⟨H,hH,?_,?_⟩
  · intro z hz
    obtain ⟨e,he,rfl⟩ := hR z hz
    exact (hm i _).mpr (List.mem_toFinset.mp (hr e he))
  · intro k z hz
    rw [hm,← List.mem_toFinset]
    induction z using Sym2.ind with
    | h x y =>
      rw [Sym2.map_mk,he,hA k x y hz]
      exact or_iff_left (fun ⟨e,h,_⟩ => hfree e (h ▸ hz))

theorem fourthPower (X : SimpleGraph V) (free R : Set (Sym2 V))
    (A : Finset (Set (Sym2 V))) (a : Bits 2)
    (hsub : ∀ F ∈ A, F ⊆ free)
    (hB : ∀ f : Layer → A, Realizable X free R (fun k => (f k).val)) :
    A.card ^ 4 ≤ {H ∈ hamCycleSet (X □ Q 2) | ∀ z ∈ R, Sym2.map (·,a) z ∈ H}.ncard := by
  classical
  choose Φ hmem hr hread using fun f => realize (hB f) a
  have hi : Function.Injective Φ := by
    intro f g hfg
    funext k
    apply Subtype.ext
    ext z
    by_cases hz : z ∈ free
    · rw [← hread f k z hz,← hread g k z hz,hfg]
    · exact iff_of_false (fun h => hz (hsub _ (f k).property h))
        (fun h => hz (hsub _ (g k).property h))
  have hc : (Set.range Φ).ncard = A.card ^ 4 := by
    rw [Set.ncard_range_of_injective hi,Nat.card_fun,Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin]
  rw [← hc]
  apply Set.ncard_le_ncard
  · rintro _ ⟨f,rfl⟩
    exact ⟨hmem f,hr f⟩
  · exact Set.toFinite _

end GrayFold.Ports
