module

public import Gray.FoldFrame

/-!
# Choosing the links and the marks
-/

@[expose] public section

namespace GrayFold.Ports

open SimpleGraph

variable {V : Type} [Finite V]

omit [Finite V] in
lemma componentCount {G H : SimpleGraph V} (h : G.Reachable = H.Reachable) :
    Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent := by
  change Nat.card (Quot G.Reachable) = Nat.card (Quot H.Reachable)
  rw [h]

lemma chooseLinks (G P : SimpleGraph V) (hp : P.Connected) :
    ∃ F ≤ P, (G ⊔ F).Connected ∧ F.edgeSet.ncard + 1 = Nat.card G.ConnectedComponent := by
  obtain ⟨A,hag,ha,hr⟩ := G.exists_isAcyclic_reachable_eq_le
  have hm := (maximal_isAcyclic_iff_reachable_eq hag ha).mpr hr
  have hc : (G ⊔ P).Connected := hp.mono le_sup_right
  obtain ⟨T,hat,ht,htree⟩ := hc.exists_isTree_le_of_le_of_isAcyclic
    (hag.trans le_sup_left) ha
  have he : T ⊓ G ≤ A := hm.2 ⟨inf_le_right,htree.isAcyclic.anti inf_le_left⟩ (le_inf hat hag)
  refine ⟨T \ A,?_,htree.connected.mono ?_,?_⟩
  · intro x y hxy
    exact (ht hxy.1).resolve_left (fun h => hxy.2 (he ⟨hxy.1,h⟩))
  · intro x y hxy
    by_cases h : A.Adj x y
    · exact Or.inl (hag h)
    · exact Or.inr ⟨hxy,h⟩
  · have hs := ha.ncard_edgeSet_add_card_connectedComponent
    rw [componentCount hr] at hs
    have ht' := htree.ncard_edgeSet_add_one
    rw [edgeSet_sdiff,Set.ncard_sdiff (edgeSet_mono hat)]
    let := hp.nonempty
    have := Nat.card_pos (α := G.ConnectedComponent)
    omega

lemma degMono {G H : SimpleGraph V} (h : G ≤ H) (x : V) :
    deg G x ≤ deg H x := Set.ncard_le_ncard (fun _ hx => h hx)

omit [Finite V] in
lemma degSup (G H : SimpleGraph V) (x : V) :
    deg (G ⊔ H) x ≤ deg G x + deg H x := by
  unfold deg
  rw [neighborSet_sup]
  exact Set.ncard_union_le _ _

lemma coverBound {A B : Type*} [Finite A] [Finite B] (s : Set A) (f : A → Set B)
    (d : ℕ) (hd : ∀ a, (f a).ncard ≤ d) :
    {b | ∃ a ∈ s, b ∈ f a}.ncard ≤ d * s.ncard := by
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    have he : {b | ∃ x ∈ insert a s, b ∈ f x} =
        f a ∪ {b | ∃ x ∈ s, b ∈ f x} := by ext; simp
    rw [he,Set.ncard_insert_of_notMem ha,mul_add,mul_one]
    exact (Set.ncard_union_le _ _).trans ((Nat.add_le_add (hd a) ih).trans_eq (add_comm _ _))

def ends (G : SimpleGraph V) : Set V := {x | (G.neighborSet x).Nonempty}

lemma endsBound (G : SimpleGraph V) : (ends G).ncard ≤ 2 * G.edgeSet.ncard := by
  have he : ends G ⊆ {x | ∃ e ∈ G.edgeSet, x ∈ e} := by
    rintro x ⟨y,h⟩
    exact ⟨s(x,y),h,Sym2.mem_mk_left _ _⟩
  apply (Set.ncard_le_ncard he).trans
  apply coverBound G.edgeSet (fun e => {x | x ∈ e})
  intro e
  induction e using Sym2.ind with
  | h x y =>
    have h : {a | a ∈ s(x,y)} = ({x,y} : Set V) := by ext; simp [Sym2.mem_iff]
    rw [h]
    simpa using Set.ncard_insert_le x ({y} : Set V)

def boundary (Y : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj x y := Y.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma boundaryBound (Y : SimpleGraph V) (hy : ∀ x, deg Y x ≤ 2) (S : Set V) :
    (boundary Y S).edgeSet.ncard ≤ 2 * S.ncard := by
  classical
  let := Fintype.ofFinite V
  have he : (boundary Y S).edgeSet ⊆ {z | ∃ x ∈ S, z ∈ Y.incidenceSet x} := by
    intro z hz
    induction z using Sym2.ind with
    | h x y =>
      rcases hz with ⟨h,hx|hy⟩
      · exact ⟨x,hx,h,Sym2.mem_mk_left _ _⟩
      · exact ⟨y,hy,h,Sym2.mem_mk_right _ _⟩
  apply (Set.ncard_le_ncard he).trans
  apply coverBound S Y.incidenceSet
  intro x
  rw [ncard_incidenceSet,← ncard_neighborSet]
  exact hy x

def Augmented (Y R : SimpleGraph V) := ∀ x, deg Y x + deg R x = 2

def Enlarge (Y : SimpleGraph V) (A : Set V) :=
  A ∪ {x | Y.neighborSet x ⊆ A}

lemma enlargeBound {Y R : SimpleGraph V} (hy : Augmented Y R) (hr : ∀ x, deg R x ≤ 1)
    (A : Set V) : (Enlarge Y A).ncard ≤ 3 * A.ncard := by
  have hs : {x | Y.neighborSet x ⊆ A} ⊆ {x | ∃ a ∈ A, x ∈ Y.neighborSet a} := by
    intro x hx
    have hp : 0 < deg Y x := by have := hy x; have := hr x; omega
    obtain ⟨a,ha⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
    exact ⟨a,hx ha,Adj.symm ha⟩
  have hh := coverBound A Y.neighborSet 2 (fun x => Nat.le.intro (hy x))
  exact (Set.ncard_union_le _ _).trans (by have := Set.ncard_le_ncard hs; omega)

def interior (Y : SimpleGraph V) (S : Set V) := Y \ boundary Y S

omit [Finite V] in
theorem decompose (Y : SimpleGraph V) (S : Set V) :
    interior Y S ⊔ boundary Y S = Y := by
  ext x y
  change (Y.Adj x y ∧ ¬(Y.Adj x y ∧ (x ∈ S ∨ y ∈ S))) ∨
    (Y.Adj x y ∧ (x ∈ S ∨ y ∈ S)) ↔ Y.Adj x y
  tauto

omit [Finite V] in
lemma moreNeighbor (Y : SimpleGraph V) (A : Set V) (x : V)
    (hx : x ∉ Enlarge Y A) :
    ∃ y, Y.Adj x y ∧ y ∉ Enlarge Y A := by
  have hn : ¬ Y.neighborSet x ⊆ A := fun h => hx (Or.inr h)
  obtain ⟨y,hy,hya⟩ := Set.not_subset.mp hn
  refine ⟨y,hy,?_⟩
  rintro (h|h)
  · exact hya h
  · exact hx (Or.inl (h (Adj.symm hy)))

lemma makeFrame {X R Y F : SimpleGraph V} (hr : ∀ x, deg R x ≤ 1) (hrx : R ≤ X)
    (hy : Augmented Y R) (hyx : Y ≤ X) (hf : ∀ x, deg F x ≤ 2) (hfx : F ≤ X)
    (hc : ((Y ⊔ R) ⊔ F).Connected)
    (A : Set V) (ha : A.Nonempty) (hfA : ends F ⊆ A) (hrA : ends R ⊆ A) :
    ∃ B : Frame X R, B.S = Enlarge Y A ∧ B.J = (boundary Y B.S ⊔ R) ⊔ F ∧
      B.Fits (interior Y B.S) := by
  let S := Enlarge Y A
  let D := boundary Y S
  let J := (D ⊔ R) ⊔ F
  have hdy : D ≤ Y := fun _ _ h => h.1
  have hR : ∀ x y, R.Adj x y → x ∈ S := fun x y h => Or.inl (hrA ⟨y,h⟩)
  have hF : ∀ x y, F.Adj x y → x ∈ S := fun x y h => Or.inl (hfA ⟨y,h⟩)
  have hdeg : ∀ x, deg J x ≤ 4 := by
    intro x
    exact (degSup _ _ _).trans (by have := degMono hdy x; have := degSup D R x
                                   have := hy x; have := hf x; omega)
  have hsep : ∀ x ∉ S, deg (interior Y S) x + deg J x = 2 := by
    intro x hx
    have hj : J.neighborSet x = D.neighborSet x := by
      ext y
      constructor
      · rintro ((h|h)|h)
        · exact h
        · exact (hx (hR _ _ h)).elim
        · exact (hx (hF _ _ h)).elim
      · exact fun h => Or.inl (Or.inl h)
    have hzero : deg R x = 0 := by
      have hh : R.neighborSet x = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun y h => hx (hR _ _ h))
      simp [deg,hh]
    have hd : Disjoint ((interior Y S).neighborSet x) (D.neighborSet x) :=
      Set.disjoint_left.mpr fun _ h h' => h.2 h'
    have hxy := hy x
    rw [hzero,add_zero] at hxy
    unfold deg
    rw [hj,← Set.ncard_union_eq hd,← neighborSet_sup]
    exact (congrArg (fun G => deg G x) (decompose Y S)).trans hxy
  have hone : ∀ x ∉ S, deg J x ≤ 1 := by
    intro x hx
    obtain ⟨y,hy,hny⟩ := moreNeighbor Y A x hx
    have hp : 0 < deg (interior Y S) x := (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨y,hy,fun h => h.2.elim hx hny⟩
    have := hsep x hx
    omega
  have ha' : S.Nonempty := ha.mono Set.subset_union_left
  have hcov : ∀ x y, J.Adj x y → x ∈ S ∨ y ∈ S := by
    rintro x y ((h|h)|h)
    · exact h.2
    · exact Or.inl (hR _ _ h)
    · exact Or.inl (hF _ _ h)
  let B : Frame X R := ⟨S,ha',J,sup_le (sup_le (hdy.trans hyx) hrx) hfx,hcov,
    fun x _ => hdeg x,hone,le_sup_right.trans le_sup_left,hR,hr⟩
  refine ⟨B,rfl,rfl,fun _ _ h => hyx h.1,?_,hsep,?_⟩
  · intro x hx
    have he : (interior Y S).neighborSet x = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.2 ⟨h.1,Or.inl hx⟩
    change deg (interior Y S) x = 0
    simp [deg,he]
  · change (interior Y S ⊔ ((boundary Y S ⊔ R) ⊔ F)).Connected
    rwa [← sup_assoc,← sup_assoc,decompose]

structure Cut (X R Y : SimpleGraph V) where
  B : Frame X R
  F : SimpleGraph V
  J : B.J = boundary Y B.S ⊔ R ⊔ F
  fits : B.Fits (interior Y B.S)
  sub : F ≤ X
  links : F.edgeSet.ncard + 1 = Nat.card (Y ⊔ R).ConnectedComponent
  small : B.S.ncard ≤ 6 * (Nat.card (Y ⊔ R).ConnectedComponent + R.edgeSet.ncard)

theorem cut {X R Y P : SimpleGraph V} (hr : ∀ x, deg R x ≤ 1) (hrx : R ≤ X)
    (hy : Augmented Y R) (hyx : Y ≤ X)
    (hp : ∀ x, deg P x ≤ 2) (hpx : P ≤ X) (hc : P.Connected) :
    Nonempty (Cut X R Y) := by
  obtain ⟨F,hfp,hconn,hcard⟩ := chooseLinks (Y ⊔ R) P hc
  obtain ⟨r⟩ := hc.nonempty
  let A := insert r (ends F ∪ ends R)
  obtain ⟨B,hB,hJ,hfit⟩ := makeFrame hr hrx hy hyx
    (fun x => (degMono hfp x).trans (hp x)) (hfp.trans hpx)
    hconn A (Set.insert_nonempty _ _) (fun _ h => Or.inr (Or.inl h))
    (fun _ h => Or.inr (Or.inr h))
  refine ⟨⟨B,F,hJ,hfit,hfp.trans hpx,hcard,?_⟩⟩
  rw [hB]
  apply (enlargeBound hy hr A).trans
  have hh : A.ncard ≤ (ends F).ncard + (ends R).ncard + 1 :=
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  have := endsBound F
  have := endsBound R
  omega

end GrayFold.Ports
