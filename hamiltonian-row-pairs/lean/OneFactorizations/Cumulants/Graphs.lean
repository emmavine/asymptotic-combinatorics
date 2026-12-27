module

public import OneFactorizations.Cumulants.Taylor

@[expose] public section

/-!
# Grouping maps by their kernel; forests; representable families
-/

namespace OneFactorizations.Cumulants

open Finset Filter OneFactorizations
open OneFactorizations.Sequential (inj Templates Cyc)
open scoped Classical

noncomputable section

/-! ## Grouping by the kernel -/

section Kernel

variable {V : Type*} [Fintype V]

instance : Finite (Setoid V) :=
  Finite.of_injective (fun s : Setoid V => (s.r : V → V → Prop)) fun _ _ h =>
    Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b)

instance : Fintype (Setoid V) := Fintype.ofFinite _

/-- Number of classes. -/
def cl (R : Setoid V) : ℕ := Fintype.card (Quotient R)

/-- The quotient map. -/
def qm (R : Setoid V) : V → Fin (cl R) := fun v => Fintype.equivFin (Quotient R) (Quotient.mk R v)

lemma qm_eq {R : Setoid V} {a b : V} : qm R a = qm R b ↔ R a b :=
  (Fintype.equivFin (Quotient R)).injective.eq_iff.trans Quotient.eq

lemma qm_surj (R : Setoid V) : Function.Surjective (qm R) :=
  (Fintype.equivFin (Quotient R)).surjective.comp Quotient.mk_surjective

lemma sum_maps_eq {W M : Type*} [Fintype W] [DecidableEq V] [DecidableEq W] [AddCommMonoid M]
    (f : (V → W) → M) :
    ∑ x : V → W, f x = ∑ R : Setoid V, ∑ φ : Fin (cl R) ↪ W, f (φ ∘ qm R) := by
  rw [← sum_fiberwise univ (fun x : V → W => Setoid.ker x)]
  refine sum_congr rfl fun R _ => ?_
  have hker : ∀ φ : Fin (cl R) ↪ W, Setoid.ker (φ ∘ qm R) = R := by
    intro φ
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Function.comp_apply, Function.comp_apply, φ.injective.eq_iff, qm_eq]
  symm
  refine sum_bij (fun φ _ => φ ∘ qm R) (fun φ _ => ?_) (fun φ _ ψ _ h => ?_) (fun x hx => ?_)
    (fun _ _ => rfl)
  · exact mem_filter.2 ⟨mem_univ _, hker φ⟩
  · refine Function.Embedding.ext fun u => ?_
    obtain ⟨v, rfl⟩ := qm_surj R u
    exact congrFun h v
  · have hx' : Setoid.ker x = R := (mem_filter.1 hx).2
    choose s hs using qm_surj R
    have h1 : ∀ v, x (s (qm R v)) = x v := by
      intro v
      have h : R (s (qm R v)) v := qm_eq.1 (hs _)
      exact (Setoid.ext_iff.1 hx' _ _).2 h
    refine ⟨⟨fun u => x (s u), fun a b h => ?_⟩, mem_univ _, funext h1⟩
    have h2 : Setoid.ker x (s a) (s b) := h
    have h3 := qm_eq.2 ((Setoid.ext_iff.1 hx' _ _).1 h2)
    rwa [hs, hs] at h3

end Kernel

/-! ## Components -/

section Comp

variable {V : Type*} [Finite V]

/-- Number of connected components. -/
def chiG (G : SimpleGraph V) : ℕ := Nat.card G.ConnectedComponent

lemma chiG_sup_edge (G : SimpleGraph V) (a b : V) :
    chiG G ≤ chiG (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) + 1 := by
  set G' := G ⊔ SimpleGraph.fromEdgeSet {s(a, b)} with hG'
  have hle : G ≤ G' := le_sup_left
  -- reachability in `G'`
  have key : ∀ u w, G'.Reachable u w → G.Reachable u w ∨
      ((G.Reachable u a ∨ G.Reachable u b) ∧ (G.Reachable w a ∨ G.Reachable w b)) := by
    intro u w h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @tail v w _ hvw ih =>
      rw [hG', SimpleGraph.sup_adj] at hvw
      rcases hvw with hvw | hvw
      · have h1 := hvw.reachable
        rcases ih with h | ⟨h2, h3⟩
        · exact Or.inl (h.trans h1)
        · refine Or.inr ⟨h2, h3.imp (fun h => h1.symm.trans h) fun h => h1.symm.trans h⟩
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hvw
        have hv : G.Reachable v a ∨ G.Reachable v b := by
          rcases hvw.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [Or.inl (SimpleGraph.Reachable.refl _), Or.inr (SimpleGraph.Reachable.refl _)]
        have hw : G.Reachable w a ∨ G.Reachable w b := by
          rcases hvw.1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [Or.inr (SimpleGraph.Reachable.refl _), Or.inl (SimpleGraph.Reachable.refl _)]
        refine Or.inr ⟨?_, hw⟩
        rcases ih with h | ⟨h2, -⟩
        · exact hv.imp h.trans h.trans
        · exact h2
  set f : G.ConnectedComponent → Option G'.ConnectedComponent := fun c =>
    if c = G.connectedComponentMk a then none else some (c.map (SimpleGraph.Hom.ofLE hle))
    with hf
  have hinj : Function.Injective f := by
    intro c d h
    simp only [hf] at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      induction d using SimpleGraph.ConnectedComponent.ind with
      | _ w =>
        rw [SimpleGraph.ConnectedComponent.eq] at h1 h2
        have h3 : G'.Reachable u w := SimpleGraph.ConnectedComponent.exact (Option.some.inj h)
        rw [SimpleGraph.ConnectedComponent.eq]
        rcases key u w h3 with h4 | ⟨h4, h5⟩
        · exact h4
        · exact (h4.resolve_left h1).trans (h5.resolve_left h2).symm
  have := Nat.card_le_card_of_injective f hinj
  rwa [Finite.card_option] at this

lemma chiG_le_add (S : Set (Sym2 V)) (T : Finset (Sym2 V)) :
    chiG (SimpleGraph.fromEdgeSet S)
      ≤ chiG (SimpleGraph.fromEdgeSet (S ∪ (T : Set (Sym2 V)))) + T.card := by
  induction T using Finset.induction with
  | empty => simp
  | insert e T he ih =>
    induction e using Sym2.ind with
    | _ a b =>
      have h := chiG_sup_edge (SimpleGraph.fromEdgeSet (S ∪ (T : Set (Sym2 V)))) a b
      have e0 : ∀ A B : Set (Sym2 V), SimpleGraph.fromEdgeSet A ⊔ SimpleGraph.fromEdgeSet B
          = SimpleGraph.fromEdgeSet (A ∪ B) := by
        intro A B
        ext x y
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_union]
        tauto
      rw [e0] at h
      have e1 : S ∪ ((insert s(a, b) T : Finset (Sym2 V)) : Set (Sym2 V))
          = (S ∪ (T : Set (Sym2 V))) ∪ {s(a, b)} := by
        rw [coe_insert, ← Set.union_singleton, Set.union_assoc]
      rw [e1, card_insert_of_notMem he]
      omega

end Comp

/-! ## Cyclic graphs -/

lemma cyc_of_not_isAcyclic {v : ℕ} {F : SimpleGraph (Fin v)} (h : ¬F.IsAcyclic) :
    Nonempty (Cyc F) := by
  unfold SimpleGraph.IsAcyclic at h
  push Not at h
  obtain ⟨u, c, hc⟩ := h
  have h3 := hc.three_le_length
  have hinj : Function.Injective fun t : Fin c.length => c.getVert t.val := by
    intro a b hab
    have ha := a.2
    have hb := b.2
    exact Fin.ext (hc.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) hab)
  refine ⟨⟨c.length, h3, ⟨_, hinj⟩, fun t => ?_⟩⟩
  show F.Adj (c.getVert t.val) (c.getVert (finRotate c.length t).val)
  rw [Sequential.rot_val]
  have h1 := c.adj_getVert_succ t.2
  rcases Nat.lt_or_ge (t.val + 1) c.length with h2 | h2
  · rwa [Nat.mod_eq_of_lt h2]
  · have e : t.val + 1 = c.length := by have := t.2; omega
    rw [e, Nat.mod_self, c.getVert_zero]
    rwa [e, c.getVert_length] at h1

lemma card_edges_add_chiG {v : ℕ} (F : SimpleGraph (Fin v)) (h : ¬F.IsAcyclic) :
    v + 1 ≤ F.edgeFinset.card + chiG F := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge] at h
  push Not at h
  obtain ⟨a, b, hab, hbr⟩ := h
  rw [SimpleGraph.isBridge_iff] at hbr
  push Not at hbr
  have hr : (F \ SimpleGraph.fromEdgeSet {s(a, b)}).Reachable a b := hbr
  have hmem : s(a, b) ∈ F.edgeFinset := by simpa using hab
  set E := F.edgeFinset.erase s(a, b) with hE
  have hE' : SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin v)))
      = F \ SimpleGraph.fromEdgeSet {s(a, b)} := by
    ext x y
    simp only [hE, coe_erase, SimpleGraph.fromEdgeSet_adj, Set.mem_sdiff, SimpleGraph.sdiff_adj,
      SimpleGraph.coe_edgeFinset, SimpleGraph.mem_edgeSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun h => h2 h.1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun h => h2 ⟨h, h1.ne⟩⟩, h1.ne⟩
  have h0 : chiG (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin v))) : Set (Sym2 (Fin v)))) = v := by
    rw [coe_empty, SimpleGraph.fromEdgeSet_empty]
    unfold chiG
    have : Function.Bijective (⊥ : SimpleGraph (Fin v)).connectedComponentMk := by
      refine ⟨fun x y h => ?_, Quot.mk_surjective⟩
      exact SimpleGraph.reachable_bot.1 (SimpleGraph.ConnectedComponent.exact h)
    rw [← Nat.card_eq_of_bijective _ this, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h1 : v ≤ chiG (F \ SimpleGraph.fromEdgeSet {s(a, b)}) + E.card := by
    have h := chiG_le_add ((∅ : Finset (Sym2 (Fin v))) : Set (Sym2 (Fin v))) E
    rw [h0] at h
    rwa [coe_empty, Set.empty_union, hE'] at h
  have h2 : chiG (F \ SimpleGraph.fromEdgeSet {s(a, b)}) ≤ chiG F := by
    have hle : F \ SimpleGraph.fromEdgeSet {s(a, b)} ≤ F := sdiff_le
    have key : ∀ x y, F.Reachable x y → (F \ SimpleGraph.fromEdgeSet {s(a, b)}).Reachable x y := by
      intro x y h
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail y z _ hyz ih =>
        refine ih.trans ?_
        by_cases he : s(y, z) = s(a, b)
        · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hr, hr.symm]
        · refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
          exact ⟨hyz, fun h => he h.1⟩
    have hwd : ∀ c : F.ConnectedComponent, ∃ d : (F \ SimpleGraph.fromEdgeSet {s(a, b)}).ConnectedComponent,
        d.map (SimpleGraph.Hom.ofLE hle) = c := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x => exact ⟨(F \ SimpleGraph.fromEdgeSet {s(a, b)}).connectedComponentMk x, rfl⟩
    choose g hg using hwd
    have : Function.Surjective g := by
      intro d
      induction d using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        refine ⟨F.connectedComponentMk x, ?_⟩
        have h := hg (F.connectedComponentMk x)
        revert h
        generalize g (F.connectedComponentMk x) = d
        induction d using SimpleGraph.ConnectedComponent.ind with
        | _ y =>
          intro h
          exact SimpleGraph.ConnectedComponent.sound (key _ _ (SimpleGraph.ConnectedComponent.exact h))
    exact Nat.card_le_card_of_surjective g this
  have h3 : E.card + 1 = F.edgeFinset.card := card_erase_add_one hmem
  omega

/-! ## Homomorphisms of forests into regular graphs -/

/-- Number of homomorphisms. -/
def homc {V : Type*} [Fintype V] {N : ℕ} (F : SimpleGraph V) (G : SimpleGraph (Fin N)) : ℕ :=
  (univ.filter fun x : V → Fin N => ∀ a b, F.Adj a b → G.Adj (x a) (x b)).card

lemma exists_leaf {V : Type*} [Fintype V] (F : SimpleGraph V) (hF : F.IsAcyclic)
    (h : ∃ a b, F.Adj a b) : ∃ w u, F.Adj w u ∧ ∀ y, F.Adj w y → y = u := by
  obtain ⟨a, b, hab⟩ := h
  set C := F.connectedComponentMk a with hC
  have ha : a ∈ C.supp := rfl
  have hb : b ∈ C.supp := SimpleGraph.ConnectedComponent.sound hab.symm.reachable
  have htree : C.toSimpleGraph.IsTree :=
    ⟨C.connected_toSimpleGraph, hF.comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective⟩
  have : Nontrivial C := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab.ne (congrArg Subtype.val h)⟩⟩
  have : Fintype C := Fintype.ofFinite _
  obtain ⟨w, hw⟩ := htree.exists_vert_degree_one_of_nontrivial
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hw
  obtain ⟨u, hu, huniq⟩ := hw
  refine ⟨w.1, u.1, hu, fun y hy => ?_⟩
  have hyC : y ∈ C.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← w.2]
    exact SimpleGraph.ConnectedComponent.sound hy.symm.reachable
  exact congrArg Subtype.val (huniq ⟨y, hyC⟩ hy)

lemma homc_forest (N j : ℕ) : ∀ (m : ℕ) (V : Type) [Fintype V] (F : SimpleGraph V),
    Fintype.card V = m → F.IsAcyclic → ∃ h : ℕ, ∀ G ∈ regs N j, homc F G = h := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ F hm hF
    by_cases he : ∃ a b, F.Adj a b
    swap
    · refine ⟨Fintype.card (V → Fin N), fun G _ => ?_⟩
      unfold homc
      rw [filter_true_of_mem fun x _ a b hab => absurd ⟨a, b, hab⟩ he, card_univ]
    obtain ⟨w, u, hwu, huniq⟩ := exists_leaf F hF he
    set F' : SimpleGraph {a : V // a ≠ w} := F.comap Subtype.val with hF'
    have hcard : Fintype.card {a : V // a ≠ w} < m := by
      rw [← hm]
      exact Fintype.card_subtype_lt (x := w) (fun h => h rfl)
    obtain ⟨h, hh⟩ := ih _ hcard _ F' rfl
      (hF.comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective)
    refine ⟨h * j, fun G hG => ?_⟩
    have huw : u ≠ w := hwu.ne'
    set P := univ.filter fun x : {a : V // a ≠ w} → Fin N =>
      ∀ a b, F'.Adj a b → G.Adj (x a) (x b) with hP
    have hfib : homc F G = (P.sigma fun x => univ.filter (G.Adj (x ⟨u, huw⟩))).card := by
      unfold homc
      refine card_bij' (fun x _ => ⟨fun a => x a.1, x w⟩)
        (fun p _ a => if h : a = w then p.2 else p.1 ⟨a, h⟩) ?_ ?_ ?_ ?_
      · intro x hx
        have h1 := (mem_filter.1 hx).2
        refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, fun a b hab => h1 _ _ hab⟩,
          mem_filter.2 ⟨mem_univ _, h1 _ _ hwu.symm⟩⟩
      · rintro ⟨x, y⟩ hp
        obtain ⟨h1, h2⟩ := mem_sigma.1 hp
        have h1' := (mem_filter.1 h1).2
        have h2' := (mem_filter.1 h2).2
        refine mem_filter.2 ⟨mem_univ _, fun a b hab => ?_⟩
        by_cases ha : a = w
        · subst ha
          have hb : b = u := huniq b hab
          subst hb
          simp only [dif_pos, dif_neg huw]
          exact h2'.symm
        by_cases hb : b = w
        · subst hb
          have ha' : a = u := huniq a hab.symm
          subst ha'
          simp only [dif_pos, dif_neg huw]
          exact h2'
        simp only [dif_neg ha, dif_neg hb]
        exact h1' ⟨a, ha⟩ ⟨b, hb⟩ hab
      · intro x _
        funext a
        by_cases ha : a = w
        · subst ha; simp
        · simp [ha]
      · rintro ⟨x, y⟩ _
        have e1 : (fun a : {a : V // a ≠ w} => if h : a.1 = w then y else x ⟨a.1, h⟩) = x := by
          funext a
          rw [dif_neg a.2]
        simp only [dif_pos, e1]
    rw [hfib, card_sigma]
    have hdeg : ∀ x ∈ P, (univ.filter (G.Adj (x ⟨u, huw⟩))).card = j :=
      fun x _ => by
        have h := (mem_filter.1 hG).2 (x ⟨u, huw⟩)
        convert h
    rw [sum_congr rfl hdeg, sum_const, smul_eq_mul]
    refine congrArg (· * j) ?_
    have h' := hh G hG
    unfold homc at h'
    convert h'

end

end OneFactorizations.Cumulants
