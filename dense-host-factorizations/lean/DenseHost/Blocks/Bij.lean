module

public import DenseHost.Blocks.Plan
public import OneFactorizations.Glue

@[expose] public section

/-!
# The step `StepBij`: the three counts as numbers of simple perfect matchings of places
-/

namespace DenseHost.Blocks

open Finset Filter Equiv OneFactorizations OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

variable {N k : ℕ} {G : SimpleGraph (Fin N)}

lemma mem_pms {κ : Type} {lab : Pl N k → κ} {ω : Perm (Pl N k)} :
    ω ∈ pms G lab ↔ (∀ a, ω (ω a) = a) ∧ ∀ a, lab a = lab (ω a) ∧ G.Adj a.1 (ω a).1 := by
  simp [pms, LK]

/-- The matching of places given by a tuple of permutations: the half-edge is kept. -/
abbrev join (c : Fin k → Perm (Fin N)) : Perm (Pl N k) := Equiv.prodCongrLeft c

lemma join_apply (c : Fin k → Perm (Fin N)) (a : Pl N k) : join c a = (c a.2 a.1, a.2) := rfl

lemma join_inj {c d : Fin k → Perm (Fin N)} (h : join c = join d) : c = d := by
  funext i
  refine Equiv.ext fun v => ?_
  have := congrArg (fun e : Perm (Pl N k) => (e (v, i)).1) h
  exact this

/-- A matching of places which keeps the half-edge is a tuple. -/
lemma exists_join (ω : Perm (Pl N k)) (h2 : ∀ a, ω (ω a) = a) (hk : ∀ a, (ω a).2 = a.2) :
    ∃ c : Fin k → Perm (Fin N), ω = join c ∧ ∀ i v, c i (c i v) = v := by
  have e : ∀ a, ω a = ((ω a).1, a.2) := fun a => Prod.ext rfl (hk a)
  have inv : ∀ i v, (ω ((ω (v, i)).1, i)).1 = v := fun i v => by
    rw [← e (v, i), h2]
  refine ⟨fun i => Function.Involutive.toPerm (fun v => (ω (v, i)).1) (inv i), ?_, inv⟩
  exact Equiv.ext fun a => e a

lemma simple_join (c : Fin k → Perm (Fin N)) : Simple (join c) ↔ ∀ i j, i ≠ j → ∀ v, c i v ≠ c j v := by
  constructor
  · intro h i j hij v
    exact h (v, i) (v, j) (fun e => hij (Prod.ext_iff.1 e).2) rfl
  · rintro h ⟨v, i⟩ ⟨w, j⟩ hab (rfl : v = w)
    exact h i j (fun e => hab (by rw [e])) v

/-- Tuples of disjoint perfect matchings of `G`. -/
def disj (G : SimpleGraph (Fin N)) (k : ℕ) : Finset (Fin k → Perm (Fin N)) :=
  univ.filter fun c => IsPartial c ∧ ∀ i v, G.Adj v (c i v)

lemma mem_disj {c : Fin k → Perm (Fin N)} :
    c ∈ disj G k ↔ IsPartial c ∧ ∀ i v, G.Adj v (c i v) := by simp [disj]

/-- Membership of `join c` in the simple matchings, for a labelling which `join c` preserves. -/
lemma join_mem {κ : Type} {lab : Pl N k → κ} {c : Fin k → Perm (Fin N)} (hc : c ∈ disj G k)
    (hl : ∀ a, lab a = lab (join c a)) : join c ∈ (pms G lab).filter Simple := by
  rw [mem_disj] at hc
  rw [mem_filter, mem_pms]
  refine ⟨⟨fun a => ?_, fun a => ⟨hl a, hc.2 _ _⟩⟩, (simple_join c).2 fun i j h => hc.1.2 h⟩
  rw [join_apply, join_apply]
  exact Prod.ext ((hc.1.1 a.2).2 a.1) rfl

lemma mem_disj_of_join {κ : Type} {lab : Pl N k → κ} {c : Fin k → Perm (Fin N)}
    (h : join c ∈ (pms G lab).filter Simple) (inv : ∀ i v, c i (c i v) = v) : c ∈ disj G k := by
  rw [mem_filter, mem_pms] at h
  have adj : ∀ i v, G.Adj v (c i v) := fun i v => (h.1.2 (v, i)).2
  exact mem_disj.2 ⟨⟨fun i => ⟨fun v => (adj i v).ne', inv i⟩, fun i j hij => (simple_join c).1 h.2 i j hij⟩, adj⟩

lemma tuples_eq : tuples G k = ((pms (k := k) G fun a => a.2).filter Simple).card := by
  show (disj G k).card = _
  refine card_bij (fun c _ => join c) (fun c hc => join_mem hc fun _ => rfl) (fun _ _ _ _ h => join_inj h) ?_
  intro ω hω
  have h := hω
  rw [mem_filter, mem_pms] at h
  obtain ⟨c, rfl, inv⟩ := exists_join ω h.1.1 (fun a => (h.1.2 a).1.symm)
  exact ⟨c, mem_disj_of_join hω inv, rfl⟩

/-! ## `S_k` -/

/-- The colourings of `F` by `k` matchings. -/
def colourings (F : SimpleGraph (Fin N)) (k : ℕ) : Finset (Fin k → Perm (Fin N)) :=
  univ.filter fun c => IsPartial c ∧ ∀ u v, F.Adj u v ↔ ∃ i, c i u = v

lemma mem_colourings {F : SimpleGraph (Fin N)} {c : Fin k → Perm (Fin N)} :
    c ∈ colourings F k ↔ IsPartial c ∧ ∀ u v, F.Adj u v ↔ ∃ i, c i u = v := by simp [colourings]

lemma Col_eq (F : SimpleGraph (Fin N)) : Col k F = (colourings F k).card := rfl

lemma factor_of_disj {c : Fin k → Perm (Fin N)} (hc : c ∈ disj G k) :
    colourGraph c ∈ factors G k ∧ c ∈ colourings (colourGraph c) k := by
  rw [mem_disj] at hc
  refine ⟨mem_factors.2 ⟨colourGraph_mem_regs hc.1, fun u v h => ?_⟩, mem_colourings.2 ⟨hc.1, colourGraph_adj hc.1⟩⟩
  obtain ⟨i, rfl⟩ := (colourGraph_adj hc.1 _ _).1 h
  exact hc.2 i u

lemma disj_of_factor {F : SimpleGraph (Fin N)} (hF : F ∈ factors G k) {c : Fin k → Perm (Fin N)}
    (hc : c ∈ colourings F k) : c ∈ disj G k ∧ colourGraph c = F := by
  rw [mem_colourings] at hc
  refine ⟨mem_disj.2 ⟨hc.1, fun i v => (mem_factors.1 hF).2 ((hc.2 _ _).2 ⟨i, rfl⟩)⟩, ?_⟩
  ext u v
  rw [colourGraph_adj hc.1, hc.2]

/-- Pairs of colourings of the same factor. -/
def pairs (G : SimpleGraph (Fin N)) (k : ℕ) : Finset ((Fin k → Perm (Fin N)) × (Fin k → Perm (Fin N))) :=
  (disj G k ×ˢ disj G k).filter fun q => colourGraph q.1 = colourGraph q.2

lemma sum_col_sq : ∑ F ∈ factors G k, Col k F ^ 2 = (pairs G k).card := by
  have h : ∀ q ∈ pairs G k, colourGraph q.1 ∈ factors G k := fun q hq =>
    (factor_of_disj (mem_product.1 (mem_filter.1 hq).1).1).1
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun F hF => ?_
  have : (pairs G k).filter (fun q => colourGraph q.1 = F) = colourings F k ×ˢ colourings F k := by
    ext q
    simp only [pairs, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h4 ▸ (factor_of_disj h1).2, (h3.symm.trans h4) ▸ (factor_of_disj h2).2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨d1, e1⟩ := disj_of_factor hF h1
      obtain ⟨d2, e2⟩ := disj_of_factor hF h2
      exact ⟨⟨⟨d1, d2⟩, e1.trans e2.symm⟩, e1⟩
  rw [this, card_product, Col_eq, sq]

/-- The permutation at `v` which sends the colour in `c` to the colour in `d` of the same edge. -/
lemma exists_sig {c d : Fin k → Perm (Fin N)} (hc : IsPartial c) (hd : IsPartial d)
    (h : colourGraph c = colourGraph d) (v : Fin N) : ∃ s : Perm (Fin k), ∀ a, d (s a) v = c a v := by
  have ex : ∀ a, ∃ b, d b v = c a v := fun a => by
    rw [← colourGraph_adj hd, ← h, colourGraph_adj hc]
    exact ⟨a, rfl⟩
  choose s hs using ex
  have inj : Function.Injective s := fun a a' e => by
    by_contra hne
    exact hc.2 hne v (by rw [← hs a, ← hs a', e])
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 inj), hs⟩

lemma pairs_eq : (pairs G k).card = ∑ σ : Fin N → Perm (Fin k), ((pms G (labP σ)).filter Simple).card := by
  rw [← card_sigma]
  have ex : ∀ q ∈ pairs G k, ∀ v, ∃ s : Perm (Fin k), ∀ a, q.2 (s a) v = q.1 a v := fun q hq v => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨d1, d2⟩ := mem_product.1 h1
    exact exists_sig (mem_disj.1 d1).1 (mem_disj.1 d2).1 h2 v
  choose s hs using ex
  refine card_bij (fun q hq => ⟨s q hq, join q.1⟩) ?_ ?_ ?_
  · intro q hq
    rw [mem_sigma]
    refine ⟨mem_univ _, join_mem (mem_product.1 (mem_filter.1 hq).1).1 fun a => ?_⟩
    obtain ⟨v, i⟩ := a
    refine Prod.ext rfl ?_
    show s q hq v i = s q hq (q.1 i v) i
    have d1 := (mem_disj.1 (mem_product.1 (mem_filter.1 hq).1).1).1
    have d2 := (mem_disj.1 (mem_product.1 (mem_filter.1 hq).1).2).1
    set u := q.1 i v with hu
    have e1 : q.2 (s q hq v i) v = u := hs q hq v i
    have e2 : q.2 (s q hq u i) u = v := by rw [hs q hq u i, hu]; exact (d1.1 i).2 v
    have e3 : q.2 (s q hq v i) u = v := by rw [← e1]; exact (d2.1 _).2 v
    by_contra hne
    exact d2.2 hne u (e3.trans e2.symm)
  · intro q hq q' hq' e
    rw [Sigma.mk.inj_iff] at e
    obtain ⟨e1, e2⟩ := e
    have e2' := join_inj (eq_of_heq e2)
    refine Prod.ext e2' (funext fun b => Equiv.ext fun v => ?_)
    have h1 := hs q hq v ((s q hq v).symm b)
    have h2 := hs q' hq' v ((s q hq v).symm b)
    rw [← congrFun e1 v] at h2
    rw [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2, e2']
  · rintro ⟨σ, ω⟩ hb
    have hω := (mem_sigma.1 hb).2
    have h := hω
    rw [mem_filter, mem_pms] at h
    obtain ⟨c, rfl, inv⟩ := exists_join ω h.1.1 (fun a => (congrArg Prod.fst (h.1.2 a).1).symm)
    have hc : c ∈ disj G k := mem_disj_of_join hω inv
    have hσ : ∀ i v, σ (c i v) i = σ v i := fun i v => (congrArg Prod.snd (h.1.2 (v, i)).1).symm
    -- the second colouring
    have inv2 : ∀ b v, c ((σ (c ((σ v).symm b) v)).symm b) (c ((σ v).symm b) v) = v := by
      intro b v
      have e : (σ (c ((σ v).symm b) v)).symm b = (σ v).symm b := by
        rw [Equiv.symm_apply_eq, hσ, Equiv.apply_symm_apply]
      rw [e, inv]
    set d : Fin k → Perm (Fin N) := fun b =>
      Function.Involutive.toPerm (fun v => c ((σ v).symm b) v) (inv2 b) with hd
    have dapp : ∀ b v, d b v = c ((σ v).symm b) v := fun _ _ => rfl
    have hc' := mem_disj.1 hc
    have hdd : d ∈ disj G k := by
      refine mem_disj.2 ⟨⟨fun b => ⟨fun v => (hc'.2 _ v).ne', inv2 b⟩, fun b b' hbb v e => ?_⟩, fun b v => hc'.2 _ v⟩
      rw [dapp, dapp] at e
      have : (σ v).symm b = (σ v).symm b' := by
        by_contra hne
        exact hc'.1.2 hne v e
      exact hbb ((σ v).symm.injective this)
    have hg : colourGraph c = colourGraph d := by
      ext u v
      rw [colourGraph_adj hc'.1, colourGraph_adj (mem_disj.1 hdd).1]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨σ u i, by rw [dapp, Equiv.symm_apply_apply]⟩
      · rintro ⟨b, rfl⟩
        exact ⟨(σ u).symm b, (dapp b u).symm⟩
    have hq : (c, d) ∈ pairs G k := mem_filter.2 ⟨mem_product.2 ⟨hc, hdd⟩, hg⟩
    refine ⟨(c, d), hq, ?_⟩
    have : s (c, d) hq = σ := by
      funext v
      refine Equiv.ext fun a => ?_
      have e1 : d (s (c, d) hq v a) v = c a v := hs (c, d) hq v a
      have e2 : d (σ v a) v = c a v := by rw [dapp, Equiv.symm_apply_apply]
      by_contra hne
      exact (mem_disj.1 hdd).1.2 hne v (e1.trans e2.symm)
    simp only [this]

/-! ## `N_k` -/

/-- The graph of the links. -/
def linkGraph (G : SimpleGraph (Fin N)) (ω : Perm (Pl N k)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => ∃ i j, ω (u, i) = (v, j)

/-- The neighbours of `v` in `F`. -/
abbrev Nb (F : SimpleGraph (Fin N)) (v : Fin N) := {u // F.Adj v u}

lemma card_Nb {F : SimpleGraph (Fin N)} (hF : F ∈ factors G k) (v : Fin N) : Fintype.card (Nb F v) = k := by
  rw [Fintype.card_subtype]
  have := (mem_factors.1 hF).1
  exact (mem_filter.1 this).2 v

/-- The matching of places given by a labelling of the neighbours at each vertex. -/
def halves (F : SimpleGraph (Fin N)) (e : ∀ v, Fin k ≃ Nb F v) : Perm (Pl N k) :=
  Function.Involutive.toPerm
    (fun a => ((e a.1 a.2).1, (e (e a.1 a.2).1).symm ⟨a.1, (e a.1 a.2).2.symm⟩))
    (by
      rintro ⟨v, i⟩
      have h : ∀ (u : Fin N) (hu : F.Adj u v), u = u → (e u ((e u).symm ⟨v, hu⟩)).1 = v :=
        fun u hu _ => by rw [Equiv.apply_symm_apply]
      set u := (e v i).1 with hu
      have hadj : F.Adj v u := (e v i).2
      have h1 : (e u ((e u).symm ⟨v, hadj.symm⟩)).1 = v := h u hadj.symm rfl
      refine Prod.ext h1 ?_
      show (e (e u ((e u).symm ⟨v, hadj.symm⟩)).1).symm ⟨u, _⟩ = i
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      show u = (e (e u ((e u).symm ⟨v, hadj.symm⟩)).1 i).1
      rw [h1, hu])

lemma halves_fst (F : SimpleGraph (Fin N)) (e : ∀ v, Fin k ≃ Nb F v) (v : Fin N) (i : Fin k) :
    (halves F e (v, i)).1 = (e v i).1 := rfl

lemma halves_mem {F : SimpleGraph (Fin N)} (hF : F ∈ factors G k) (e : ∀ v, Fin k ≃ Nb F v) :
    halves F e ∈ (pms (k := k) G fun _ => ()).filter Simple ∧ linkGraph G (halves F e) = F := by
  refine ⟨mem_filter.2 ⟨mem_pms.2 ⟨fun a => ?_, fun a => ⟨rfl, ?_⟩⟩, ?_⟩, ?_⟩
  · unfold halves
    exact Function.Involutive.toPerm_involutive _ a
  · exact (mem_factors.1 hF).2 (e a.1 a.2).2
  · rintro ⟨v, i⟩ ⟨w, j⟩ hab (rfl : v = w) h
    rw [halves_fst, halves_fst] at h
    exact hab (by rw [(e v).injective (Subtype.ext h)])
  · ext u v
    simp only [linkGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨i, j, h⟩ | ⟨i, j, h⟩⟩
      · have := congrArg Prod.fst h
        rw [halves_fst] at this
        have h2 := (e u i).2
        rwa [this] at h2
      · have := congrArg Prod.fst h
        rw [halves_fst] at this
        have h2 := (e v i).2
        rw [this] at h2
        exact h2.symm
    · intro h
      refine ⟨h.ne, Or.inl ⟨(e u).symm ⟨v, h⟩, (halves F e (u, (e u).symm ⟨v, h⟩)).2, Prod.ext ?_ rfl⟩⟩
      rw [halves_fst, Equiv.apply_symm_apply]

/-- A simple matching of places gives, at each vertex, a labelling of its neighbours in the graph of the links. -/
lemma exists_halves {ω : Perm (Pl N k)} (h : ω ∈ (pms (k := k) G fun _ => ()).filter Simple) :
    linkGraph G ω ∈ factors G k ∧ ∃ e : ∀ v, Fin k ≃ Nb (linkGraph G ω) v, halves (linkGraph G ω) e = ω := by
  rw [mem_filter, mem_pms] at h
  obtain ⟨⟨h2, h3⟩, hs⟩ := h
  have adj : ∀ u v, (linkGraph G ω).Adj u v ↔ ∃ i, (ω (u, i)).1 = v := by
    intro u v
    simp only [linkGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨i, j, h⟩ | ⟨i, j, h⟩⟩
      · exact ⟨i, by rw [h]⟩
      · exact ⟨j, by rw [← h, h2]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(h3 (u, i)).2.ne, Or.inl ⟨i, (ω (u, i)).2, rfl⟩⟩
  have mk : ∀ v i, (linkGraph G ω).Adj v (ω (v, i)).1 := fun v i => (adj _ _).2 ⟨i, rfl⟩
  have bij : ∀ v, Function.Bijective (fun i => (⟨(ω (v, i)).1, mk v i⟩ : Nb (linkGraph G ω) v)) := by
    refine fun v => ⟨fun i j e => ?_, fun ⟨u, hu⟩ => ?_⟩
    · by_contra hne
      exact hs (v, i) (v, j) (fun x => hne (Prod.ext_iff.1 x).2) rfl (Subtype.ext_iff.1 e)
    · obtain ⟨i, hi⟩ := (adj _ _).1 hu
      exact ⟨i, Subtype.ext hi⟩
  set e : ∀ v, Fin k ≃ Nb (linkGraph G ω) v := fun v => Equiv.ofBijective _ (bij v) with he
  have ev : ∀ v i, (e v i).1 = (ω (v, i)).1 := fun _ _ => rfl
  refine ⟨mem_factors.2 ⟨mem_filter.2 ⟨mem_univ _, fun v => ?_⟩, fun u v h => ?_⟩, e, ?_⟩
  · have := Fintype.card_congr (e v)
    rw [Fintype.card_fin, Fintype.card_subtype] at this
    exact this.symm
  · obtain ⟨i, rfl⟩ := (adj _ _).1 h
    exact (h3 (u, i)).2
  · refine Equiv.ext fun a => ?_
    obtain ⟨v, i⟩ := a
    refine Prod.ext (by rw [halves_fst, ev]) ?_
    show (e (e v i).1).symm ⟨v, _⟩ = (ω (v, i)).2
    rw [Equiv.symm_apply_eq]
    apply Subtype.ext
    show v = (ω ((ω (v, i)).1, (ω (v, i)).2)).1
    rw [Prod.mk.eta, h2]

lemma halves_inj {F : SimpleGraph (Fin N)} {e e' : ∀ v, Fin k ≃ Nb F v} (h : halves F e = halves F e') : e = e' := by
  funext v
  refine Equiv.ext fun i => Subtype.ext ?_
  rw [← halves_fst F e, ← halves_fst F e', h]

lemma factors_mul : (factors G k).card * k.factorial ^ N = ((pms (k := k) G fun _ => ()).filter Simple).card := by
  have h : ∀ ω ∈ (pms (k := k) G fun _ => ()).filter Simple, linkGraph G ω ∈ factors G k :=
    fun ω hω => (exists_halves hω).1
  rw [card_eq_sum_card_fiberwise h, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun F hF => ?_
  have c : Fintype.card (∀ v : Fin N, Fin k ≃ Nb F v) = k.factorial ^ N := by
    rw [Fintype.card_pi]
    have : ∀ v, Fintype.card (Fin k ≃ Nb F v) = k.factorial := fun v => by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_Nb hF])), Fintype.card_fin]
    simp only [this, prod_const, card_univ, Fintype.card_fin]
  rw [← c, ← card_univ]
  refine card_bij (fun e _ => halves F e) (fun e _ => ?_) (fun _ _ _ _ h => halves_inj h) fun ω hω => ?_
  · exact mem_filter.2 (halves_mem hF e)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hω
    subst h2
    obtain ⟨e, he⟩ := (exists_halves h1).2
    exact ⟨e, mem_univ _, he⟩

/-! ## The product over independent colours -/

/-- The perfect matchings of `G`. -/
def PM (G : SimpleGraph (Fin N)) : Finset (Perm (Fin N)) :=
  univ.filter fun τ => (∀ v, τ (τ v) = v) ∧ ∀ v, G.Adj v (τ v)

lemma card_pms_colour (lab : Pl N k → Fin k) (hlab : ∀ a b : Pl N k, lab a = lab b ↔ a.2 = b.2) :
    (pms G lab).card = (PM G).card ^ k := by
  have e : (PM G).card ^ k = (Fintype.piFinset fun _ : Fin k => PM G).card := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  rw [e]
  symm
  refine card_bij (fun c _ => join c) (fun c hc => ?_) (fun _ _ _ _ h => join_inj h) fun ω hω => ?_
  · rw [Fintype.mem_piFinset] at hc
    have hc' := fun i => (mem_filter.1 (hc i)).2
    exact mem_pms.2 ⟨fun a => Prod.ext ((hc' a.2).1 a.1) rfl, fun a => ⟨(hlab _ _).2 rfl, (hc' a.2).2 a.1⟩⟩
  · rw [mem_pms] at hω
    obtain ⟨c, rfl, inv⟩ := exists_join ω hω.1 (fun a => ((hlab _ _).1 (hω.2 a).1).symm)
    exact ⟨c, Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, inv i, fun v => (hω.2 (v, i)).2⟩, rfl⟩

lemma pms_prod : (pms (k := k) G fun a => a.2).card = (pms (k := 1) G fun _ => ()).card ^ k := by
  have h1 : pms (k := 1) G (fun _ => ()) = pms (k := 1) G (fun a => a.2) := by
    ext ω
    simp only [mem_pms, true_and]
    refine and_congr Iff.rfl (forall_congr' fun a => ?_)
    exact (and_iff_right (Subsingleton.elim _ _)).symm
  rw [h1, card_pms_colour _ fun _ _ => Iff.rfl, card_pms_colour _ fun _ _ => Iff.rfl, pow_one]

theorem stepBij : StepBij := fun _ _ _ =>
  ⟨tuples_eq, factors_mul, sum_col_sq.trans pairs_eq, pms_prod⟩

end

end DenseHost.Blocks
