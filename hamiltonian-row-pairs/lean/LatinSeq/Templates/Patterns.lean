module

public import LatinSeq.Steps
public import OneFactorizations.Cumulants.Graphs

@[expose] public section

/-!
# Bipartite patterns: components, cycles, forests, quotients

A constant plus a combination of injective counts of patterns with a cycle: the forests are absorbed, since the
number of homomorphisms of a forest into a `j`-regular bipartite graph does not depend on the graph.

Origin. The reduction of `log Z` to finitely many subgraph counts, the forests giving constants, is in Mira, preprint
hexagon:2612.02237v1, Appendix A and Section 2.2.
-/

namespace LatinSeq.Tpl

open Finset Filter OneFactorizations.Cumulants
open scoped Classical

noncomputable section

variable {n v w : ℕ}

/-! ## The graph of a pattern -/

lemma graph_eq (H : Pat v w) :
    H.graph = SimpleGraph.fromEdgeSet
      ((H.image fun e => s(Sum.inl e.1, Sum.inr e.2) : Finset (Sym2 (Fin v ⊕ Fin w))) : Set _) := by
  ext x y
  simp only [Pat.graph, SimpleGraph.fromRel_adj, SimpleGraph.fromEdgeSet_adj, coe_image, Set.mem_image,
    mem_coe]
  rw [and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro (⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩)
    · exact ⟨e, he, rfl⟩
    · exact ⟨e, he, Sym2.eq_swap⟩
  · rintro ⟨e, he, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨e, he, rfl, rfl⟩
    · exact Or.inr ⟨e, he, rfl, rfl⟩

lemma adj_lr (H : Pat v w) (a : Fin v) (b : Fin w) : H.graph.Adj (.inl a) (.inr b) ↔ (a, b) ∈ H := by
  simp only [Pat.graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, (⟨e, he, h1, h2⟩ | ⟨e, -, h1, -⟩)⟩
    · rw [Sum.inl_injective h1, Sum.inr_injective h2]; exact he
    · exact absurd h1 (by simp)
  · exact fun h => ⟨by simp, Or.inl ⟨_, h, rfl, rfl⟩⟩

lemma adj_sides (H : Pat v w) {x y} (h : H.graph.Adj x y) : x.isRight = !y.isRight := by
  simp only [Pat.graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, -, rfl, rfl⟩ | ⟨e, -, rfl, rfl⟩ <;> rfl

lemma comps_eq (H : Pat v w) : comps H = chiG H.graph := rfl

lemma comps_le_add {E F : Pat v w} (h : E ⊆ F) : comps E ≤ comps F + (F.card - E.card) := by
  set f : Fin v × Fin w → Sym2 (Fin v ⊕ Fin w) := fun e => s(Sum.inl e.1, Sum.inr e.2) with hf
  have h1 := chiG_le_add ((E.image f : Finset _) : Set (Sym2 (Fin v ⊕ Fin w))) ((F \ E).image f)
  have e : ((E.image f : Finset _) : Set (Sym2 (Fin v ⊕ Fin w))) ∪ (((F \ E).image f : Finset _) : Set _) =
      ((F.image f : Finset _) : Set _) := by
    rw [← coe_union, ← image_union, union_sdiff_of_subset h]
  rw [e, ← graph_eq, ← graph_eq] at h1
  rw [comps_eq, comps_eq]
  refine h1.trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
  rw [card_sdiff_of_subset h]

/-! ## Patterns with a cycle -/

lemma card_graph_edges (H : Pat v w) : H.graph.edgeFinset.card = H.card := by
  have e : H.graph.edgeFinset = H.image fun e => s(Sum.inl e.1, Sum.inr e.2) := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, graph_eq, SimpleGraph.fromEdgeSet_adj,
        mem_coe, and_iff_left_of_imp]
      intro h
      obtain ⟨e, -, h⟩ := mem_image.1 h
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rw [e, card_image_of_injective]
  intro a b h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact Prod.ext (Sum.inl_injective h1) (Sum.inr_injective h2)
  · exact absurd h1 (by simp)

lemma card_add_comps {H : Pat v w} (h : ¬H.graph.IsAcyclic) : v + w + 1 ≤ H.card + comps H := by
  set F : SimpleGraph (Fin (v + w)) := H.graph.map finSumFinEquiv.toEmbedding with hF
  have iso : H.graph ≃g F := SimpleGraph.Iso.map finSumFinEquiv H.graph
  have h1 := card_edges_add_chiG F (fun hc => h (iso.isAcyclic_iff.2 hc))
  have h2 : chiG F = comps H := (Nat.card_congr iso.connectedComponentEquiv).symm
  have h3 : ∀ i : Fintype F.edgeSet, (@SimpleGraph.edgeFinset _ F i).card = H.card := by
    intro i
    refine Eq.trans ?_ (card_graph_edges H)
    convert iso.card_edgeFinset_eq.symm
  rw [h2] at h1
  exact h1.trans_eq (congrArg (· + comps H) (h3 _))

lemma hasCycle_of {H : Pat v w} (h : ¬H.graph.IsAcyclic) : HasCycle H := by
  -- a cycle starting at a column
  obtain ⟨u, c, hc⟩ : ∃ (a : Fin v) (c : H.graph.Walk (.inl a) (.inl a)), c.IsCycle := by
    unfold SimpleGraph.IsAcyclic at h
    push Not at h
    obtain ⟨u, c, hc⟩ := h
    rcases u with a | b
    · exact ⟨a, c, hc⟩
    have h3 := hc.three_le_length
    have h1 := c.adj_getVert_succ (show 0 < c.length by omega)
    rw [c.getVert_zero, zero_add] at h1
    have h2 := adj_sides H h1
    rcases hx : c.getVert 1 with a | b'
    · have hm : (Sum.inl a : Fin v ⊕ Fin w) ∈ c.support := hx ▸ c.getVert_mem_support 1
      exact ⟨a, c.rotate _ hm, hc.rotate hm⟩
    · rw [hx] at h2
      exact absurd h2 (by simp)
  have h3 := hc.three_le_length
  have hside : ∀ t, t ≤ c.length → (c.getVert t).isRight = decide (t % 2 = 1) := by
    intro t
    induction t with
    | zero => intro _; rw [c.getVert_zero]; rfl
    | succ t ih =>
      intro ht
      have h1 := adj_sides H (c.adj_getVert_succ (show t < c.length by omega))
      rw [ih (by omega)] at h1
      have h2 : (c.getVert (t + 1)).isRight = !decide (t % 2 = 1) := by rw [h1, Bool.not_not]
      rw [h2]
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h, Nat.add_mod]
  have heven : c.length % 2 = 0 := by
    have := hside c.length le_rfl
    rw [c.getVert_length] at this
    have : ¬c.length % 2 = 1 := by simpa using this.symm
    omega
  obtain ⟨m, hm⟩ : ∃ m, c.length = 2 * m := ⟨c.length / 2, by omega⟩
  have hx : ∀ t : Fin m, ∃ a, c.getVert (2 * t.val) = .inl a := by
    intro t
    have := t.2
    have h := hside (2 * t.val) (by omega)
    rcases hv : c.getVert (2 * t.val) with a | b
    · exact ⟨a, rfl⟩
    · rw [hv] at h
      simp at h
  have hy : ∀ t : Fin m, ∃ b, c.getVert (2 * t.val + 1) = .inr b := by
    intro t
    have := t.2
    have h := hside (2 * t.val + 1) (by omega)
    rcases hv : c.getVert (2 * t.val + 1) with a | b
    · rw [hv] at h
      simp [Nat.add_mod] at h
    · exact ⟨b, rfl⟩
  choose x hx using hx
  choose y hy using hy
  have inj : ∀ a b, a < c.length → b < c.length → c.getVert a = c.getVert b → a = b := by
    intro a b ha hb h
    exact hc.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega) (by simp only [Set.mem_setOf_eq]; omega) h
  refine ⟨m, by omega, ⟨x, fun a b h => ?_⟩, ⟨y, fun a b h => ?_⟩, fun t => ?_⟩
  · have := a.2
    have := b.2
    have h1 := inj (2 * a.val) (2 * b.val) (by omega) (by omega) (by rw [hx a, hx b, h])
    exact Fin.ext (by omega)
  · have := a.2
    have := b.2
    have h1 := inj (2 * a.val + 1) (2 * b.val + 1) (by omega) (by omega) (by rw [hy a, hy b, h])
    exact Fin.ext (by omega)
  have ht := t.2
  constructor
  · have h1 := c.adj_getVert_succ (show 2 * t.val < c.length by omega)
    rw [hx t, hy t] at h1
    exact (adj_lr H _ _).1 h1
  · have h1 := c.adj_getVert_succ (show 2 * t.val + 1 < c.length by omega)
    have e : c.getVert (2 * t.val + 1 + 1) = .inl (x (finRotate m t)) := by
      rw [← hx (finRotate m t), OneFactorizations.Sequential.rot_val]
      rcases Nat.lt_or_ge (t.val + 1) m with h2 | h2
      · rw [Nat.mod_eq_of_lt h2]; congr 1
      · have e : t.val + 1 = m := by omega
        rw [e, Nat.mod_self, mul_zero, c.getVert_zero, show 2 * t.val + 1 + 1 = c.length by omega,
          c.getVert_length]
    rw [hy t, e] at h1
    exact (adj_lr H _ _).1 h1.symm

/-! ## Homomorphisms of forests into regular graphs -/

/-- The edge relation read from the side `s`. -/
def Rel (G : Bip n) (s : Bool) (i k : Fin n) : Prop := if s then G k i else G i k

lemma card_Rel {j : ℕ} {G : Bip n} (hG : G ∈ regs n j) (s : Bool) (i : Fin n) :
    (univ.filter (Rel G s i)).card = j := by
  have h := (mem_filter.1 hG).2
  cases s
  · have h1 := h.1 i
    unfold Rel
    simp only [Bool.false_eq_true, if_false]
    convert h1
  · have h1 := h.2 i
    unfold Rel
    simp only [if_true]
    convert h1

def homb {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (side : V → Bool) (G : Bip n) : ℕ :=
  (univ.filter fun x : V → Fin n => ∀ a b, F.Adj a b → Rel G (side a) (x a) (x b)).card

lemma homb_forest (n j : ℕ) : ∀ (m : ℕ) (V : Type) [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (side : V → Bool), (∀ a b, F.Adj a b → side a = !side b) → Fintype.card V = m → F.IsAcyclic →
    ∃ h : ℕ, ∀ G ∈ regs n j, homb F side G = h := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ _ F side hside hm hF
    by_cases he : ∃ a b, F.Adj a b
    swap
    · refine ⟨Fintype.card (V → Fin n), fun G _ => ?_⟩
      unfold homb
      rw [filter_true_of_mem fun x _ a b hab => absurd ⟨a, b, hab⟩ he, card_univ]
    obtain ⟨w, u, hwu, huniq⟩ := exists_leaf F hF he
    set F' : SimpleGraph {a : V // a ≠ w} := F.comap Subtype.val with hF'
    have hcard : Fintype.card {a : V // a ≠ w} < m := by
      rw [← hm]
      exact Fintype.card_subtype_lt (x := w) (fun h => h rfl)
    obtain ⟨h, hh⟩ := ih _ hcard _ F' (fun a => side a.1) (fun a b hab => hside _ _ hab) rfl
      (hF.comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective)
    refine ⟨h * j, fun G hG => ?_⟩
    have huw : u ≠ w := hwu.ne'
    have hflip : ∀ a b, F.Adj a b → ∀ i k : Fin n, Rel G (side a) i k → Rel G (side b) k i := by
      intro a b hab i k h
      rw [hside a b hab] at h
      cases hb : side b <;> simp_all [Rel]
    set P := univ.filter fun x : {a : V // a ≠ w} → Fin n =>
      ∀ a b, F'.Adj a b → Rel G (side a.1) (x a) (x b) with hP
    have hfib : homb F side G = (P.sigma fun x => univ.filter (Rel G (side u) (x ⟨u, huw⟩))).card := by
      unfold homb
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
        · have hb : b = u := huniq b (ha ▸ hab)
          have hbw : b ≠ w := hb ▸ huw
          simp only [dif_pos ha, dif_neg hbw]
          subst hb ha
          exact hflip _ _ hwu.symm _ _ h2'
        by_cases hb : b = w
        · have ha' : a = u := huniq a (hb ▸ hab.symm)
          simp only [dif_neg ha, dif_pos hb]
          subst ha' hb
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
    rw [hfib, card_sigma, sum_congr rfl fun x _ => card_Rel hG (side u) (x ⟨u, huw⟩), sum_const,
      smul_eq_mul]
    refine congrArg (· * j) ?_
    have h' := hh G hG
    unfold homb at h'
    convert h'

/-- The number of homomorphisms of a pattern. -/
def bhom (H : Pat v w) (G : Bip n) : ℝ :=
  ∑ φ : Fin v → Fin n, ∑ ψ : Fin w → Fin n, if (∀ e ∈ H, G (φ e.1) (ψ e.2)) then (1 : ℝ) else 0

lemma bhom_forest {H : Pat v w} (h : H.graph.IsAcyclic) (n j : ℕ) :
    ∃ c : ℝ, ∀ G ∈ regs n j, bhom H G = c := by
  obtain ⟨c, hc⟩ := homb_forest n j _ (Fin v ⊕ Fin w) H.graph Sum.isRight (fun a b h => adj_sides H h)
    rfl h
  refine ⟨c, fun G hG => ?_⟩
  rw [← hc G hG]
  unfold bhom homb
  rw [← sum_product', univ_product_univ, sum_boole]
  congr 1
  refine card_equiv (Equiv.sumArrowEquivProdArrow (Fin v) (Fin w) (Fin n)).symm fun p => ?_
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact absurd (adj_sides H hab) (by simp)
    · exact h (a, b) ((adj_lr H _ _).1 hab)
    · exact h (b, a) ((adj_lr H _ _).1 hab.symm)
    · exact absurd (adj_sides H hab) (by simp)
  · intro h e he
    exact h (.inl e.1) (.inr e.2) ((adj_lr H _ _).2 he)

/-! ## Quotients -/

/-- The image of `H` in the quotients. -/
def qp (S : Setoid (Fin v)) (T : Setoid (Fin w)) (H : Pat v w) : Pat (cl S) (cl T) :=
  H.image fun e => (qm S e.1, qm T e.2)

lemma inj_eq_sum (H : Pat v w) (G : Bip n) :
    inj H G = ∑ φ : Fin v ↪ Fin n, ∑ ψ : Fin w ↪ Fin n, if IsCopy H φ ψ G then (1 : ℝ) else 0 := by
  unfold inj
  rw [← sum_product', univ_product_univ, sum_boole]

lemma bhom_eq_sum (H : Pat v w) (G : Bip n) :
    bhom H G = ∑ p : Setoid (Fin v) × Setoid (Fin w), inj (qp p.1 p.2 H) G := by
  unfold bhom
  rw [sum_maps_eq, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  have e : ∀ φ : Fin (cl S) ↪ Fin n,
      (∑ ψ : Fin w → Fin n, if (∀ e ∈ H, G ((φ ∘ qm S) e.1) (ψ e.2)) then (1 : ℝ) else 0) =
        ∑ T : Setoid (Fin w), ∑ ψ : Fin (cl T) ↪ Fin n,
          if IsCopy (qp S T H) φ ψ G then (1 : ℝ) else 0 := by
    intro φ
    rw [sum_maps_eq]
    refine sum_congr rfl fun T _ => sum_congr rfl fun ψ _ => if_congr ?_ rfl rfl
    constructor
    · intro h x hx
      obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      exact h e he
    · intro h e he
      exact h _ (mem_image_of_mem _ he)
  rw [sum_congr rfl fun φ _ => e φ, sum_comm]
  exact sum_congr rfl fun T _ => (inj_eq_sum _ _).symm

lemma qm_bot_injective {k : ℕ} : Function.Injective (qm (⊥ : Setoid (Fin k))) := fun _ _ h => qm_eq.1 h

def botEquiv (k : ℕ) : Fin k ≃ Fin (cl (⊥ : Setoid (Fin k))) :=
  Equiv.ofBijective _ ⟨qm_bot_injective, qm_surj _⟩

lemma inj_bot (H : Pat v w) (G : Bip n) : inj (qp ⊥ ⊥ H) G = inj H G := by
  unfold inj
  congr 1
  refine card_equiv (Equiv.prodCongr (Equiv.embeddingCongr (botEquiv v).symm (Equiv.refl _))
    (Equiv.embeddingCongr (botEquiv w).symm (Equiv.refl _))) fun f => ?_
  have h1 : ∀ a, (Equiv.embeddingCongr (botEquiv v).symm (Equiv.refl (Fin n)) f.1) a = f.1 (qm ⊥ a) :=
    fun a => rfl
  have h2 : ∀ b, (Equiv.embeddingCongr (botEquiv w).symm (Equiv.refl (Fin n)) f.2) b = f.2 (qm ⊥ b) :=
    fun b => rfl
  simp only [mem_filter, mem_univ, true_and, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
  constructor
  · intro h e he
    rw [h1, h2]
    exact h _ (mem_image_of_mem _ he)
  · intro h x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    have := h e he
    rwa [h1, h2] at this

lemma cl_le (S : Setoid (Fin v)) : cl S ≤ v := by
  have h := Fintype.card_le_of_surjective _ (qm_surj S)
  rwa [Fintype.card_fin, Fintype.card_fin] at h

lemma cl_lt {S : Setoid (Fin v)} (hS : S ≠ ⊥) : cl S < v := by
  refine lt_of_le_of_ne (cl_le S) fun e => hS ?_
  have hinj : Function.Injective (qm S) :=
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨qm_surj S, by simp [e]⟩).1
  refine Setoid.ext fun a b => ⟨fun h => hinj (qm_eq.2 h), fun h => ?_⟩
  have : a = b := h
  rw [this]

lemma comps_qp_le (S : Setoid (Fin v)) (T : Setoid (Fin w)) (H : Pat v w) : comps (qp S T H) ≤ comps H := by
  let f : H.graph →g (qp S T H).graph :=
    { toFun := Sum.map (qm S) (qm T)
      map_rel' := by
        intro x y h
        rcases x with a | a <;> rcases y with b | b
        · exact absurd (adj_sides H h) (by simp)
        · exact (adj_lr _ _ _).2 (mem_image.2 ⟨(a, b), (adj_lr H _ _).1 h, rfl⟩)
        · exact ((adj_lr _ _ _).2 (mem_image.2 ⟨(b, a), (adj_lr H _ _).1 h.symm, rfl⟩)).symm
        · exact absurd (adj_sides H h) (by simp) }
  refine Nat.card_le_card_of_surjective (SimpleGraph.ConnectedComponent.map f) fun d => ?_
  induction d using SimpleGraph.ConnectedComponent.ind with
  | _ x =>
    have : Function.Surjective (Sum.map (qm S) (qm T)) := Sum.map_surjective.2 ⟨qm_surj S, qm_surj T⟩
    obtain ⟨y, hy⟩ := this x
    exact ⟨H.graph.connectedComponentMk y, congrArg _ hy⟩

/-! ## Representable families -/

/-- The patterns with a cycle, with at most `M` vertices on each side. -/
abbrev Idx (M : ℕ) :=
  {p : Σ v : Fin (M + 1), Σ w : Fin (M + 1), Pat v.val w.val // ¬p.2.2.graph.IsAcyclic}

instance (M : ℕ) : Fintype (Idx M) := Fintype.ofFinite _

abbrev Fam := ∀ n : ℕ, ℕ → Bip n → ℝ

/-- The size condition on the coefficient of the pattern `H`. -/
def Small (C : ℝ) (n j : ℕ) (H : Pat v w) (c : ℝ) : Prop :=
  |c| * (n : ℝ) ^ comps H * (j : ℝ) ^ H.card ≤ C * n

/-- A constant plus a combination of counts of patterns with a cycle and small coefficients. -/
def Rep (M : ℕ) (f : Fam) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∃ (κ : ℝ) (c : Idx M → ℝ),
    (∀ p, Small C n j p.1.2.2 (c p)) ∧ ∀ G ∈ regs n j, f n j G = κ + ∑ p, c p * inj p.1.2.2 G

lemma Small.mono {C C' : ℝ} {n j : ℕ} {H : Pat v w} {c : ℝ} (h : Small C n j H c) (hC : C ≤ C') :
    Small C' n j H c :=
  h.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))

lemma rep_const (M : ℕ) (k : ℕ → ℕ → ℝ) : Rep M fun n j _ => k n j := by
  refine ⟨0, Eventually.of_forall fun n j _ _ => ⟨k n j, 0, fun p => ?_, fun G _ => ?_⟩⟩
  · simp [Small]
  · simp

lemma Rep.add {M : ℕ} {f g : Fam} (hf : Rep M f) (hg : Rep M g) : Rep M fun n j G => f n j G + g n j G := by
  obtain ⟨C, hf⟩ := hf
  obtain ⟨C', hg⟩ := hg
  refine ⟨C + C', ?_⟩
  filter_upwards [hf, hg] with n h1 h2 j hb hd
  obtain ⟨κ, c, hc, he⟩ := h1 j hb hd
  obtain ⟨κ', c', hc', he'⟩ := h2 j hb hd
  refine ⟨κ + κ', c + c', fun p => ?_, fun G hG => ?_⟩
  · have a := hc p
    have b := hc' p
    unfold Small at *
    refine le_trans ?_ ((add_le_add a b).trans_eq (by ring))
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
      (by positivity)
  · rw [he G hG, he' G hG]
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    ring

lemma Rep.sum {M : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Fam} (h : ∀ i ∈ s, Rep M (f i)) :
    Rep M fun n j G => ∑ i ∈ s, f i n j G := by
  induction s using Finset.induction with
  | empty => simpa using rep_const M fun _ _ => 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Rep.congr {M : ℕ} {f g : Fam} (hf : Rep M f)
    (h : ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs n j, g n j G = f n j G) : Rep M g := by
  obtain ⟨C, hf⟩ := hf
  refine ⟨C, ?_⟩
  filter_upwards [hf, h] with n h1 h2 j hb hd
  obtain ⟨κ, c, hc, he⟩ := h1 j hb hd
  exact ⟨κ, c, hc, fun G hG => (h2 j hb hd G hG).trans (he G hG)⟩

lemma ev_bsize : ∀ᶠ n : ℕ in atTop, 1 ≤ bsize n ∧ 1 ≤ n :=
  (tendsto_bsize.eventually_ge_atTop 1).and (eventually_ge_atTop 1)

/-- Any pattern with a small coefficient gives a representable family: forests are expanded into smaller
quotients. -/
lemma rep_inj {M : ℕ} : ∀ (N v w : ℕ), v + w = N → v ≤ M → w ≤ M → ∀ (H : Pat v w) (b : ℕ → ℕ → ℝ),
    (∃ C : ℝ, ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → Small C n j H (b n j)) →
    Rep M fun n j G => b n j * inj H G := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro v w hN hvM hwM H b hb
    obtain ⟨C, hC⟩ := hb
    by_cases hF : H.graph.IsAcyclic
    swap
    · set p0 : Idx M := ⟨⟨⟨v, by omega⟩, ⟨w, by omega⟩, H⟩, hF⟩ with hp0
      refine ⟨max C 0, ?_⟩
      filter_upwards [hC] with n hn j h1 h2
      refine ⟨0, Pi.single p0 (b n j), fun p => ?_, fun G _ => ?_⟩
      · by_cases h : p = p0
        · subst h
          rw [Pi.single_eq_same]
          exact (hn j h1 h2).mono (le_max_left _ _)
        · rw [Pi.single_eq_of_ne h]
          unfold Small
          rw [abs_zero, zero_mul, zero_mul]
          exact mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
      · rw [zero_add, sum_eq_single p0]
        · rw [Pi.single_eq_same]
        · intro p _ h; rw [Pi.single_eq_of_ne h, zero_mul]
        · simp
    have hforest : ∀ n j, ∃ c : ℝ, ∀ G ∈ regs n j, bhom H G = c := fun n j => bhom_forest hF n j
    choose hom hhom using hforest
    have hterm : ∀ q ∈ (univ : Finset (Setoid (Fin v) × Setoid (Fin w))).erase (⊥, ⊥),
        Rep M fun n j G => -b n j * inj (qp q.1 q.2 H) G := by
      rintro ⟨S, T⟩ hq
      have hne := ne_of_mem_erase hq
      have h1 := cl_le S
      have h2 := cl_le T
      have hlt : cl S + cl T < N := by
        by_cases hS : S = ⊥
        · have hT : T ≠ ⊥ := fun h => hne (by rw [hS, h])
          have := cl_lt hT
          omega
        · have := cl_lt hS
          omega
      refine ih _ hlt (cl S) (cl T) rfl (h1.trans hvM) (h2.trans hwM) (qp S T H) (fun n j => -b n j) ⟨C, ?_⟩
      filter_upwards [hC, ev_bsize] with n hn hb1 j h1 h2
      refine le_trans ?_ (hn j h1 h2)
      rw [abs_neg]
      have hN : (1 : ℝ) ≤ n := by exact_mod_cast hb1.2
      have hj : (1 : ℝ) ≤ j := by exact_mod_cast hb1.1.trans h1
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (comps_qp_le S T H))
        (abs_nonneg _)) (pow_le_pow_right₀ hj card_image_le) (by positivity) (by positivity)
    have hsum := (rep_const M fun n j => b n j * hom n j).add (Rep.sum _ hterm)
    refine hsum.congr (Eventually.of_forall fun n j _ _ G hG => ?_)
    have h1 := bhom_eq_sum H G
    rw [hhom n j G hG, ← add_sum_erase _ _
      (mem_univ ((⊥, ⊥) : Setoid (Fin v) × Setoid (Fin w))), inj_bot] at h1
    rw [h1, ← mul_sum]
    ring

end

end LatinSeq.Tpl
