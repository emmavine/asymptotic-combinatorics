module

public import BoundedDegree.Small.Product
public import BoundedDegree.Defs
public import OneFactorizations.Entropy.Counting

@[expose] public section

/-!
# Lists of factors and simple configurations (Corollary V.4)

The half-edges are `(v, i, k)`: vertex `v`, colour (cell) `i`, `k < a i`.
-/

namespace BoundedDegree.Small

open Finset Equiv
open scoped Classical

noncomputable section

variable {N m : ℕ} {a : Fin m → ℕ}

/-- Half-edges. -/
abbrev HE (N : ℕ) (a : Fin m → ℕ) := Fin N × (Σ i : Fin m, Fin (a i))

/-- The vertex of a half-edge. -/
abbrev vx (h : HE N a) : Fin N := h.1

/-- The cell of a half-edge. -/
abbrev cl (h : HE N a) : Fin m := h.2.1

/-- The half-edge `(v, i, k)`. -/
abbrev he (v : Fin N) (i : Fin m) (k : Fin (a i)) : HE N a := (v, ⟨i, k⟩)

lemma cellCard_eq (i : Fin m) : cellCard (cl : HE N a → Fin m) i = N * a i := by
  unfold cellCard
  have : (univ.filter fun h : HE N a => cl h = i)
      = (univ : Finset (Fin N × Fin (a i))).image fun p => he p.1 i p.2 := by
    ext ⟨v, j, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists]
    constructor
    · rintro rfl
      exact ⟨v, k, rfl⟩
    · rintro ⟨w, l, h⟩
      exact (congrArg cl h).symm
  have hc : ((univ : Finset (Fin N × Fin (a i))).image fun p => he p.1 i p.2).card = N * a i := by
    rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    intro p q h
    simp only [he, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact Prod.ext h.1 h.2
  rw [← hc, ← this]
  congr!

lemma degLe_HE : DegLe (vx : HE N a → Fin N) (∑ i, a i) := by
  intro v
  have : (univ.filter fun h : HE N a => vx h = v)
      = (univ : Finset (Σ i : Fin m, Fin (a i))).image fun p => (v, p) := by
    ext ⟨w, p⟩
    simp [eq_comm]
  have hc : ((univ : Finset (Σ i : Fin m, Fin (a i))).image fun p => (v, p)).card = ∑ i, a i := by
    rw [card_image_of_injective _ (fun p q h => (Prod.mk.injEq _ _ _ _ ▸ h).2), card_univ,
      Fintype.card_sigma]
    simp
  refine le_of_eq (Eq.trans ?_ hc)
  rw [← this]
  congr!

/-! ## The number of configurations -/

/-- The number of perfect matchings of `M` points. -/
def mcount (M : ℕ) : ℕ := (OneFactorizations.matchings M).card

lemma card_matching_type {α : Type*} [Fintype α] [DecidableEq α] :
    (univ.filter fun σ : Perm α => OneFactorizations.IsMatching σ).card = mcount (Fintype.card α) := by
  set e := Fintype.equivFin α
  refine card_equiv e.permCongr fun σ => ?_
  simp only [mem_filter, mem_univ, true_and, OneFactorizations.matchings]
  unfold OneFactorizations.IsMatching
  refine and_congr ?_ ?_
  · rw [e.forall_congr_left]
    refine forall_congr' fun x => ?_
    simp [Equiv.permCongr_apply]
    exact not_congr e.eq_symm_apply
  · rw [e.forall_congr_left]
    refine forall_congr' fun x => ?_
    simp [Equiv.permCongr_apply]
    exact e.eq_symm_apply

/-- The half-edges of the cell `i`. -/
def cellEquiv (N : ℕ) (a : Fin m → ℕ) (i : Fin m) : Fin N × Fin (a i) ≃ {h : HE N a // cl h = i} :=
  Equiv.ofBijective (fun p => ⟨he p.1 i p.2, rfl⟩) (by
    constructor
    · intro p q h
      simp only [Subtype.mk.injEq, he, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨⟨v, j, k⟩, h⟩
      change j = i at h
      subst h
      exact ⟨(v, k), rfl⟩)

lemma card_conf_HE : (conf (cl : HE N a → Fin m)).card = ∏ i, mcount (N * a i) := by
  have e1 : ∀ i, mcount (N * a i)
      = (univ.filter fun σ : Perm (Fin N × Fin (a i)) => OneFactorizations.IsMatching σ).card := by
    intro i
    rw [card_matching_type, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp_rw [e1]
  rw [← Fintype.card_piFinset]
  symm
  let glue : (∀ i, Perm (Fin N × Fin (a i))) → Perm (HE N a) := fun τ =>
    let E : (Σ i, Fin N × Fin (a i)) ≃ HE N a :=
      (Equiv.sigmaCongrRight fun i => cellEquiv N a i).trans (Equiv.sigmaFiberEquiv cl)
    E.permCongr (Equiv.sigmaCongrRight τ)
  have glue_apply : ∀ τ (v : Fin N) (i : Fin m) (k : Fin (a i)),
      glue τ (he v i k) = he (τ i (v, k)).1 i (τ i (v, k)).2 := by
    intro τ v i k
    set E : (Σ i, Fin N × Fin (a i)) ≃ HE N a :=
      (Equiv.sigmaCongrRight fun i => cellEquiv N a i).trans (Equiv.sigmaFiberEquiv cl) with hE
    have h1 : E.symm (he v i k) = ⟨i, (v, k)⟩ := by
      rw [Equiv.symm_apply_eq]; rfl
    change E (Equiv.sigmaCongrRight τ (E.symm (he v i k))) = _
    rw [h1]; rfl
  refine card_bij (fun τ _ => glue τ) (fun τ hτ => ?_) (fun τ _ τ' _ h => ?_) (fun σ hσ => ?_)
  · rw [Fintype.mem_piFinset] at hτ
    have hm : ∀ i, OneFactorizations.IsMatching (τ i) := fun i => (mem_filter.1 (hτ i)).2
    refine mem_conf.2 ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨v, i, k⟩ := h
    · change glue τ (glue τ (he v i k)) = he v i k
      rw [glue_apply, glue_apply]
      have := (hm i).2 (v, k)
      simp only [Prod.mk.eta] at this ⊢
      rw [this]
    · change glue τ (he v i k) ≠ he v i k
      rw [glue_apply]
      intro e
      simp only [he, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
      exact (hm i).1 (v, k) (Prod.ext e.1 e.2)
    · change cl (glue τ (he v i k)) = i
      rw [glue_apply]
  · funext i
    refine Equiv.ext fun p => ?_
    have h' := congrArg (fun ρ : Perm (HE N a) => ρ (he p.1 i p.2)) h
    simp only [glue_apply, Prod.mk.eta] at h'
    simp only [he, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h'
    exact Prod.ext h'.1 h'.2
  · obtain ⟨s1, s2, s3⟩ := mem_conf.1 hσ
    have hp : ∀ i (h : HE N a), cl (σ h) = i ↔ cl h = i := fun i h => by rw [s3]
    refine ⟨fun i => (cellEquiv N a i).symm.permCongr (σ.subtypePerm (hp i)), ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, fun p => ?_, fun p => ?_⟩
      · intro e
        rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_eq] at e
        exact s2 _ (congrArg Subtype.val e)
      · simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        rw [Equiv.symm_apply_eq]
        exact Subtype.ext (s1 _)
    · refine Equiv.ext fun h => ?_
      obtain ⟨v, i, k⟩ := h
      change glue _ (he v i k) = σ (he v i k)
      rw [glue_apply]
      set q := (cellEquiv N a i).symm (σ.subtypePerm (hp i) (cellEquiv N a i (v, k))) with hq
      have : cellEquiv N a i q = σ.subtypePerm (hp i) (cellEquiv N a i (v, k)) := by
        rw [hq, Equiv.apply_symm_apply]
      exact congrArg Subtype.val this

/-! ## Simple configurations and lists -/

/-- The simple configurations. -/
def simple (N : ℕ) (a : Fin m → ℕ) : Finset (Perm (HE N a)) :=
  avoid cl (loops vx cl ∪ doubles (vx : HE N a → Fin N) cl)

lemma mem_simple {σ : Perm (HE N a)} :
    σ ∈ simple N a ↔ σ ∈ conf cl ∧ (∀ h, vx h ≠ vx (σ h)) ∧
      ∀ h h', vx h = vx h' → vx (σ h) = vx (σ h') → h = h' := by
  unfold simple
  rw [mem_avoid]
  refine and_congr_right fun hc => ?_
  obtain ⟨s1, s2, s3⟩ := mem_conf.1 hc
  have noloop : (∀ B ∈ loops (vx : HE N a → Fin N) cl, ¬ Sat σ B) ↔ ∀ h, vx h ≠ vx (σ h) := by
    constructor
    · intro H h e
      have hne : h ≠ σ h := (s2 h).symm
      exact H _ (mem_loops.2 ⟨h, σ h, hne, e, (s3 h).symm, rfl⟩) ((sat_loop hc hne).2 rfl)
    · intro H B hB hs
      obtain ⟨x, y, hxy, hX, -, rfl⟩ := mem_loops.1 hB
      have := (sat_loop hc hxy).1 hs
      exact H x (by rw [this]; exact hX)
  constructor
  · intro H
    have h1 := noloop.1 fun B hB => H B (mem_union_left _ hB)
    refine ⟨h1, fun h h' e1 e2 => ?_⟩
    by_contra hne
    have hb : σ h ≠ σ h' := fun e => hne (σ.injective e)
    have n1 : h ≠ σ h := (s2 h).symm
    have n2 : h' ≠ σ h' := (s2 h').symm
    refine H _ (mem_union_right _ (mem_doubles.2 ⟨h, σ h, h', σ h', hne, hb, e1, e2, h1 h, (s3 h).symm,
      (s3 h').symm, rfl⟩)) ((sat_double hc n1 n2).2 ⟨rfl, rfl⟩)
  · rintro ⟨h1, h2⟩ B hB
    rcases mem_union.1 hB with hB | hB
    · exact noloop.2 h1 B hB
    · obtain ⟨x, y, z, w, hac, -, hXac, hXbd, hXab, -, -, rfl⟩ := mem_doubles.1 hB
      intro hs
      have n1 : x ≠ y := fun e => hXab (by rw [e])
      have n2 : z ≠ w := fun e => hXab (by rw [hXac, hXbd, e])
      obtain ⟨e1, e2⟩ := (sat_double hc n1 n2).1 hs
      exact hac (h2 x z hXac (by rw [e1, e2]; exact hXbd))

/-- The graph of the colour `i` in the configuration `σ`. -/
def graphOf (σ : Perm (HE N a)) (i : Fin m) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun v w => ∃ k l, σ (he v i k) = he w i l

lemma graphOf_adj {σ : Perm (HE N a)} (hσ : σ ∈ simple N a) {i : Fin m} {v w : Fin N} :
    (graphOf σ i).Adj v w ↔ ∃ k l, σ (he v i k) = he w i l := by
  obtain ⟨hc, h1, -⟩ := mem_simple.1 hσ
  have s1 := (mem_conf.1 hc).1
  unfold graphOf
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | ⟨k, l, h⟩⟩
    · exact h
    · exact ⟨l, k, by rw [← h, s1]⟩
  · rintro ⟨k, l, h⟩
    refine ⟨fun e => h1 (he v i k) (by rw [h]; exact e), Or.inl ⟨k, l, h⟩⟩

lemma cl_eta {σ : Perm (HE N a)} (hc : σ ∈ conf cl) (v : Fin N) (i : Fin m) (k : Fin (a i)) :
    ∃ l, σ (he v i k) = he (vx (σ (he v i k))) i l := by
  have h := (mem_conf.1 hc).2.2 (he v i k)
  rcases hq : σ (he v i k) with ⟨w, j, l⟩
  rw [hq] at h
  change j = i at h
  subst h
  exact ⟨l, rfl⟩

lemma graphOf_mem {σ : Perm (HE N a)} (hσ : σ ∈ simple N a) : graphOf σ ∈ lists N a univ := by
  obtain ⟨hc, h1, h2⟩ := mem_simple.1 hσ
  refine mem_lists.2 ⟨fun i _ v => ?_, fun i hi => absurd (mem_univ i) hi, fun i _ j _ hij => ?_⟩
  · have e : (graphOf σ i).neighborSet v = Set.range fun k => vx (σ (he v i k)) := by
      ext w
      rw [SimpleGraph.mem_neighborSet, graphOf_adj hσ]
      constructor
      · rintro ⟨k, l, h⟩
        exact ⟨k, by simp [h]⟩
      · rintro ⟨k, rfl⟩
        obtain ⟨l, hl⟩ := cl_eta hc v i k
        exact ⟨k, l, hl⟩
    rw [e, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    intro k k' h
    have := h2 (he v i k) (he v i k') rfl h
    simpa [he] using this
  · rw [disjoint_iff]
    ext v w
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rw [graphOf_adj hσ, graphOf_adj hσ]
    rintro ⟨k, l, h⟩ ⟨k', l', h'⟩
    have := h2 (he v i k) (he v j k') rfl (by rw [h, h'])
    exact hij (congrArg cl this)

section Fibre

variable {F : Fin m → SimpleGraph (Fin N)}

/-- The choices of numberings of the neighbours. -/
abbrev Num (a : Fin m → ℕ) (F : Fin m → SimpleGraph (Fin N)) :=
  ∀ p : Fin N × Fin m, Fin (a p.2) ≃ (F p.2).neighborSet p.1

/-- The configuration attached to numberings. -/
def ofNum (f : Num a F) (h : HE N a) : HE N a :=
  let w := f (h.1, h.2.1) h.2.2
  (w.1, ⟨h.2.1, (f (w.1, h.2.1)).symm ⟨h.1, w.2.symm⟩⟩)

lemma ofNum_eq (f : Num a F) (v : Fin N) (i : Fin m) (k : Fin (a i)) (u : (F i).neighborSet v)
    (h : f (v, i) k = u) : ofNum f (he v i k)
      = he u.1 i ((f (u.1, i)).symm ⟨v, (show (F i).Adj v u.1 from u.2).symm⟩) := by
  subst h; rfl

lemma ofNum_invol (f : Num a F) : Function.Involutive (ofNum f) := by
  rintro ⟨v, i, k⟩
  have key : ∀ (w : Fin N) (hw : (F i).Adj v w), f (v, i) k = ⟨w, hw⟩ →
      ofNum f (ofNum f (he v i k)) = he v i k := by
    intro w hw e
    have e3 : (f (v, i)).symm ⟨w, hw⟩ = k := by rw [← e, Equiv.symm_apply_apply]
    rw [ofNum_eq f v i k ⟨w, hw⟩ e, ofNum_eq f w i _ ⟨v, hw.symm⟩ (Equiv.apply_symm_apply _ _)]
    exact congrArg (he v i) e3
  exact key _ (f (v, i) k).2 rfl

def permOfNum (f : Num a F) : Perm (HE N a) := (ofNum_invol f).toPerm

lemma permOfNum_vx (f : Num a F) (v : Fin N) (i : Fin m) (k : Fin (a i)) :
    vx (permOfNum f (he v i k)) = (f (v, i) k).1 := rfl

lemma permOfNum_simple (hF : F ∈ lists N a univ) (f : Num a F) : permOfNum f ∈ simple N a := by
  have hdis := (mem_lists.1 hF).2.2
  have hne : ∀ h : HE N a, vx h ≠ vx (permOfNum f h) := by
    rintro ⟨v, i, k⟩
    exact (f (v, i) k).2.ne
  refine mem_simple.2 ⟨mem_conf.2 ⟨fun h => ofNum_invol f h, fun h e => hne h (by rw [e]), fun h => rfl⟩,
    hne, ?_⟩
  rintro ⟨v, i, k⟩ ⟨v', j, l⟩ e1 e2
  change v = v' at e1
  subst e1
  change (f (v, i) k).1 = (f (v, j) l).1 at e2
  have hij : i = j := by
    by_contra hij
    have d := hdis i (mem_univ _) j (mem_univ _) hij
    have a1 : (F i).Adj v (f (v, i) k).1 := (f (v, i) k).2
    have a2 : (F j).Adj v (f (v, i) k).1 := e2 ▸ (f (v, j) l).2
    exact (disjoint_iff.1 d).le ⟨a1, a2⟩
  subst hij
  have : k = l := (f (v, i)).injective (Subtype.ext e2)
  rw [this]

lemma graphOf_permOfNum (hF : F ∈ lists N a univ) (f : Num a F) : graphOf (permOfNum f) = F := by
  funext i
  ext v w
  rw [graphOf_adj (permOfNum_simple hF f)]
  constructor
  · rintro ⟨k, l, h⟩
    have h' := congrArg vx h
    change (f (v, i) k).1 = w at h'
    exact h' ▸ (f (v, i) k).2
  · intro h
    set k := (f (v, i)).symm ⟨w, h⟩ with hk
    have e : f (v, i) k = ⟨w, h⟩ := by rw [hk, Equiv.apply_symm_apply]
    refine ⟨k, (f (w, i)).symm ⟨v, h.symm⟩, ?_⟩
    exact ofNum_eq f v i k ⟨w, h⟩ e

lemma card_fibre (hF : F ∈ lists N a univ) :
    ((simple N a).filter fun σ => graphOf σ = F).card = ∏ i, (a i).factorial ^ N := by
  have hcard : ∀ p : Fin N × Fin m, Fintype.card ((F p.2).neighborSet p.1) = a p.2 := by
    intro p
    have h := (mem_lists.1 hF).1 p.2 (mem_univ _) p.1
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
  have hnum : Fintype.card (Num a F) = ∏ i, (a i).factorial ^ N := by
    rw [Fintype.card_pi]
    have : ∀ p : Fin N × Fin m, Fintype.card (Fin (a p.2) ≃ (F p.2).neighborSet p.1) = (a p.2).factorial := by
      intro p
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])), Fintype.card_fin]
    simp_rw [this]
    rw [Fintype.prod_prod_type, prod_comm]
    exact prod_congr rfl fun i _ => by simp
  rw [← hnum, ← card_univ]
  symm
  refine card_bij (fun f _ => permOfNum f) (fun f _ => ?_) (fun f _ g _ h => ?_) (fun σ hσ => ?_)
  · exact mem_filter.2 ⟨permOfNum_simple hF f, graphOf_permOfNum hF f⟩
  · funext p
    obtain ⟨v, i⟩ := p
    refine Equiv.ext fun k => Subtype.ext ?_
    rw [← permOfNum_vx, ← permOfNum_vx, h]
  · obtain ⟨hs, hg⟩ := mem_filter.1 hσ
    obtain ⟨hc, h1, h2⟩ := mem_simple.1 hs
    have s1 := (mem_conf.1 hc).1
    have adj : ∀ (v : Fin N) (i : Fin m) (k : Fin (a i)), (F i).Adj v (vx (σ (he v i k))) := by
      intro v i k
      rw [← hg, graphOf_adj hs]
      obtain ⟨l, hl⟩ := cl_eta hc v i k
      exact ⟨k, l, hl⟩
    have bij : ∀ p : Fin N × Fin m, Function.Bijective
        (fun k : Fin (a p.2) => (⟨vx (σ (he p.1 p.2 k)), adj p.1 p.2 k⟩ : (F p.2).neighborSet p.1)) := by
      intro p
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun k k' h => ?_, by rw [hcard, Fintype.card_fin]⟩
      have := h2 (he p.1 p.2 k) (he p.1 p.2 k') rfl (Subtype.ext_iff.1 h)
      simpa [he] using this
    refine ⟨fun p => Equiv.ofBijective _ (bij p), mem_univ _, ?_⟩
    refine Equiv.ext fun h => ?_
    obtain ⟨v, i, k⟩ := h
    set f : Num a F := fun p => Equiv.ofBijective _ (bij p) with hf
    obtain ⟨l, hl⟩ := cl_eta hc v i k
    set w := vx (σ (he v i k)) with hw
    have hback : σ (he w i l) = he v i k := by rw [← hl, s1]
    change ofNum f (he v i k) = σ (he v i k)
    have e1 : f (v, i) k = ⟨w, adj v i k⟩ := rfl
    have e2 : (f (w, i)).symm ⟨v, (adj v i k).symm⟩ = l := by
      rw [Equiv.symm_apply_eq]
      refine Subtype.ext ?_
      change v = vx (σ (he w i l))
      rw [hback]
    rw [hl, ofNum_eq f v i k _ e1, ← e2]

end Fibre

lemma card_simple : (simple N a).card = (lists N a univ).card * ∏ i, (a i).factorial ^ N := by
  rw [card_eq_sum_card_fiberwise (f := graphOf) (t := lists N a univ) (fun σ hσ => graphOf_mem hσ),
    sum_congr rfl fun F hF => card_fibre hF, sum_const, smul_eq_mul]

/-! ## The two sums -/

/-- The half-edges which can form a precise loop with `h`. -/
def mate (h : HE N a) : Finset (HE N a) := univ.filter fun h' => h ≠ h' ∧ vx h = vx h' ∧ cl h = cl h'

lemma card_at_cell (v : Fin N) (j : Fin m) :
    (univ.filter fun h : HE N a => vx h = v ∧ cl h = j).card = a j := by
  have : (univ.filter fun h : HE N a => vx h = v ∧ cl h = j)
      = (univ : Finset (Fin (a j))).image (he v j) := by
    ext ⟨w, i, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨rfl, h⟩
      change i = j at h
      subst h
      exact ⟨k, rfl⟩
    · rintro ⟨l, h⟩
      exact ⟨(congrArg vx h).symm, (congrArg cl h).symm⟩
  rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
  intro k l h
  simpa [he] using h

/-- The half-edges of the cell `j` at `v` other than `h`. -/
lemma card_at_cell_ne (h : HE N a) (j : Fin m) :
    ((univ.filter fun h' : HE N a => h ≠ h' ∧ vx h = vx h' ∧ cl h' = j).card : ℝ)
      = (a j : ℝ) - if cl h = j then 1 else 0 := by
  have e : (univ.filter fun h' : HE N a => h ≠ h' ∧ vx h = vx h' ∧ cl h' = j)
      = (univ.filter fun h' : HE N a => vx h' = vx h ∧ cl h' = j).erase h := by
    ext h'
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨a1, a2, a3⟩; exact ⟨a1.symm, a2.symm, a3⟩
    · rintro ⟨a1, a2, a3⟩; exact ⟨a1.symm, a2.symm, a3⟩
  rw [e]
  split_ifs with hj
  · have hm : h ∈ univ.filter fun h' : HE N a => vx h' = vx h ∧ cl h' = j :=
      mem_filter.2 ⟨mem_univ _, rfl, hj⟩
    have h1 := card_erase_add_one hm
    rw [card_at_cell] at h1
    have h2 : (((univ.filter fun h' : HE N a => vx h' = vx h ∧ cl h' = j).erase h).card : ℝ) + 1 = a j := by
      exact_mod_cast h1
    linarith
  · rw [erase_eq_of_notMem (fun hm => hj (mem_filter.1 hm).2.2), card_at_cell, sub_zero]

lemma sum_HE (g : Fin m → ℝ) : ∑ h : HE N a, g (cl h) = N * ∑ i, (a i : ℝ) * g i := by
  rw [Fintype.sum_prod_type]
  have : ∀ v : Fin N, ∑ p : Σ i : Fin m, Fin (a i), g (cl ((v, p) : HE N a)) = ∑ i, (a i : ℝ) * g i := by
    intro v
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => by simp [cl]
  rw [sum_congr rfl fun v _ => this v, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma sum_loops (hN : 0 < N) (ha : ∀ i, 0 < a i) :
    ∑ B ∈ loops (vx : HE N a → Fin N) cl, 1 / wt cl B = (∑ i, ((a i : ℝ) - 1)) / 2 := by
  set P := (univ : Finset (HE N a)).sigma mate with hP
  have hmaps : ∀ p ∈ P, ({s(p.1, p.2)} : Finset (Sym2 (HE N a))) ∈ loops (vx : HE N a → Fin N) cl := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 (mem_sigma.1 hp).2).2
    exact mem_loops.2 ⟨p.1, p.2, h1, h2, h3, rfl⟩
  have hfib : ∀ B ∈ loops (vx : HE N a → Fin N) cl,
      ∑ p ∈ P.filter (fun p => ({s(p.1, p.2)} : Finset (Sym2 (HE N a))) = B), 1 / ((N : ℝ) * a (cl p.1))
        = 2 * (1 / wt cl B) := by
    intro B hB
    obtain ⟨x, y, hxy, hX, hγ, rfl⟩ := mem_loops.1 hB
    have e : P.filter (fun p => ({s(p.1, p.2)} : Finset (Sym2 (HE N a))) = {s(x, y)})
        = {⟨x, y⟩, ⟨y, x⟩} := by
      ext ⟨u, w⟩
      simp only [mem_filter, singleton_inj, mem_insert, mem_singleton, Sigma.mk.injEq, heq_eq_eq, Sym2.eq_iff]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩, h⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hxy, hX, hγ⟩, ⟨hxy.symm, hX.symm, hγ.symm⟩]
    have hne : (⟨x, y⟩ : Σ _ : HE N a, HE N a) ≠ ⟨y, x⟩ := fun h => hxy (Sigma.mk.inj_iff.1 h).1
    rw [e, sum_pair hne]
    have hw : wt cl {s(x, y)} = (N : ℝ) * a (cl x) := by
      rw [wt, prod_singleton, mce_mk hγ]
      unfold mc
      rw [cellCard_eq]; push_cast; rfl
    rw [hw, ← hγ]; ring
  have h := sum_fiberwise_of_maps_to hmaps (fun p => 1 / ((N : ℝ) * a (cl p.1)))
  rw [sum_congr rfl hfib, ← mul_sum] at h
  have hR : ∑ p ∈ P, 1 / ((N : ℝ) * a (cl p.1)) = ∑ i, ((a i : ℝ) - 1) := by
    rw [hP, sum_sigma]
    have e : ∀ x : HE N a, ∑ _y ∈ mate x, 1 / ((N : ℝ) * a (cl x))
        = (fun i => ((a i : ℝ) - 1) * (1 / ((N : ℝ) * a i))) (cl x) := by
      intro x
      rw [sum_const, nsmul_eq_mul]
      congr 1
      have h' := card_at_cell_ne x (cl x)
      rw [if_pos rfl] at h'
      rw [← h']
      congr 2
      refine filter_congr fun y _ => ?_
      exact and_congr_right fun _ => and_congr_right fun _ => eq_comm
    rw [sum_congr rfl fun x _ => e x]
    refine (sum_HE (fun i => ((a i : ℝ) - 1) * (1 / ((N : ℝ) * a i)))).trans ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have h2 : (a i : ℝ) ≠ 0 := by exact_mod_cast (ha i).ne'
    field_simp
  rw [hR] at h
  linarith

/-- Ordered data of a precise double edge. -/
def data (N : ℕ) (a : Fin m → ℕ) : Finset (Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a) :=
  univ.sigma fun x => (univ.filter fun z => x ≠ z ∧ vx x = vx z).sigma fun z =>
    (univ.filter fun y => vx x ≠ vx y ∧ cl y = cl x).sigma fun y =>
      univ.filter fun w => y ≠ w ∧ vx y = vx w ∧ cl w = cl z

lemma mem_data {x z y w : HE N a} :
    (⟨x, z, y, w⟩ : Σ _ : HE N a, Σ _ : HE N a, Σ _ : HE N a, HE N a) ∈ data N a ↔
      (x ≠ z ∧ vx x = vx z) ∧ (vx x ≠ vx y ∧ cl y = cl x) ∧ (y ≠ w ∧ vx y = vx w ∧ cl w = cl z) := by
  simp [data]

lemma sum_data (hN : 0 < N) (ha : ∀ i, 0 < a i) :
    ∑ q ∈ data N a, 1 / (((N : ℝ) * a (cl q.1)) * ((N : ℝ) * a (cl q.2.1)))
      = (1 - 1 / N) * ((∑ i, (a i : ℝ)) ^ 2 - 2 * ∑ i, (a i : ℝ) + m) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have ha' : ∀ i, (a i : ℝ) ≠ 0 := fun i => by exact_mod_cast (ha i).ne'
  set δ : Fin m → Fin m → ℝ := fun i j => if i = j then 1 else 0 with hδ
  -- the number of completions of `(x, z)`
  have inner : ∀ x z : HE N a,
      ∑ y ∈ univ.filter (fun y : HE N a => vx x ≠ vx y ∧ cl y = cl x),
          ((univ.filter fun w : HE N a => y ≠ w ∧ vx y = vx w ∧ cl w = cl z).card : ℝ)
        = ((N : ℝ) - 1) * a (cl x) * ((a (cl z) : ℝ) - δ (cl x) (cl z)) := by
    intro x z
    have e1 : ∀ y ∈ univ.filter (fun y : HE N a => vx x ≠ vx y ∧ cl y = cl x),
        ((univ.filter fun w : HE N a => y ≠ w ∧ vx y = vx w ∧ cl w = cl z).card : ℝ)
          = (a (cl z) : ℝ) - δ (cl x) (cl z) := by
      intro y hy
      rw [card_at_cell_ne, (mem_filter.1 hy).2.2]
    rw [sum_congr rfl e1, sum_const, nsmul_eq_mul]
    congr 1
    have : ((univ.filter fun y : HE N a => vx x ≠ vx y ∧ cl y = cl x)).card + a (cl x) = N * a (cl x) := by
      have h := card_filter_add_card_filter_not (s := univ.filter fun y : HE N a => cl y = cl x)
        (fun y => vx y = vx x)
      rw [filter_filter, filter_filter] at h
      have h1 : (univ.filter fun y : HE N a => cl y = cl x ∧ vx y = vx x).card = a (cl x) := by
        refine Eq.trans ?_ (card_at_cell (N := N) (a := a) (vx x) (cl x))
        exact congrArg card (filter_congr fun y _ => and_comm)
      have h2 : (univ.filter fun y : HE N a => cl y = cl x ∧ ¬ vx y = vx x)
          = univ.filter fun y : HE N a => vx x ≠ vx y ∧ cl y = cl x :=
        filter_congr fun y _ => by rw [and_comm, ne_comm]
      have h3 : (univ.filter fun y : HE N a => cl y = cl x).card = N * a (cl x) := by
        have h := cellCard_eq (N := N) (a := a) (cl x)
        unfold cellCard at h
        convert h
      rw [h1, h2, h3] at h
      omega
    have : (((univ.filter fun y : HE N a => vx x ≠ vx y ∧ cl y = cl x)).card : ℝ) + a (cl x)
        = N * a (cl x) := by exact_mod_cast this
    linear_combination this
  -- the sum over `z`
  have mid : ∀ x : HE N a,
      ∑ z ∈ univ.filter (fun z : HE N a => x ≠ z ∧ vx x = vx z),
          ((N : ℝ) - 1) * a (cl x) * ((a (cl z) : ℝ) - δ (cl x) (cl z))
            / (((N : ℝ) * a (cl x)) * ((N : ℝ) * a (cl z)))
        = ((N : ℝ) - 1) / (N : ℝ) ^ 2 * ∑ j, ((a j : ℝ) - δ (cl x) j) ^ 2 / a j := by
    intro x
    rw [mul_sum, ← sum_fiberwise_of_maps_to (t := univ) (g := cl) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun j _ => ?_
    have e1 : ∀ z ∈ (univ.filter (fun z : HE N a => x ≠ z ∧ vx x = vx z)).filter (fun z => cl z = j),
        ((N : ℝ) - 1) * a (cl x) * ((a (cl z) : ℝ) - δ (cl x) (cl z))
            / (((N : ℝ) * a (cl x)) * ((N : ℝ) * a (cl z)))
          = ((N : ℝ) - 1) / (N : ℝ) ^ 2 * (((a j : ℝ) - δ (cl x) j) / a j) := by
      intro z hz
      rw [(mem_filter.1 hz).2]
      have := ha' (cl x)
      have := ha' j
      field_simp
    rw [sum_congr rfl e1, sum_const, nsmul_eq_mul, filter_filter]
    have e2 : (univ.filter fun z : HE N a => (x ≠ z ∧ vx x = vx z) ∧ cl z = j)
        = univ.filter fun z : HE N a => x ≠ z ∧ vx x = vx z ∧ cl z = j :=
      filter_congr fun z _ => and_assoc
    rw [e2, card_at_cell_ne]
    simp only [hδ]
    ring
  have h1 : ∑ q ∈ data N a, 1 / (((N : ℝ) * a (cl q.1)) * ((N : ℝ) * a (cl q.2.1)))
      = ∑ x : HE N a, (fun i => ((N : ℝ) - 1) / (N : ℝ) ^ 2 * ∑ j, ((a j : ℝ) - δ i j) ^ 2 / a j) (cl x) := by
    unfold data
    rw [sum_sigma]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_sigma]
    beta_reduce
    rw [← mid x]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_sigma]
    simp only [sum_const, nsmul_eq_mul]
    rw [← sum_mul, inner x z, mul_one_div]
  rw [h1]
  refine (sum_HE (fun i => ((N : ℝ) - 1) / (N : ℝ) ^ 2 * ∑ j, ((a j : ℝ) - δ i j) ^ 2 / a j)).trans ?_
  have h2 : ∀ i, (a i : ℝ) * (((N : ℝ) - 1) / (N : ℝ) ^ 2 * ∑ j, ((a j : ℝ) - δ i j) ^ 2 / a j)
      = ((N : ℝ) - 1) / (N : ℝ) ^ 2 * ((a i : ℝ) * ((∑ j, (a j : ℝ)) - 2) + 1) := by
    intro i
    have e : ∀ j, ((a j : ℝ) - δ i j) ^ 2 / a j
        = (a j : ℝ) - 2 * δ i j + δ i j * (1 / a j) := by
      intro j
      simp only [hδ]
      have := ha' j
      split_ifs <;> field_simp <;> ring
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have d1 : ∑ j, δ i j = 1 := by simp [hδ]
    have d2 : ∑ j, δ i j * (1 / (a j : ℝ)) = 1 / a i := by simp [hδ]
    rw [d1, d2]
    have := ha' i
    field_simp

  rw [sum_congr rfl fun i _ => h2 i, ← mul_sum, sum_add_distrib, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp


end

end BoundedDegree.Small
