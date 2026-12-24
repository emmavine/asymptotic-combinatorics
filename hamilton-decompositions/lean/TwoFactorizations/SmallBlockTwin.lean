module

public import TwoFactorizations.Steps
public import TwoFactorizations.SmallBlockCells

/-!
# Pairs of factorizations with the same union, and matchings of half-edges

A pair `(F, F')` of tuples of `k` disjoint 2-factors with the same union cuts the graph into `k²` cells
`F i ⊓ F' j`. Every graph `H` of maximal degree `≤ 2` is the projection of at least `∏ v, (deg v)!` perfect matchings of
its half-edges. Hence the number of pairs is at most the sum over the degree profiles of `∏ (a!)⁻¹` times the number of
tuples of matchings without loop, common edge or double edge.
-/

@[expose] public section

namespace TwoFactorizations.Cell

open Finset Equiv
open OneFactorizations (regs)
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff Om mem_Om card_mOn)
open scoped Classical

noncomputable section

variable {N k : ℕ}

/-- The half-edges of the degree sequence `a`. -/
def halfs (a : Fin N → ℕ) : Finset (Fin N × Fin 2) := univ.filter fun x => x.2.val < a x.1

lemma mem_halfs {a : Fin N → ℕ} {x : Fin N × Fin 2} : x ∈ halfs a ↔ x.2.val < a x.1 := by simp [halfs]

/-- The degree. -/
def dgr (H : SimpleGraph (Fin N)) (v : Fin N) : ℕ := (univ.filter fun w => H.Adj v w).card

section labels

variable {H : SimpleGraph (Fin N)}

/-- A numbering of the neighbours of every vertex. -/
abbrev Lab (H : SimpleGraph (Fin N)) := ∀ v, {ε : Fin 2 // ε.val < dgr H v} ≃ {w // H.Adj v w}

/-- The matching of the half-edges defined by a numbering. -/
def sgFun (L : Lab H) (x : Fin N × Fin 2) : Fin N × Fin 2 :=
  if h : x.2.val < dgr H x.1 then
    ((L x.1 ⟨x.2, h⟩).1, ((L (L x.1 ⟨x.2, h⟩).1).symm ⟨x.1, (L x.1 ⟨x.2, h⟩).2.symm⟩).1)
  else x

lemma sgFun_of {L : Lab H} {v w : Fin N} (ε : {ε : Fin 2 // ε.val < dgr H v}) (h : H.Adj v w) (e : (L v ε).1 = w) :
    sgFun L (v, ε.1) = (w, ((L w).symm ⟨v, h.symm⟩).1) := by
  subst e
  unfold sgFun
  rw [dif_pos ε.2]

lemma sgFun_inv (L : Lab H) (x : Fin N × Fin 2) : sgFun L (sgFun L x) = x := by
  obtain ⟨v, ε⟩ := x
  by_cases h : ε.val < dgr H v
  · have e := sgFun_of (L := L) (v := v) ⟨ε, h⟩ (L v ⟨ε, h⟩).2 rfl
    dsimp only at e
    rw [e]
    set w := (L v ⟨ε, h⟩).1 with hw
    have hadj : H.Adj v w := (L v ⟨ε, h⟩).2
    rw [sgFun_of (L := L) ((L w).symm ⟨v, hadj.symm⟩) hadj.symm (by rw [apply_symm_apply])]
    have : (⟨w, hadj⟩ : {w // H.Adj v w}) = L v ⟨ε, h⟩ := Subtype.ext hw
    rw [this, symm_apply_apply]
  · have e : sgFun L (v, ε) = (v, ε) := by unfold sgFun; rw [dif_neg h]
    rw [e, e]

def sg (L : Lab H) : Perm (Fin N × Fin 2) := Function.Involutive.toPerm (sgFun L) (sgFun_inv L)

lemma sg_of {L : Lab H} {v w : Fin N} (ε : {ε : Fin 2 // ε.val < dgr H v}) (h : H.Adj v w) (e : (L v ε).1 = w) :
    sg L (v, ε.1) = (w, ((L w).symm ⟨v, h.symm⟩).1) := sgFun_of ε h e

lemma sg_fst (L : Lab H) {v : Fin N} (ε : {ε : Fin 2 // ε.val < dgr H v}) : (sg L (v, ε.1)).1 = (L v ε).1 := by
  rw [sg_of ε (L v ε).2 rfl]

lemma sg_inj : Function.Injective (sg (H := H)) := by
  intro L L' h
  funext v
  ext ε
  rw [← sg_fst L, ← sg_fst L', h]

/-- The matchings of the half-edges of `H` which project to `H`. -/
def MatH (H : SimpleGraph (Fin N)) : Finset (Perm (Fin N × Fin 2)) :=
  Fl (mOn (halfs (dgr H))) fun σ => (∀ x ∈ halfs (dgr H), H.Adj x.1 (σ x).1) ∧ NoDbl (halfs (dgr H)) σ ∧
    ∀ u v, H.Adj u v → ∃ x ∈ halfs (dgr H), x.1 = u ∧ (σ x).1 = v

lemma sg_mem (L : Lab H) : sg L ∈ MatH H := by
  have adj : ∀ x ∈ halfs (dgr H), H.Adj x.1 (sg L x).1 := by
    rintro ⟨v, ε⟩ hx
    rw [mem_halfs] at hx
    have := sg_fst L (v := v) ⟨ε, hx⟩
    dsimp only at this ⊢
    rw [this]
    exact (L v ⟨ε, hx⟩).2
  unfold MatH
  rw [mem_Fl, mem_mOn]
  refine ⟨⟨fun x => sgFun_inv L x, fun x => ?_⟩, adj, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hc
      rw [mem_halfs] at hc
      exact h (by change sgFun L x = x; unfold sgFun; rw [dif_neg hc])
    · intro h e
      have := adj x h
      rw [e] at this
      exact this.ne rfl
  · intro v hv e
    obtain ⟨h0, h1⟩ := (mem_filter.1 hv).2
    rw [mem_halfs] at h0 h1
    have a0 := sg_fst L (v := v) ⟨0, h0⟩
    have a1 := sg_fst L (v := v) ⟨1, h1⟩
    dsimp only at a0 a1
    rw [a0, a1] at e
    have := (L v).injective (Subtype.ext e)
    simp at this
  · intro u v h
    set ε := (L u).symm ⟨v, h⟩ with hε
    refine ⟨(u, ε.1), mem_halfs.2 ε.2, rfl, ?_⟩
    rw [sg_fst, hε, apply_symm_apply]

/-- At least `∏ v, (deg v)!` matchings project to `H`. -/
lemma card_MatH (hH : ∀ v, dgr H v ≤ 2) : ∏ v, (dgr H v).factorial ≤ (MatH H).card := by
  have c1 : ∀ v, Fintype.card {ε : Fin 2 // ε.val < dgr H v} = dgr H v := by
    intro v
    have : ∀ a ≤ 2, Fintype.card {ε : Fin 2 // ε.val < a} = a := by
      intro a ha
      interval_cases a <;> simp [Fintype.card_subtype]; decide
    exact this _ (hH v)
  have c2 : ∀ v, Fintype.card {w // H.Adj v w} = dgr H v := by
    intro v
    rw [Fintype.card_subtype]; rfl
  have c3 : Fintype.card (Lab H) = ∏ v, (dgr H v).factorial := by
    rw [Fintype.card_pi]
    refine prod_congr rfl fun v _ => ?_
    rw [Fintype.card_equiv (Fintype.equivOfCardEq ((c1 v).trans (c2 v).symm)), c1]
  rw [← c3, ← card_univ]
  exact card_le_card_of_injOn sg (fun L _ => sg_mem L) sg_inj.injOn

end labels

/-! ## Pairs of factorizations with the same union -/

/-- Pairs of tuples of `k` disjoint 2-factors with the same union. -/
def twin (N k : ℕ) : Finset ((Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))) :=
  Fl (facts N k ×ˢ facts N k) fun p => union p.1 = union p.2

lemma col_eq_fiber (G : SimpleGraph (Fin N)) : Col k G = (Fl (facts N k) fun F => union F = G).card := by
  unfold Col facts
  rw [Fl_eq, Fl_eq, Fl_Fl]

lemma sum_col : ∑ G ∈ regs N (2 * k), Col k G = (facts N k).card := by
  simp only [col_eq_fiber]
  rw [card_eq_sum_card_fiberwise (f := union) (t := regs N (2 * k)) fun F hF => union_mem_regs (mem_facts.1 hF)]
  exact sum_congr rfl fun G _ => by rw [Fl_eq]

lemma sum_col_sq : ∑ G ∈ regs N (2 * k), Col k G ^ 2 = (twin N k).card := by
  have h : (twin N k).card = ∑ G ∈ regs N (2 * k), ((twin N k).filter fun p => union p.1 = G).card := by
    refine card_eq_sum_card_fiberwise fun p hp => ?_
    rw [mem_coe] at hp ⊢
    have := (mem_product.1 (mem_Fl.1 hp).1).1
    exact union_mem_regs (mem_facts.1 this)
  rw [h]
  refine sum_congr rfl fun G _ => ?_
  have : (twin N k).filter (fun p => union p.1 = G)
      = (Fl (facts N k) fun F => union F = G) ×ˢ Fl (facts N k) fun F => union F = G := by
    ext ⟨F, F'⟩
    rw [mem_filter, mem_product, mem_Fl, mem_Fl]
    unfold twin
    rw [mem_Fl, mem_product]
    dsimp only
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
  rw [this, card_product, col_eq_fiber, sq]

/-- The cell `(i, j)` of a pair. -/
def cellG (p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))) (i j : Fin k) : SimpleGraph (Fin N) :=
  p.1 i ⊓ p.2 j

/-- The degree profile of a pair. -/
def prof (p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))) : Fin N → Fin k → Fin k → Fin 3 :=
  fun v i j => ⟨min (dgr (cellG p i j) v) 2, by omega⟩

/-- The half-edges of the cells of a profile. -/
def cellsH (A : Fin N → Fin k → Fin k → Fin 3) (c : Fin k ×ₗ Fin k) : Finset (Fin N × Fin 2) :=
  halfs fun v => (A v (ofLex c).1 (ofLex c).2).val

/-- The tuples of matchings without loop, common edge or double edge. -/
def GoodM (A : Fin N → Fin k → Fin k → Fin 3) : Finset (Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) :=
  Fl (Om (cellsH A)) fun τ => Good (Evs (cellsH A)) τ ∧ ∀ c, NoDbl (cellsH A c) (τ c)

lemma mem_twin {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} :
    p ∈ twin N k ↔ (IsPartial p.1 ∧ IsPartial p.2) ∧ union p.1 = union p.2 := by
  unfold twin
  rw [mem_Fl, mem_product, mem_facts, mem_facts]

lemma dgr_cell_le {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} (hp : p ∈ twin N k)
    (i j : Fin k) (v : Fin N) : dgr (cellG p i j) v ≤ 2 := by
  have h := mem_regs.1 ((mem_twin.1 hp).1.1.1 i) v
  rw [← h]
  unfold dgr
  refine card_le_card fun w hw => ?_
  rw [mem_filter] at hw ⊢
  exact ⟨hw.1, hw.2.1⟩

lemma prof_val {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} (hp : p ∈ twin N k)
    (v : Fin N) (i j : Fin k) : (prof p v i j).val = dgr (cellG p i j) v := min_eq_left (dgr_cell_le hp i j v)

lemma unique_colour {F : Fin k → SimpleGraph (Fin N)} (hF : IsPartial F) {i j : Fin k} {u v : Fin N}
    (h : (F i).Adj u v) (h' : (F j).Adj u v) : i = j := by
  by_contra hne
  exact SimpleGraph.disjoint_left.1 (hF.2 hne) u v h h'

lemma prof_mem {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} (hp : p ∈ twin N k) :
    prof p ∈ profiles N k := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_twin.1 hp
  have row : ∀ {F F' : Fin k → SimpleGraph (Fin N)}, IsPartial F → IsPartial F' → union F = union F' → ∀ v i,
      ∑ j, (univ.filter fun w => (F i).Adj v w ∧ (F' j).Adj v w).card = 2 := by
    intro F F' hF hF' he v i
    rw [← mem_regs.1 (hF.1 i) v, ← card_biUnion]
    · congr 1
      ext w
      simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨j, h, _⟩; exact h
      · intro h
        have : (union F').Adj v w := he ▸ (union_adj F v w).2 ⟨i, h⟩
        obtain ⟨j, hj⟩ := (union_adj F' v w).1 this
        exact ⟨j, h, hj⟩
    · intro j _ j' _ hjj
      refine disjoint_left.2 fun w hw hw' => hjj ?_
      exact unique_colour hF' (mem_filter.1 hw).2.2 (mem_filter.1 hw').2.2
  unfold profiles
  rw [Fintype.mem_piFinset]
  intro v
  unfold degMats
  rw [mem_filter]
  refine ⟨mem_univ _, fun i => ?_, fun j => ?_⟩
  · simp only [prof_val hp]
    rw [← row h1 h2 h3 v i]
    refine sum_congr rfl fun j _ => ?_
    unfold dgr
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl
  · simp only [prof_val hp]
    rw [← row h2 h1 h3.symm v j]
    refine sum_congr rfl fun i _ => ?_
    unfold dgr
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm

lemma cellsH_prof {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} (hp : p ∈ twin N k)
    (c : Fin k ×ₗ Fin k) : cellsH (prof p) c = halfs (dgr (cellG p (ofLex c).1 (ofLex c).2)) := by
  unfold cellsH
  congr 1
  funext v
  exact prof_val hp v _ _

/-- The labelled matchings of a pair. -/
def LabT (p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))) :
    Finset (Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)) :=
  Fintype.piFinset fun c => MatH (cellG p (ofLex c).1 (ofLex c).2)

/-- The product of the `a!`. -/
def facA (A : Fin N → Fin k → Fin k → Fin 3) : ℕ := ∏ v, ∏ i, ∏ j, (A v i j).val.factorial

lemma facA_pos (A : Fin N → Fin k → Fin k → Fin 3) : 0 < facA A :=
  prod_pos fun _ _ => prod_pos fun _ _ => prod_pos fun _ _ => Nat.factorial_pos _

lemma card_LabT {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} (hp : p ∈ twin N k) :
    facA (prof p) ≤ (LabT p).card := by
  unfold LabT facA
  rw [Fintype.card_piFinset]
  have e : ∏ v, ∏ i, ∏ j, (prof p v i j).val.factorial =
      ∏ c : Fin k ×ₗ Fin k, ∏ v, (dgr (cellG p (ofLex c).1 (ofLex c).2) v).factorial := by
    rw [prod_comm (s := (univ : Finset (Fin k ×ₗ Fin k)))]
    refine prod_congr rfl fun v _ => ?_
    rw [← Fintype.prod_prod_type' (fun i j => (prof p v i j).val.factorial)]
    refine (Fintype.prod_equiv (ofLex : Fin k ×ₗ Fin k ≃ Fin k × Fin k) _ _ fun c => ?_).symm
    rw [prof_val hp]
  rw [e]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun c _ => card_MatH fun v => dgr_cell_le hp _ _ v

lemma mem_LabT {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))}
    {τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)} (h : τ ∈ LabT p) (c : Fin k ×ₗ Fin k) :
    τ c ∈ MatH (cellG p (ofLex c).1 (ofLex c).2) := Fintype.mem_piFinset.1 h c

lemma LabT_sub {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} (hp : p ∈ twin N k) :
    LabT p ⊆ GoodM (prof p) := by
  intro τ hτ
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_twin.1 hp
  have hc := fun c => mem_Fl.1 (mem_LabT hτ c)
  simp only [← cellsH_prof hp] at hc
  have hOm : ∀ c, τ c ∈ mOn (cellsH (prof p) c) := fun c => (hc c).1
  have adj : ∀ c, ∀ x ∈ cellsH (prof p) c, (cellG p (ofLex c).1 (ofLex c).2).Adj x.1 (τ c x).1 := fun c => (hc c).2.1
  unfold GoodM
  rw [mem_Fl]
  refine ⟨mem_Om.2 hOm, ⟨fun c x hl => ?_, fun t ht => ?_⟩, fun c => (hc c).2.2.1⟩
  · have hx := (edge_mem (hOm c) hl.1 rfl).1
    exact (adj c x hx).ne hl.2
  · obtain ⟨hlt, _, ⟨e1, e2⟩, ⟨m1, _⟩, m2, _⟩ := mem_Evs.1 ht
    rintro ⟨a, a'⟩
    have b := adj _ _ m1
    have b' := adj _ _ m2
    unfold On at a a'
    rw [a] at b
    rw [a', e1, e2] at b'
    refine hlt.ne (ofLex.injective (Prod.ext ?_ ?_))
    · exact unique_colour h1 b.1 b'.1
    · exact unique_colour h2 b.2 b'.2

/-- The labelled matchings determine the pair. -/
lemma LabT_inj {p q : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))} (hp : p ∈ twin N k)
    (hq : q ∈ twin N k) (hpq : prof p = prof q) {τ : Fin k ×ₗ Fin k → Perm (Fin N × Fin 2)} (h : τ ∈ LabT p)
    (h' : τ ∈ LabT q) : p = q := by
  have half : ∀ {p q : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))}, p ∈ twin N k → q ∈ twin N k →
      prof p = prof q → τ ∈ LabT p → τ ∈ LabT q → ∀ i j u v, (cellG p i j).Adj u v → (cellG q i j).Adj u v := by
    intro p q hp hq hpq h h' i j u v huv
    have a := (mem_Fl.1 (mem_LabT h (toLex (i, j)))).2.2.2 u v huv
    obtain ⟨x, hx, rfl, rfl⟩ := a
    refine (mem_Fl.1 (mem_LabT h' (toLex (i, j)))).2.1 x ?_
    rw [← cellsH_prof hp, hpq, cellsH_prof hq] at hx
    exact hx
  have cells : ∀ i j u v, (cellG p i j).Adj u v ↔ (cellG q i j).Adj u v := fun i j u v =>
    ⟨half hp hq hpq h h' i j u v, half hq hp hpq.symm h' h i j u v⟩
  have rec1 : ∀ {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))}, p ∈ twin N k → ∀ i u v,
      (p.1 i).Adj u v ↔ ∃ j, (cellG p i j).Adj u v := by
    intro p hp i u v
    obtain ⟨_, h3⟩ := mem_twin.1 hp
    constructor
    · intro h
      have : (union p.2).Adj u v := h3 ▸ (union_adj p.1 u v).2 ⟨i, h⟩
      obtain ⟨j, hj⟩ := (union_adj p.2 u v).1 this
      exact ⟨j, h, hj⟩
    · rintro ⟨j, h, _⟩; exact h
  have rec2 : ∀ {p : (Fin k → SimpleGraph (Fin N)) × (Fin k → SimpleGraph (Fin N))}, p ∈ twin N k → ∀ j u v,
      (p.2 j).Adj u v ↔ ∃ i, (cellG p i j).Adj u v := by
    intro p hp j u v
    obtain ⟨_, h3⟩ := mem_twin.1 hp
    constructor
    · intro h
      have : (union p.1).Adj u v := h3 ▸ (union_adj p.2 u v).2 ⟨j, h⟩
      obtain ⟨i, hi⟩ := (union_adj p.1 u v).1 this
      exact ⟨i, hi, h⟩
    · rintro ⟨i, _, h⟩; exact h
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · ext u v
    rw [rec1 hp, rec1 hq]
    exact exists_congr fun j => cells i j u v
  · ext u v
    rw [rec2 hp, rec2 hq]
    exact exists_congr fun i => cells i j u v

/-- **The second moment and the matchings of half-edges.** -/
theorem card_twin_le (N k : ℕ) :
    ((twin N k).card : ℝ) ≤ ∑ A ∈ profiles N k, ((facA A : ℕ) : ℝ)⁻¹ * (GoodM A).card := by
  have h : (twin N k).card = ∑ A ∈ profiles N k, ((twin N k).filter fun p => prof p = A).card :=
    card_eq_sum_card_fiberwise fun p hp => prof_mem hp
  rw [h, Nat.cast_sum]
  refine sum_le_sum fun A _ => ?_
  have hpos : (0 : ℝ) < facA A := by exact_mod_cast facA_pos A
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  have key : ((twin N k).filter fun p => prof p = A).card * facA A ≤ (GoodM A).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (g := fun p => (LabT p).card) fun p hp => ?_) ?_
    · obtain ⟨hp', rfl⟩ := mem_filter.1 hp
      exact card_LabT hp'
    rw [← card_biUnion]
    · refine card_le_card fun τ hτ => ?_
      obtain ⟨p, hp, h⟩ := mem_biUnion.1 hτ
      obtain ⟨hp', rfl⟩ := mem_filter.1 hp
      exact LabT_sub hp' h
    · intro p hp q hq hne
      obtain ⟨hp, e⟩ := mem_filter.1 hp
      obtain ⟨hq, e'⟩ := mem_filter.1 hq
      exact disjoint_left.2 fun τ h h' => hne (LabT_inj hp hq (e.trans e'.symm) h h')
  exact_mod_cast key

/-! ## The numbers of a profile -/

lemma card_fibre_halfs {a : Fin N → ℕ} (ha : ∀ v, a v ≤ 2) (v : Fin N) :
    (univ.filter fun ε : Fin 2 => (v, ε) ∈ halfs a).card = a v := by
  simp only [mem_halfs]
  have : ∀ b ≤ 2, (univ.filter fun ε : Fin 2 => ε.val < b).card = b := by
    intro b hb
    interval_cases b <;> decide
  exact this _ (ha v)

lemma card_halfs {a : Fin N → ℕ} (ha : ∀ v, a v ≤ 2) : (halfs a).card = ∑ v, a v := by
  unfold halfs
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_fibre_halfs ha v, card_filter]
  exact sum_congr rfl fun ε _ => by simp [mem_halfs]

lemma fin3_le (x : Fin 3) : x.val ≤ 2 := by omega

lemma card_cellsH (A : Fin N → Fin k → Fin k → Fin 3) (c : Fin k ×ₗ Fin k) :
    (cellsH A c).card = cellM A (ofLex c).1 (ofLex c).2 := card_halfs fun _ => fin3_le _

lemma card_Two_cellsH (A : Fin N → Fin k → Fin k → Fin 3) (c : Fin k ×ₗ Fin k) :
    (Two (cellsH A c)).card = (univ.filter fun v => A v (ofLex c).1 (ofLex c).2 = 2).card := by
  congr 1
  ext v
  simp only [Two, cellsH, mem_filter, mem_univ, true_and, mem_halfs]
  generalize A v (ofLex c).1 (ofLex c).2 = x
  revert x; decide

/-- `w(A) = ∏ (a!)⁻¹ |Ω|`. -/
lemma gaussW_eq (A : Fin N → Fin k → Fin k → Fin 3) :
    gaussW A = ((facA A : ℕ) : ℝ)⁻¹ * (Om (cellsH A)).card := by
  unfold gaussW
  congr 1
  · unfold facA
    push_cast
    simp only [prod_inv_distrib]
  · unfold Om
    rw [Fintype.card_piFinset, Nat.cast_prod, ← Fintype.prod_prod_type' (fun i j =>
      if Even (cellM A i j) then ((cellM A i j - 1).doubleFactorial : ℝ) else 0)]
    refine (Fintype.prod_equiv (ofLex : Fin k ×ₗ Fin k ≃ Fin k × Fin k) _ _ fun c => ?_).symm
    rw [card_mOn, card_cellsH]
    split_ifs <;> simp

lemma gaussW_nonneg (A : Fin N → Fin k → Fin k → Fin 3) : 0 ≤ gaussW A := by
  rw [gaussW_eq]; positivity

lemma goodM_le_gaussW (A : Fin N → Fin k → Fin k → Fin 3) :
    ((facA A : ℕ) : ℝ)⁻¹ * (GoodM A).card ≤ gaussW A := by
  rw [gaussW_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Nat.cast_le.2 (card_le_card fun τ hτ => (mem_Fl.1 hτ).1)

/-- The number of the coincidences between two cells. -/
lemma card_evs (A : Fin N → Fin k → Fin k → Fin 3) {a c : Fin k ×ₗ Fin k} (hac : a < c) :
    (2 : ℝ) * ((Evs (cellsH A)).filter fun t => (t.1.1, t.2.1) = (a, c)).card =
      (∑ v, ((A v (ofLex a).1 (ofLex a).2).val * (A v (ofLex c).1 (ofLex c).2).val : ℝ)) ^ 2 -
        ∑ v, ((A v (ofLex a).1 (ofLex a).2).val * (A v (ofLex c).1 (ofLex c).2).val : ℝ) ^ 2 := by
  rw [← sum_lt]
  congr 1
  set da : Fin N → ℕ := fun v => (A v (ofLex a).1 (ofLex a).2).val
  set dc : Fin N → ℕ := fun v => (A v (ofLex c).1 (ofLex c).2).val
  have ca : ∀ v, (univ.filter fun ε : Fin 2 => (v, ε) ∈ cellsH A a).card = da v :=
    card_fibre_halfs fun v => fin3_le _
  have cc : ∀ v, (univ.filter fun ε : Fin 2 => (v, ε) ∈ cellsH A c).card = dc v :=
    card_fibre_halfs fun v => fin3_le _
  have h : ((Evs (cellsH A)).filter fun t => (t.1.1, t.2.1) = (a, c)).card =
      ((univ.filter fun p : Fin N × Fin N => p.1 < p.2).sigma fun p =>
        ((univ.filter fun ε : Fin 2 => (p.1, ε) ∈ cellsH A a) ×ˢ (univ.filter fun ε : Fin 2 => (p.2, ε) ∈ cellsH A a)) ×ˢ
          ((univ.filter fun ε : Fin 2 => (p.1, ε) ∈ cellsH A c) ×ˢ
            (univ.filter fun ε : Fin 2 => (p.2, ε) ∈ cellsH A c))).card := by
    refine card_bij' (fun t _ => ⟨(t.1.2.1.1, t.1.2.2.1), (t.1.2.1.2, t.1.2.2.2), (t.2.2.1.2, t.2.2.2.2)⟩)
      (fun z _ => ((a, ((z.1.1, z.2.1.1), (z.1.2, z.2.1.2))), (c, ((z.1.1, z.2.2.1), (z.1.2, z.2.2.2)))))
      (fun t ht => ?_) (fun z hz => ?_) (fun t ht => ?_) (fun z _ => rfl)
    · obtain ⟨⟨b, x, y⟩, d, z, w⟩ := t
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨_, m1, ⟨e1, e2⟩, ⟨m2, m3⟩, m4, m5⟩ := mem_Evs.1 h1
      rw [Prod.mk.injEq] at h2
      dsimp only at m1 e1 e2 m2 m3 m4 m5 h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_product]
      refine ⟨m1, ⟨m2, m3⟩, ?_, ?_⟩
      · rw [← e1]; exact m4
      · rw [← e2]; exact m5
    · obtain ⟨⟨u, v⟩, ⟨ε1, ε2⟩, ε3, ε4⟩ := z
      simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_product] at hz
      obtain ⟨m1, ⟨m2, m3⟩, m4, m5⟩ := hz
      exact mem_filter.2 ⟨mem_Evs.2 ⟨hac, m1, ⟨rfl, rfl⟩, ⟨m2, m3⟩, m4, m5⟩, rfl⟩
    · obtain ⟨⟨b, x, y⟩, d, z, w⟩ := t
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨_, m1, ⟨e1, e2⟩, _⟩ := mem_Evs.1 h1
      rw [Prod.mk.injEq] at h2
      dsimp only at e1 e2 h2 ⊢
      obtain ⟨rfl, rfl⟩ := h2
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext e1.symm rfl) (Prod.ext e2.symm rfl)))
  rw [h, card_sigma]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  rw [card_product, card_product, card_product, ca, ca, cc, cc]
  push_cast
  ring

/-- Sums over the coincidences. -/
lemma sum_evs (A : Fin N → Fin k → Fin k → Fin 3) (f : Fin k ×ₗ Fin k → Fin k ×ₗ Fin k → ℝ) :
    ∑ t ∈ Evs (cellsH A), f t.1.1 t.2.1 =
      ∑ p ∈ (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter (fun p => p.1 < p.2),
        (((Evs (cellsH A)).filter fun t => (t.1.1, t.2.1) = p).card : ℝ) * f p.1 p.2 := by
  rw [← sum_fiberwise_of_maps_to
    (t := (univ : Finset ((Fin k ×ₗ Fin k) × (Fin k ×ₗ Fin k))).filter fun p => p.1 < p.2)
    (g := fun t : LE (Fin k ×ₗ Fin k) N × LE (Fin k ×ₗ Fin k) N => (t.1.1, t.2.1))]
  · refine sum_congr rfl fun p _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun t ht => ?_
    rw [← (mem_filter.1 ht).2]
  · intro t ht
    exact mem_filter.2 ⟨mem_univ _, (mem_Evs.1 ht).1⟩

end

end TwoFactorizations.Cell
