module

public import GrayFine.Defs

/-!
# Hamilton cycles as connected graphs of degree two, and components with two marks
-/

@[expose] public section

open SimpleGraph Finset
open Splicing (hamCycleSet)
open CycleLists
open scoped Classical

noncomputable section

namespace GrayFine.Glue

variable {W : Type} [Fintype W]

/-- A connected spanning subgraph of degree two is a Hamilton cycle. -/
theorem ham_of_graph [DecidableEq W] {H G : SimpleGraph W} (hsub : H ≤ G) (h2 : ∀ x, deg H x = 2)
    (hconn : ∀ x y, H.Reachable x y) (u : W) : ∃ E ∈ hamCycleSet G, ∀ e, e ∈ E ↔ e ∈ H.edgeSet := by
  have hne (x : W) : (H.neighborSet x).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    have := h2 x
    unfold deg at this
    omega
  obtain ⟨l, hl, he⟩ := GrayFold.Ports.cycleList H G hsub (fun x _ => h2 x) u (hne u) fun x _ => hconn x u
  refine ⟨(cE l).toFinset, ⟨l, ?_, rfl⟩, fun e => ?_⟩
  · convert hl using 1
    ext x
    exact iff_of_true trivial (hne x)
  · rw [List.mem_toFinset]
    induction e with | _ x y
    exact he x y

/-- The graph of a set of edges. -/
def graphE (E : Finset (Sym2 W)) : SimpleGraph W := fromEdgeSet (E : Set (Sym2 W))

omit [Fintype W] in
lemma chain_reachable {G : SimpleGraph W} : ∀ (l : List W) (a : W), (a :: l).IsChain G.Adj → ∀ x ∈ a :: l, G.Reachable a x
  | [], a, _, x, hx => by
    rw [List.mem_singleton] at hx
    rw [hx]
  | b :: l, a, h, x, hx => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Reachable.refl _
    · exact h1.reachable.trans (chain_reachable l b h2 x hx)

/-- A Hamilton cycle is a connected spanning graph of degree two. -/
theorem graph_of_ham [DecidableEq W] {G : SimpleGraph W} {E : Finset (Sym2 W)} (hE : E ∈ hamCycleSet G) :
    (∀ x y, s(x, y) ∈ E ↔ (graphE E).Adj x y) ∧ graphE E ≤ G ∧ (∀ x, deg (graphE E) x = 2) ∧
      ∀ x y, (graphE E).Reachable x y := by
  obtain ⟨l, hl, rfl⟩ := hE
  have hne : l ≠ [] := by
    intro h
    have := hl.len
    simp [h] at this
  have hform := Gray3.permEdges_formPerm hl
  set p := l.formPerm
  have hmem (v : W) : v ∈ l := (hl.mem v).mpr trivial
  have hadj (v : W) : G.Adj v (p v) := Gray3.adj_formPerm hl.nodup hl.chain (hmem v)
  have hin (x y : W) : s(x, y) ∈ (cE l).toFinset ↔ p x = y ∨ p y = x := by
    rw [← hform, Gray3.permEdges, mem_image]
    constructor
    · rintro ⟨v, _, h⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (h1 ▸ h2)
      · exact Or.inr (h1 ▸ h2)
    · rintro (rfl | rfl)
      · exact ⟨x, mem_univ _, rfl⟩
      · exact ⟨y, mem_univ _, Sym2.eq_swap⟩
  have hsub : ∀ x y, s(x, y) ∈ (cE l).toFinset → G.Adj x y := by
    intro x y h
    rcases (hin x y).mp h with rfl | rfl
    · exact hadj x
    · exact (hadj y).symm
  have hiff : ∀ x y, s(x, y) ∈ (cE l).toFinset ↔ (graphE (cE l).toFinset).Adj x y := by
    intro x y
    unfold graphE
    rw [fromEdgeSet_adj]
    exact ⟨fun h => ⟨h, (hsub x y h).ne⟩, fun h => h.1⟩
  refine ⟨hiff, fun x y h => hsub x y ((hiff x y).mpr h), fun x => ?_, fun x y => ?_⟩
  · have h1 : (graphE (cE l).toFinset).neighborSet x = {p x, p.symm x} := by
      ext y
      change (graphE (cE l).toFinset).Adj x y ↔ y = p x ∨ y = p.symm x
      rw [← hiff, hin, Equiv.eq_symm_apply, eq_comm]
    rw [deg, h1, Set.ncard_pair]
    intro h
    -- the permutation has no two-cycle, since the length is at least three
    obtain ⟨i, hi, hx⟩ := List.getElem_of_mem (hmem x)
    have h3 : p (p x) = x := by rw [h]; exact p.apply_symm_apply x
    have h4 : p x = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
      rw [← hx]; exact List.formPerm_apply_getElem l hl.nodup i hi
    have h5 : p (p x) = l[((i + 1) % l.length + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
      rw [h4]; exact List.formPerm_apply_getElem l hl.nodup _ _
    rw [h5, ← hx, hl.nodup.getElem_inj_iff] at h3
    have h6 := hl.len
    rw [Nat.mod_add_mod] at h3
    rcases Nat.lt_or_ge (i + 1 + 1) l.length with h7 | h7
    · rw [Nat.mod_eq_of_lt h7] at h3; omega
    · have h8 : i + 1 + 1 = l.length + (i + 1 + 1 - l.length) := by omega
      rw [h8, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h3
      omega
  · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have h1 : (a :: t).IsChain (graphE (cE (a :: t)).toFinset).Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [← hiff, hin]
      left
      have := List.formPerm_apply_lt_getElem (a :: t) hl.nodup i hi
      exact this
    exact ((chain_reachable t a h1 x (hmem x)).symm).trans (chain_reachable t a h1 y (hmem y))

/-! ### Components with marks -/

/-- In a component where every vertex has degree two, or degree one and a mark, there are zero or two marks. -/
theorem two_marks {G : SimpleGraph W} (m : W → Prop) (p : W) (h : ∀ q, G.Reachable p q → deg G q + (if m q then 1 else 0) = 2)
    (hp : m p) : ∃ q, q ≠ p ∧ m q ∧ G.Reachable p q ∧ ∀ r, m r → G.Reachable p r → r = p ∨ r = q := by
  set K : Finset W := univ.filter fun q => G.Reachable p q
  have hK (q : W) : q ∈ K ↔ G.Reachable p q := by simp [K]
  have hpK : p ∈ K := (hK p).mpr (Reachable.refl _)
  -- the induced graph
  let S : Set W := {q | G.Reachable p q}
  let I := G.induce S
  have hconn : I.Connected := by
    haveI : Nonempty S := ⟨⟨p, Reachable.refl _⟩⟩
    refine ⟨fun a b => ?_⟩
    have key : ∀ q (hq : G.Reachable p q), I.Reachable ⟨p, Reachable.refl _⟩ ⟨q, hq⟩ := by
      intro q hq
      obtain ⟨w⟩ := hq
      have : ∀ {a b : W} (w : G.Walk a b) (ha : G.Reachable p a), I.Reachable ⟨a, ha⟩ ⟨b, ha.trans w.reachable⟩ := by
        intro a b w
        induction w with
        | nil => intro ha; exact Reachable.refl _
        | cons hab w ih =>
          intro ha
          have h1 : I.Adj ⟨_, ha⟩ ⟨_, ha.trans hab.reachable⟩ := hab
          exact h1.reachable.trans (ih _)
      exact this w (Reachable.refl _)
    exact (key a.1 a.2).symm.trans (key b.1 b.2)
  have hdeg (a : S) : I.degree a = deg G a.1 := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, deg, ← Nat.card_coe_set_eq]
    refine Nat.card_congr ⟨fun b => ⟨b.1.1, b.2⟩, fun b => ⟨⟨b.1, a.2.trans (Adj.reachable b.2)⟩, b.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hsum : ∑ a : S, I.degree a = 2 * I.edgeFinset.card := I.sum_degrees_eq_twice_card_edges
  have h1 : ∑ a : S, I.degree a = ∑ q ∈ K, deg G q := by
    rw [sum_congr rfl fun a _ => hdeg a]
    exact (Finset.sum_subtype K (fun q => hK q) (fun q => deg G q)).symm
  have h2 : ∑ q ∈ K, deg G q + (K.filter m).card = 2 * K.card := by
    rw [card_filter, ← sum_add_distrib, sum_congr rfl fun q hq => h q ((hK q).mp hq), sum_const, smul_eq_mul, mul_comm]
  have h3 : Fintype.card S ≤ I.edgeFinset.card + 1 := by
    have := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    simpa [edgeFinset_card] using this
  have h4 : Fintype.card S = K.card := by
    rw [Fintype.card_subtype]
    rfl
  have h5 : 0 < (K.filter m).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hpK, hp⟩⟩
  have h6 : (K.filter m).card = 2 := by omega
  have hpF : p ∈ K.filter m := mem_filter.mpr ⟨hpK, hp⟩
  have h7 : ((K.filter m).erase p).card = 1 := by rw [card_erase_of_mem hpF, h6]
  obtain ⟨q, hq⟩ := card_eq_one.mp h7
  have hq' : q ∈ (K.filter m).erase p := hq ▸ mem_singleton_self q
  obtain ⟨hqp, hqF⟩ := mem_erase.mp hq'
  obtain ⟨hqK, hqm⟩ := mem_filter.mp hqF
  refine ⟨q, hqp, hqm, (hK q).mp hqK, fun r hr hpr => ?_⟩
  by_cases hrp : r = p
  · exact Or.inl hrp
  · right
    have : r ∈ (K.filter m).erase p := mem_erase.mpr ⟨hrp, mem_filter.mpr ⟨(hK r).mpr hpr, hr⟩⟩
    rw [hq] at this
    exact mem_singleton.mp this

end GrayFine.Glue
