module

public import Gray.FoldLayers
public import Gray.FoldPorts

/-!
# Expanding the contracted paths into cycles
-/

@[expose] public section

namespace GrayFold.Ports

open CycleLists Splicing SimpleGraph

variable {W : Type*}

lemma cycleList [Finite W] (H G : SimpleGraph W) (hsub : H ≤ G) (hc : H.IsCycles)
    (u : W) (hu : (H.neighborSet u).Nonempty)
    (hconn : ∀ x, (H.neighborSet x).Nonempty → H.Reachable x u) :
    ∃ l, IsCycOn G {x | (H.neighborSet x).Nonempty} l ∧
      ∀ x y, s(x,y) ∈ cE l ↔ H.Adj x y := by
  classical
  let := Fintype.ofFinite W
  obtain ⟨p,hp,hv⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk u) rfl hu
  have hn := hp.three_le_length
  have hs : ∀ x, x ∈ p.support ↔ (H.neighborSet x).Nonempty := by
    intro x
    constructor
    · intro hx
      exact Set.Nonempty.mono (p.toSubgraph.neighborSet_subset x)
        (Set.nonempty_of_ncard_ne_zero (by rw [hp.ncard_neighborSet_toSubgraph_eq_two hx]; decide))
    · intro hx
      rw [← Walk.mem_verts_toSubgraph,hv,ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
      exact hconn x hx
  let l := p.support.dropLast
  have hl : 3 ≤ l.length := by simpa [l] using hn
  have he : l ++ [u] = p.support := p.dropLast_support_concat
  have hh : l.take 1 = [u] := by
    have hh : p.support.head? = some u := by rw [List.head?_eq_some_head (Walk.support_ne_nil p), p.head_support]
    rw [← he] at hh
    cases hll : l with
    | nil => simp [hll] at hl
    | cons a t => simpa [hll] using hh
  have hw : l ++ l.take 1 = p.support := by rw [hh,he]
  refine ⟨l,⟨hp.nodup_dropLast_support, ?_, ?_, hl⟩, ?_⟩
  · intro x
    change x ∈ l ↔ (H.neighborSet x).Nonempty
    rw [← hs,← hw,List.mem_append]
    exact ⟨Or.inl,fun h => h.elim id fun hm => List.mem_of_mem_take hm⟩
  · rw [hw]
    exact p.isChain_adj_support.imp fun _ _ h => hsub h
  · intro x y
    rw [cE,hw,Gray3.pE_eq_zipWith,← Walk.edges_eq_zipWith_support (p := p),
      ← Walk.adj_toSubgraph_iff_mem_edges]
    constructor
    · exact p.toSubgraph.adj_sub
    · intro h
      have hx : x ∈ p.toSubgraph.verts := (Walk.mem_verts_toSubgraph p).mpr ((hs x).mpr ⟨y,h⟩)
      exact (hp.adj_toSubgraph_iff_of_isCycles hc hx y).mpr h

variable {P V : Type*} {X : SimpleGraph V} {M : Pairings P}

structure Systems (X : SimpleGraph V) (M : Pairings P) where
  pos : P ↪ V
  H : Layer → SimpleGraph V
  sub : ∀ i, H i ≤ X
  endDeg : ∀ p i, ∃ y, (H i).neighborSet (pos p) = {y}
  midDeg : ∀ x i, x ∉ Set.range pos → ((H i).neighborSet x).Nonempty →
    ((H i).neighborSet x).ncard = 2
  path : ∀ p i, (H i).Reachable (pos p) (pos (M.partner i p))
  touch : ∀ x i, ((H i).neighborSet x).Nonempty → ∃ p, (H i).Reachable x (pos p)

namespace Systems

variable (B : Systems X M) (d : P → Bool)

def graph : SimpleGraph (V × Layer) where
  Adj u v := ((B.H u.2).Adj u.1 v.1 ∧ u.2 = v.2) ∨
    ∃ p, u.1 = B.pos p ∧ v.1 = B.pos p ∧ v.2 = mate (d p) u.2
  symm := by
    constructor
    rintro ⟨x,i⟩ ⟨y,j⟩ (⟨h,hij⟩ | ⟨p,hx,hy,hj⟩)
    · change i = j at hij
      subst j
      exact Or.inl ⟨h.symm,rfl⟩
    · exact Or.inr ⟨p,hy,hx,by rw [hj,mate_involutive]⟩
  loopless := by
    constructor
    rintro ⟨x,i⟩ (⟨h,_⟩ | ⟨p,_,_,h⟩)
    · exact h.ne rfl
    · exact (mate_adj _ _).ne h

lemma graphSub : B.graph d ≤ X □ cycleGraph 4 := by
  rintro ⟨x,i⟩ ⟨y,j⟩ (⟨h,hij⟩ | ⟨p,hx,hy,hj⟩)
  · exact Or.inl ⟨B.sub _ h,hij⟩
  · exact Or.inr ⟨hj.symm ▸ mate_adj (d p) i,hx.trans hy.symm⟩

lemma inside (x : V) (i : Layer) :
    ((B.graph d).neighborSet (x,i)).Nonempty ↔ ((B.H i).neighborSet x).Nonempty := by
  constructor
  · rintro ⟨⟨y,j⟩,⟨h,_⟩|⟨p,hx,_,_⟩⟩
    · exact ⟨y,h⟩
    · obtain ⟨z,hz⟩ := B.endDeg p i
      change x = B.pos p at hx
      rw [hx,hz]
      exact Set.singleton_nonempty _
  · rintro ⟨y,h⟩
    exact ⟨(y,i), Or.inl ⟨h,rfl⟩⟩

lemma regular [Finite V] : (B.graph d).IsCycles := by
  rintro ⟨x,i⟩ hx
  by_cases h : x ∈ Set.range B.pos
  · obtain ⟨p,rfl⟩ := h
    obtain ⟨y,hy⟩ := B.endDeg p i
    have he : (B.graph d).neighborSet (B.pos p,i) =
        {(y,i),(B.pos p,mate (d p) i)} := by
      ext ⟨z,j⟩
      change ((z ∈ (B.H i).neighborSet (B.pos p) ∧ i = j) ∨
        ∃ q, B.pos p = B.pos q ∧ z = B.pos q ∧ j = mate (d q) i) ↔ _
      simp [hy,eq_comm (a := i)]
    rw [he,Set.ncard_pair]
    intro heq
    exact (mate_adj _ _).ne (congrArg Prod.snd heq)
  · have he : (B.graph d).neighborSet (x,i) =
        (fun z => (z,i)) '' (B.H i).neighborSet x := by
      ext ⟨z,j⟩
      constructor
      · rintro (⟨hz,hj⟩|⟨p,hx,_,_⟩)
        · exact ⟨z,hz,Prod.ext rfl hj⟩
        · exact (h ⟨p,hx.symm⟩).elim
      · rintro ⟨w,hw,heq⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
        exact Or.inl ⟨hw,rfl⟩
    rw [he,Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    exact B.midDeg x i h ((B.inside d x i).mp hx)

def lift (i : Layer) : B.H i →g B.graph d where
  toFun x := (x,i)
  map_rel' h := Or.inl ⟨h,rfl⟩

lemma circuitReach {u v : P × Layer} (h : Circuit M d u v) :
    (B.graph d).Reachable (B.pos u.1,u.2) (B.pos v.1,v.2) := by
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · exact (B.path a.1 a.2).map (B.lift d a.2)
    · apply Adj.reachable
      exact Or.inr ⟨a.1,rfl,rfl,rfl⟩
  | refl a => exact Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

def support : Set (V × Layer) := {w | ((B.H w.2).neighborSet w.1).Nonempty}

theorem expandCircuit [Finite V] [Nonempty P]
    (hd : ∀ (x y : P) (i j : Layer), Circuit M d (x,i) (y,j)) :
    ∃ l, IsCycOn (X □ cycleGraph 4) B.support l ∧
      (∀ i x y, s((x,i),(y,i)) ∈ cE l ↔ (B.H i).Adj x y) ∧
      (∀ p i, s((B.pos p,i),(B.pos p,mate (d p) i)) ∈ cE l) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  have hu : ((B.graph d).neighborSet (B.pos p,0)).Nonempty :=
    ⟨(B.pos p,mate (d p) 0),Or.inr ⟨p,rfl,rfl,rfl⟩⟩
  have hc : ∀ w, ((B.graph d).neighborSet w).Nonempty →
      (B.graph d).Reachable w (B.pos p,0) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨q,hq⟩ := B.touch x i ((B.inside d x i).mp hx)
    exact (hq.map (B.lift d i)).trans (B.circuitReach d (hd q p i 0))
  obtain ⟨l,hl,he⟩ := cycleList _ _ (B.graphSub d) (B.regular d) _ hu hc
  refine ⟨l,?_,?_,?_⟩
  · convert hl using 1
    ext ⟨x,i⟩
    exact (B.inside d x i).symm
  · intro i x y
    rw [he]
    constructor
    · rintro (⟨h,_⟩|⟨q,_,_,h⟩)
      · exact h
      · exact ((mate_adj _ _).ne h).elim
    · exact fun h => Or.inl ⟨h,rfl⟩
  · intro q i
    exact (he _ _).mpr (Or.inr ⟨q,rfl,rfl,rfl⟩)

end Systems

end GrayFold.Ports
