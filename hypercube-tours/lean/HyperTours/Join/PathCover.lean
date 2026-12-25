module

public import HyperTours.Named
public import HyperTours.Layers
public import HyperTours.Join.Cycle

/-!
# Path covers obtained by cutting every cycle of a `2`-factor once
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace HyperTours
namespace Join

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma pathCover_of_factor {M : Finset (Sym2 V)} (h : IsTwoFactor G M) :
    ∃ R : Finset (Sym2 V), R ⊆ M ∧ #R ≤ Nat.card (gE M).ConnectedComponent ∧
      IsPathCover G (M \ R) R := by
  classical
  have : Fintype (gE M).ConnectedComponent := Fintype.ofFinite _
  -- one edge in every cycle
  have pick : ∀ c : (gE M).ConnectedComponent, ∃ e ∈ M, ∃ v ∈ e, (gE M).connectedComponentMk v = c := by
    intro c
    have h2 := h.2 c.out
    obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < #{e ∈ M | c.out ∈ e})
    rw [mem_filter] at he
    exact ⟨e, he.1, c.out, he.2, c.out_eq⟩
  choose r rM v vr vc using pick
  set R := univ.image r with hR
  have RM : R ⊆ M := by
    intro e he
    obtain ⟨c, _, rfl⟩ := mem_image.1 he
    exact rM c
  have comp : ∀ c, ∀ x ∈ r c, (gE M).connectedComponentMk x = c := by
    intro c x hx
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 (vr c)
    rw [hw, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact vc c
    · have adj : (gE M).Adj (v c) x := gE_adj.2 ⟨hw ▸ rM c, ne_of_mem h.1 (hw ▸ rM c)⟩
      rw [← vc c]
      exact (SimpleGraph.ConnectedComponent.sound adj.reachable).symm
  have inR : ∀ e ∈ R, ∀ x ∈ e, e = r ((gE M).connectedComponentMk x) := by
    intro e he x hx
    obtain ⟨c, _, rfl⟩ := mem_image.1 he
    rw [comp c x hx]
  have one : ∀ x, #{e ∈ R | x ∈ e} ≤ 1 := by
    intro x
    refine card_le_one.2 fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    rw [inR a ha.1 x ha.2, inR b hb.1 x hb.2]
  have split : ∀ x, #{e ∈ M \ R | x ∈ e} + #{e ∈ R | x ∈ e} = 2 := by
    intro x
    have e : {e ∈ M \ R | x ∈ e} = {e ∈ M | x ∈ e} \ {e ∈ R | x ∈ e} := by
      ext f; simp only [mem_filter, Finset.mem_sdiff]; tauto
    rw [e, card_sdiff_add_card_eq_card (filter_subset_filter _ RM), h.2 x]
  have degP : ∀ x, #{e ∈ M \ R | x ∈ e} = 1 ↔ ∃ e ∈ R, x ∈ e := by
    intro x
    have h1 := split x
    have h2 := one x
    constructor
    · intro h3
      obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < #{e ∈ R | x ∈ e})
      rw [mem_filter] at he
      exact ⟨e, he⟩
    · rintro ⟨e, he⟩
      have : 0 < #{e ∈ R | x ∈ e} := card_pos.2 ⟨e, mem_filter.2 he⟩
      omega
  have le : gE (M \ R) ≤ gE M := fun x y hxy =>
    gE_adj.2 ⟨(mem_sdiff.1 (gE_adj.1 hxy).1).1, (gE_adj.1 hxy).2⟩
  refine ⟨R, RM, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact card_image_le
  refine ⟨fun e he => h.1 e (mem_sdiff.1 he).1, fun x => ?_, ?_, fun a b => ?_⟩
  · have h1 := split x
    have h2 := one x
    omega
  · -- no cycle remains
    intro x p hp
    change (gE (M \ R)).Walk x x at p
    change p.IsCycle at hp
    set S : Set V := {y | y ∈ p.support} with hS
    have two : ∀ y ∈ S, ∀ z, (gE M).Adj y z → z ∈ S ∧ s(y, z) ∈ M \ R := by
      intro y hy z hyz
      have n2 := hp.ncard_neighborSet_toSubgraph_eq_two hy
      have sub : p.toSubgraph.neighborSet y ⊆ (gE (M \ R)).neighborSet y :=
        fun w hw => p.toSubgraph.adj_sub hw
      have nb : ∀ (N : Finset (Sym2 V)), (∀ e ∈ N, e ∈ G.edgeSet) →
          ((gE N).neighborSet y).ncard = #{e ∈ N | y ∈ e} := by
        intro N hN
        have im : (fun w => s(y, w)) '' (gE N).neighborSet y = ↑{e ∈ N | y ∈ e} := by
          ext e
          simp only [Set.mem_image, SimpleGraph.mem_neighborSet, coe_filter, Set.mem_setOf_eq]
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨(gE_adj.1 hw).1, Sym2.mem_mk_left _ _⟩
          · rintro ⟨eN, ye⟩
            obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 ye
            exact ⟨w, gE_adj.2 ⟨eN, ne_of_mem hN eN⟩, rfl⟩
        rw [← Set.ncard_coe_finset, ← im, Set.ncard_image_of_injective]
        exact fun w w' hw => Sym2.congr_right.1 hw
      have nM := nb M h.1
      rw [h.2 y] at nM
      have nP := nb (M \ R) fun e he => h.1 e (mem_sdiff.1 he).1
      have PM : (gE (M \ R)).neighborSet y ⊆ (gE M).neighborSet y := fun w hw => le hw
      have c1 := Set.ncard_le_ncard sub (Set.toFinite _)
      have eq : p.toSubgraph.neighborSet y = (gE M).neighborSet y :=
        Set.eq_of_subset_of_ncard_le (sub.trans PM) (by omega) (Set.toFinite _)
      have hz : z ∈ p.toSubgraph.neighborSet y := eq ▸ hyz
      refine ⟨?_, (gE_adj.1 (sub hz)).1⟩
      exact p.mem_verts_toSubgraph.1 (p.toSubgraph.edge_vert (p.toSubgraph.symm.symm _ _ hz))
    set c := (gE M).connectedComponentMk x with hc
    have xv : (gE M).Reachable x (v c) := SimpleGraph.ConnectedComponent.exact (vc c).symm
    have vS : v c ∈ S :=
      mem_of_reach (fun y z hy hyz => (two y hy z hyz).1) xv p.start_mem_support
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 (vr c)
    have rR : r c ∈ R := mem_image_of_mem _ (mem_univ _)
    have adj : (gE M).Adj (v c) w := gE_adj.2 ⟨hw ▸ rM c, ne_of_mem h.1 (hw ▸ rM c)⟩
    exact (mem_sdiff.1 (two _ vS _ adj).2).2 (hw ▸ rR)
  · constructor
    · intro hab
      have abM := RM hab
      have ne := ne_of_mem h.1 abM
      refine ⟨ne, (degP a).2 ⟨_, hab, Sym2.mem_mk_left _ _⟩,
        (degP b).2 ⟨_, hab, Sym2.mem_mk_right _ _⟩, ?_⟩
      have key : ∀ {y z : V} (q : (gE (M.erase s(a, b))).Walk y z),
          (gE M).connectedComponentMk y = (gE M).connectedComponentMk a →
          (gE (M \ R)).Reachable y z := by
        intro y z q
        induction q with
        | nil => exact fun _ => SimpleGraph.Reachable.refl _
        | @cons y w z adj q ih =>
          intro hy
          obtain ⟨m, yw⟩ := gE_adj.1 adj
          rw [mem_erase] at m
          have notR : s(y, w) ∉ R := by
            intro hR'
            have e1 := inR _ hR' y (Sym2.mem_mk_left _ _)
            have e2 := inR _ hab a (Sym2.mem_mk_left _ _)
            exact m.1 (e1.trans (hy ▸ e2.symm))
          have a1 : (gE (M \ R)).Adj y w := gE_adj.2 ⟨mem_sdiff.2 ⟨m.2, notR⟩, yw⟩
          refine a1.reachable.trans (ih ?_)
          rw [← hy]
          exact (SimpleGraph.ConnectedComponent.sound (le a1).reachable).symm
      obtain ⟨q⟩ := reach_erase h abM
      exact key q rfl
    · rintro ⟨ne, da, db, reach⟩
      obtain ⟨e, eR, ae⟩ := (degP a).1 da
      obtain ⟨f, fR, bf⟩ := (degP b).1 db
      have cc : (gE M).connectedComponentMk a = (gE M).connectedComponentMk b :=
        SimpleGraph.ConnectedComponent.sound (reach.mono le)
      have ef : e = f := by rw [inR e eR a ae, inR f fR b bf, cc]
      rw [← ef] at bf
      rwa [(Sym2.mem_and_mem_iff ne).1 ⟨ae, bf⟩] at eR

/-- A path cover has at most as many edges as there are vertices. -/
lemma card_pathCover_le {P 𝒬 : Finset (Sym2 V)} (h : IsPathCover G P 𝒬) :
    #P ≤ Fintype.card V := by
  have h1 : ∑ v : V, #{e ∈ P | v ∈ e} = ∑ e ∈ P, #{v : V | v ∈ e} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V)) (t := P)
      (fun v e => v ∈ e)
  have h2 : ∀ e ∈ P, #{v : V | v ∈ e} = 2 := by
    intro e he
    have e2 : ({v : V | v ∈ e} : Finset V) = e.toFinset := by
      ext; simp
    refine (congrArg card e2).trans (Sym2.card_toFinset_of_not_isDiag _ ?_)
    exact G.not_isDiag_of_mem_edgeSet (h.edges e he)
  rw [sum_congr rfl h2, sum_const, smul_eq_mul] at h1
  have h3 : ∑ v : V, #{e ∈ P | v ∈ e} ≤ Fintype.card V * 2 := by
    refine (sum_le_card_nsmul univ _ 2 fun v _ => (h.deg v).2).trans ?_
    rw [card_univ, smul_eq_mul]
  omega

end Join
end HyperTours
