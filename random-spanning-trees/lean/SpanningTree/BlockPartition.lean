module

public import SpanningTree.Statement
public import SpanningTree.Bridge

/-!
# Blocks obtained by divisions, and the cost of the quotient
-/

@[expose] public section

open MeasureTheory
open scoped Classical

namespace SpanningTree

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

lemma divide_eq (r : Setoid V) (A : Finset V) : divide r A = MGraph.split r A := rfl

/-- Edges inside a part that cross `A` go from `A` to the rest of the part. -/
lemma crosses_le_between {r : Setoid V} {A B : Finset V}
    (hAB : ∃ v, ∀ w, (w ∈ A ∨ w ∈ B) ↔ r v w) :
    (((ofGraph G).inner r).filter ((ofGraph G).Crosses A)).card ≤ edgesBetween G A B := by
  obtain ⟨v, hv⟩ := hAB
  refine Finset.card_le_card fun e he => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
  have h1 : r ((ofGraph G).src e) ((ofGraph G).tgt e) := (Finset.mem_filter.1 h1).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  unfold MGraph.Crosses at h2
  by_cases h3 : (ofGraph G).src e ∈ A
  · have h4 : (ofGraph G).tgt e ∉ A := fun h => h2 ⟨fun _ => h, fun _ => h3⟩
    have h5 := (hv _).2 (r.trans ((hv _).1 (Or.inl h3)) h1)
    exact ⟨_, h3, _, h5.resolve_left h4, (ofGraph_mk e).symm⟩
  · have h4 : (ofGraph G).tgt e ∈ A := by
      by_contra h; exact h2 ⟨fun h' => absurd h' h3, fun h' => absurd h' h⟩
    have h5 := (hv _).2 (r.trans ((hv _).1 (Or.inl h4)) (r.symm h1))
    exact ⟨_, h4, _, h5.resolve_left h3, (ofGraph_mk e).symm.trans Sym2.eq_swap⟩

lemma between_le_crosses {r : Setoid V} {A B : Finset V} (hd : Disjoint A B)
    (hAB : ∃ v, ∀ w, (w ∈ A ∨ w ∈ B) ↔ r v w) :
    edgesBetween G A B ≤ (((ofGraph G).inner r).filter ((ofGraph G).Crosses A)).card := by
  obtain ⟨v, hv⟩ := hAB
  refine Finset.card_le_card fun e he => ?_
  obtain ⟨a, ha, b, hb, h⟩ := (Finset.mem_filter.1 he).2
  have hbA : b ∉ A := fun h' => Finset.disjoint_left.1 hd h' hb
  have hab : r a b := r.trans (r.symm ((hv a).1 (Or.inl ha))) ((hv b).1 (Or.inr hb))
  rw [← ofGraph_mk e] at h
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hab
    · rw [h1, h2]; exact r.symm hab
  · unfold MGraph.Crosses
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact fun h => hbA (h.1 ha)
    · rw [h1, h2]; exact fun h => hbA (h.2 ha)

lemma reached_few [Nonempty V] {h : ℕ} {r : Setoid V} (hr : Reached G h r) :
    (ofGraph G).nout r + h ≤ h * MGraph.ncl r := by
  induction hr with
  | start => rw [MGraph.nout_top, MGraph.ncl_top]; simp
  | step r A B _ hd hlt ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hdis, hv⟩ := hd
    have h1 := MGraph.nout_split (M := ofGraph G) r A
    have h2 := crosses_le_between (G := G) hv
    obtain ⟨v, hv⟩ := hv
    have h3 := MGraph.ncl_split (r := r) (A := A) ⟨a, ha, b,
      fun h' => Finset.disjoint_left.1 hdis h' hb,
      r.trans (r.symm ((hv a).1 (Or.inl ha))) ((hv b).1 (Or.inr hb))⟩
    have h4 := Nat.mul_le_mul_left h h3
    rw [divide_eq]
    rw [mul_add, mul_one] at h4
    omega

lemma tight_of_blocks {h : ℕ} {r : Setoid V} (hr : IsBlockPartition G h r) :
    (ofGraph G).Tight h r := by
  intro A hA hAr ⟨v, hv, w, hw, hvw⟩
  let B : Finset V := Finset.univ.filter fun x => r v x ∧ x ∉ A
  have hdis : Disjoint A B := Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_filter.1 hx').2.2 hx
  have hcl : ∃ v, ∀ x, (x ∈ A ∨ x ∈ B) ↔ r v x := by
    refine ⟨v, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro (hx | hx)
      · exact hAr v hv x hx
      · exact (Finset.mem_filter.1 hx).2.1
    · by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, hxA⟩)
  exact (hr.2 A B ⟨hA, ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw, hw⟩⟩, hdis, hcl⟩).trans
    (between_le_crosses hdis hcl)

/-- Every part of a block partition is contained in one part at every stage of the divisions. -/
lemma blocks_le_reached {h : ℕ} {r q : Setoid V} (hr : IsBlockPartition G h r)
    (hq : Reached G h q) : r ≤ q := by
  induction hq with
  | start => exact le_top
  | step q A B _ hd hlt ih =>
    obtain ⟨_, _, hdis, v, hv⟩ := hd
    -- an `r`-class cannot meet both `A` and `B`
    have key : ∀ x y, r x y → x ∈ A → y ∈ A := by
      intro x y hxy hx
      by_contra hy
      have hyB : y ∈ B := ((hv y).2 (q.trans ((hv x).1 (Or.inl hx)) (ih hxy))).resolve_left hy
      let A' : Finset V := A.filter fun z => r x z
      let B' : Finset V := B.filter fun z => r x z
      have h1 : Divides r A' B' := by
        refine ⟨⟨x, Finset.mem_filter.2 ⟨hx, r.refl x⟩⟩, ⟨y, Finset.mem_filter.2 ⟨hyB, hxy⟩⟩,
          Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdis), x, fun z => ?_⟩
        constructor
        · rintro (h' | h') <;> exact (Finset.mem_filter.1 h').2
        · intro hz
          rcases (hv z).2 (q.trans ((hv x).1 (Or.inl hx)) (ih hz)) with h' | h'
          · exact Or.inl (Finset.mem_filter.2 ⟨h', hz⟩)
          · exact Or.inr (Finset.mem_filter.2 ⟨h', hz⟩)
      have h2 := hr.2 A' B' h1
      have h3 : edgesBetween G A' B' ≤ edgesBetween G A B := by
        refine Finset.card_le_card fun e he => ?_
        obtain ⟨a, ha, b, hb, h⟩ := (Finset.mem_filter.1 he).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, (Finset.mem_filter.1 ha).1, b,
          (Finset.mem_filter.1 hb).1, h⟩
      omega
    intro x y hxy
    exact ⟨ih hxy, key x y hxy, key y x (r.symm hxy)⟩

theorem blocksUnique : BlocksUnique.{u} := by
  intro V _ G h
  have hfin : Finite (Setoid V) := Finite.of_injective (fun r : Setoid V => fun v w => r v w)
    (fun r s h => Setoid.ext fun v w => iff_of_eq (congrFun (congrFun h v) w))
  have hne : Nonempty {r : Setoid V // Reached G h r} := ⟨⟨⊤, Reached.start⟩⟩
  obtain ⟨⟨r, hr⟩, hmax⟩ := Finite.exists_max
    fun r : {r : Setoid V // Reached G h r} => MGraph.ncl r.1
  refine ⟨r, ⟨hr, fun A B hd => ?_⟩, fun q hq => ?_⟩
  · by_contra hlt
    push Not at hlt
    have h1 := hmax ⟨divide r A, Reached.step r A B hr hd hlt⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hdis, v, hv⟩ := hd
    have h3 := MGraph.ncl_split (r := r) (A := A) ⟨a, ha, b,
      fun h' => Finset.disjoint_left.1 hdis h' hb,
      r.trans (r.symm ((hv a).1 (Or.inl ha))) ((hv b).1 (Or.inr hb))⟩
    have h1 : MGraph.ncl (MGraph.split r A) ≤ MGraph.ncl r := h1
    omega
  · have hr' : IsBlockPartition G h r := by
      refine ⟨hr, fun A B hd => ?_⟩
      by_contra hlt
      push Not at hlt
      have h1 := hmax ⟨divide r A, Reached.step r A B hr hd hlt⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hdis, v, hv⟩ := hd
      have h3 := MGraph.ncl_split (r := r) (A := A) ⟨a, ha, b,
        fun h' => Finset.disjoint_left.1 hdis h' hb,
        r.trans (r.symm ((hv a).1 (Or.inl ha))) ((hv b).1 (Or.inr hb))⟩
      have h1 : MGraph.ncl (MGraph.split r A) ≤ MGraph.ncl r := h1
      omega
    exact le_antisymm (blocks_le_reached hq hr) (blocks_le_reached hr' hq.1)

/-! ## The quotient -/

namespace MGraph
variable {W E : Type*} [Fintype W] [Fintype E]

/-- Contraction of the classes of `r`. -/
def quot (M : MGraph W E) (r : Setoid W) : MGraph (Quotient r) E where
  src e := Quotient.mk r (M.src e)
  tgt e := Quotient.mk r (M.tgt e)

lemma quot_conn {M : MGraph W E} {r : Setoid W} (hr : M.conn (M.inner r) = r) (S : Finset E)
    (v w : W) : (M.quot r).conn S (Quotient.mk r v) (Quotient.mk r w)
      ↔ M.conn (S ∪ M.inner r) v w := by
  have hI : ∀ {a b : W}, r a b → M.conn (S ∪ M.inner r) a b := fun {a b} h =>
    conn_mono (Finset.subset_union_right : M.inner r ⊆ S ∪ M.inner r) (hr.symm ▸ h)
  constructor
  · intro h
    have key : ∀ p q, (M.quot r).conn S p q → ∀ v w, Quotient.mk r v = p → Quotient.mk r w = q →
        M.conn (S ∪ M.inner r) v w := by
      intro p q hpq
      induction hpq with
      | rel p q h =>
        obtain ⟨e, he, rfl, rfl⟩ := h
        intro v w hv hw
        exact (M.conn _).trans' (hI (Quotient.exact hv)) ((M.conn _).trans'
          (conn_edge (Finset.mem_union_left _ he)) (hI (r.symm (Quotient.exact hw))))
      | refl p =>
        intro v w hv hw; exact hI (Quotient.exact (hv.trans hw.symm))
      | symm p q _ ih => intro v w hv hw; exact (M.conn _).symm' (ih w v hw hv)
      | trans p q s _ _ ih1 ih2 =>
        intro v w hv hw
        induction q using Quotient.inductionOn with | _ x
        exact (M.conn _).trans' (ih1 v x hv rfl) (ih2 x w rfl hw)
    exact key _ _ h v w rfl rfl
  · intro h
    have hle : M.conn (S ∪ M.inner r) ≤ Setoid.comap (Quotient.mk r) ((M.quot r).conn S) := by
      refine conn_le fun e he => ?_
      rcases Finset.mem_union.1 he with he | he
      · exact conn_edge (M := M.quot r) he
      · have : Quotient.mk r (M.src e) = Quotient.mk r (M.tgt e) :=
          Quotient.sound (Finset.mem_filter.1 he).2
        show (M.quot r).conn S (Quotient.mk r (M.src e)) (Quotient.mk r (M.tgt e))
        rw [this]
    exact hle h

lemma quot_cc {M : MGraph W E} {r : Setoid W} (hr : M.conn (M.inner r) = r) (S : Finset E) :
    (M.quot r).cc S = M.qcc (M.inner r) S := by
  unfold qcc cc
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun v => Quotient.mk ((M.quot r).conn S) (Quotient.mk r v))
      fun v w h => Quotient.sound ((quot_conn hr S v w).2 h)) ⟨?_, ?_⟩)
  · intro p q h
    induction p using Quotient.inductionOn with | _ v
    induction q using Quotient.inductionOn with | _ w
    exact Quotient.sound ((quot_conn hr S v w).1 (Quotient.exact h))
  · intro p
    induction p using Quotient.inductionOn with | _ q
    induction q using Quotient.inductionOn with | _ v
    exact ⟨Quotient.mk _ v, rfl⟩

end MGraph

lemma isQuotientTree_iff [Nonempty V] (r : Setoid V) (F : Finset G.edgeSet) :
    IsQuotientTree G r F ↔ ((ofGraph G).quot r).IsSpanningTree F := by
  have : Nonempty (Quotient r) := ⟨Quotient.mk r (Classical.arbitrary V)⟩
  unfold IsQuotientTree MGraph.IsSpanningTree
  refine and_congr ?_ (by constructor <;> intro h <;> convert h)
  rw [cc_eq_one]
  constructor
  · intro hc p q
    refine reachable_le (fun a b hab => ?_) (hc.preconnected p q)
    have key : ∀ a b, (∃ v w, Quotient.mk r v = a ∧ Quotient.mk r w = b ∧
        ∃ e ∈ F, (e : Sym2 V) = s(v, w)) → ((ofGraph G).quot r).conn F a b := by
      rintro _ _ ⟨v, w, rfl, rfl, e, he, h⟩
      have h1 := MGraph.conn_edge (M := (ofGraph G).quot r) he
      rw [← ofGraph_mk e] at h
      rcases Sym2.eq_iff.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · simpa only [MGraph.quot, h2, h3] using h1
      · refine Setoid.symm' _ ?_
        simpa only [MGraph.quot, h2, h3] using h1
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hab).2 with h | h
    · exact key _ _ h
    · exact Setoid.symm' _ (key _ _ h)
  · intro hc
    refine ⟨fun p q => ?_⟩
    have h2 : ((ofGraph G).quot r).conn F ≤ (quotientGraph G r F).reachableSetoid :=
      MGraph.conn_le fun e he => by
        by_cases hpq : ((ofGraph G).quot r).src e = ((ofGraph G).quot r).tgt e
        · rw [hpq]
        · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hpq, Or.inl ?_⟩)
          exact ⟨_, _, rfl, rfl, e, he, (ofGraph_mk e).symm⟩
    exact h2 (hc p q)

/-- Kruskal's formula for the quotient. -/
theorem quotientCost_eq (hG : G.Connected) {h : ℕ} (h1 : 1 ≤ h) {r : Setoid V}
    (hr : (ofGraph G).Tight h r) {c : G.edgeSet → ℝ} (h0 : ∀ e, 0 ≤ c e) (hc1 : ∀ e, c e ≤ 1) :
    quotientCost G r c
      = ∫ t in (0 : ℝ)..1, (((ofGraph G).qcc ((ofGraph G).inner r) (lev c t) : ℝ) - 1) := by
  have := hG.nonempty
  have : Nonempty (Quotient r) := ⟨Quotient.mk r (Classical.arbitrary V)⟩
  have hI := MGraph.conn_inner_of_tight h1 hr
  have hM : ((ofGraph G).quot r).cc Finset.univ = 1 := by
    rw [MGraph.quot_cc hI, MGraph.qcc_univ, ofGraph_connected hG]
  have hL : ((ofGraph G).quot r).L c
      = ∫ t in (0 : ℝ)..1, (((ofGraph G).qcc ((ofGraph G).inner r) (lev c t) : ℝ) - 1) := by
    unfold MGraph.L; simp_rw [MGraph.quot_cc hI]
  rw [← hL]
  have hleast := MGraph.isLeast_L (M := (ofGraph G).quot r) h0 hc1 hM
  rw [← hleast.csInf_eq]
  unfold quotientCost iInf
  congr 1
  ext x
  constructor
  · rintro ⟨⟨F, hF⟩, rfl⟩; exact ⟨F, (isQuotientTree_iff r F).1 hF, rfl⟩
  · rintro ⟨F, hF, rfl⟩; exact ⟨⟨F, (isQuotientTree_iff r F).2 hF⟩, rfl⟩

end SpanningTree
