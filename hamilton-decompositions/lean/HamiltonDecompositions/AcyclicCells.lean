module

public import HamiltonDecompositions.LemmaHType

/-!
# Proposition 5.2 (1): the probability that a cell has no cycle

A cell has a cycle if and only if some non-empty set `U` of vertices of degree two is stable by the matching (`Cyc`). The
two half-edges of a vertex `v` of degree two are removed and their partners are joined (`LH.del`); this does not change
the existence of a cycle, and every matching of the other half-edges is obtained `|S| - 2` times. This gives the product
`∏ (2h+2t)/(2h+2t+1)`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Equiv
open HamiltonDecompositions.LH (del del_mem del_v del_u del_of inv_of_mem ne_of_mem eq_of_notMem)
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem card_mOn mOn_eq_iff swap_mul_mem')
open TwoFactorizations.Cell (halfs mem_halfs NoDbl Two)
open scoped Classical

noncomputable section

variable {N : ℕ} {S : Finset (Fin N × Fin 2)} {σ : Perm (Fin N × Fin 2)} {v w : Fin N}

/-- A non-empty set of vertices of degree two is stable: there is a cycle. -/
def Cyc (S : Finset (Fin N × Fin 2)) (σ : Perm (Fin N × Fin 2)) : Prop :=
  ∃ U : Finset (Fin N), U.Nonempty ∧ U ⊆ Two S ∧ ∀ v ∈ U, ∀ ε, (σ (v, ε)).1 ∈ U

theorem mem_Two : v ∈ Two S ↔ (v, 0) ∈ S ∧ (v, 1) ∈ S := by simp [Two]

theorem mem_of_Two (h : v ∈ Two S) (ε : Fin 2) : (v, ε) ∈ S := by
  have := mem_Two.1 h
  fin_cases ε
  exacts [this.1, this.2]

theorem fin2_cases (ε : Fin 2) : ε = 0 ∨ ε = 1 := by fin_cases ε <;> simp

theorem fin2_ne : ∀ α β δ : Fin 2, α ≠ β → δ = α ∨ δ = β := by decide

theorem no_two_degree {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V) (h : H.IsAcyclic)
    (hadj : ∀ x, ∃ a b, a ≠ b ∧ H.Adj x a ∧ H.Adj x b) : False := by
  have hdeg : ∀ x, 2 ≤ H.degree x := by
    intro x
    obtain ⟨a, b, hab, h1, h2⟩ := hadj x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_pair hab]
    refine card_le_card fun z hz => ?_
    rw [mem_insert, mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  have h5 := h.ncard_edgeSet_add_one_le_card
  have h6 := H.sum_degrees_eq_twice_card_edges
  have h7 : 2 * Fintype.card V ≤ ∑ x, H.degree x := by
    rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun x _ => hdeg x
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at h5
  omega

/-- The simple graph of a matching. -/
abbrev gr (σ : Perm (Fin N × Fin 2)) : SimpleGraph (Fin N) := SimpleGraph.fromRel fun u v => ∃ ε, (σ (u, ε)).1 = v

theorem gr_adj (h : σ ∈ mOn S) : (gr σ).Adj v w ↔ v ≠ w ∧ ∃ ε, (v, ε) ∈ S ∧ (σ (v, ε)).1 = w := by
  have hinv := inv_of_mem h
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨ε, e⟩ | ⟨ε, e⟩⟩
    · refine ⟨hne, ε, ?_, e⟩
      by_contra hS
      rw [eq_of_notMem h hS] at e
      exact hne e
    · have hS : (w, ε) ∈ S := by
        by_contra hS
        rw [eq_of_notMem h hS] at e
        exact hne e.symm
      refine ⟨hne, (σ (w, ε)).2, ?_, ?_⟩
      · rw [← e]; exact mOn_apply_mem h hS
      · have : (v, (σ (w, ε)).2) = σ (w, ε) := by rw [← e]
        rw [this, hinv]
  · rintro ⟨hne, ε, _, e⟩
    exact ⟨hne, Or.inl ⟨ε, e⟩⟩

/-- `CellAcyc` says that there is no cycle. -/
theorem cellAcyc_iff (h : σ ∈ mOn S) (hS : ∀ v, (v, (1 : Fin 2)) ∈ S → (v, (0 : Fin 2)) ∈ S) :
    CellAcyc S σ ↔ ¬Cyc S σ := by
  have hinv := inv_of_mem h
  constructor
  · rintro ⟨h1, h2, h3⟩ ⟨U, hU, hUS, hcl⟩
    -- the graph induced on `U` has at least `|U|` edges
    have h4 := h3.induce (U : Set (Fin N))
    have : Nonempty (U : Set (Fin N)) := ⟨⟨hU.choose, hU.choose_spec⟩⟩
    refine no_two_degree _ h4 ?_
    · rintro ⟨x, hx⟩
      have hx' : x ∈ U := hx
      have hx2 := hUS hx'
      have a0 := h1 _ (mem_of_Two hx2 0)
      have a1 := h1 _ (mem_of_Two hx2 1)
      have hne := h2 x hx2
      refine ⟨⟨(σ (x, 0)).1, hcl x hx' 0⟩, ⟨(σ (x, 1)).1, hcl x hx' 1⟩, fun e => ?_, ?_, ?_⟩
      · exact hne (congrArg (fun z : (U : Set (Fin N)) => z.1) e)
      · exact (gr_adj h).2 ⟨fun e => a0 e.symm, 0, mem_of_Two hx2 0, rfl⟩
      · exact (gr_adj h).2 ⟨fun e => a1 e.symm, 1, mem_of_Two hx2 1, rfl⟩
  · intro hno
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨v, ε⟩ hx e
      apply hno
      have hne : σ (v, ε) ≠ (v, ε) := ne_of_mem h hx
      have hmem := mOn_apply_mem h hx
      -- the partner is the other half-edge of `v`
      obtain ⟨ε', hε'⟩ : ∃ ε', σ (v, ε) = (v, ε') := ⟨(σ (v, ε)).2, Prod.ext e rfl⟩
      rw [hε'] at hmem hne
      have hεε : ε' ≠ ε := fun e => hne (by rw [e])
      have hback : σ (v, ε') = (v, ε) := by rw [← hε', hinv]
      refine ⟨{v}, singleton_nonempty _, ?_, ?_⟩
      · rw [singleton_subset_iff, mem_Two]
        rcases fin2_cases ε with rfl | rfl <;> rcases fin2_cases ε' with rfl | rfl
        exacts [absurd rfl hεε, ⟨hx, hmem⟩, ⟨hmem, hx⟩, absurd rfl hεε]
      · intro w hw δ
        rw [mem_singleton] at hw ⊢
        subst hw
        rcases fin2_ne ε' ε δ hεε with rfl | rfl
        · rw [hback]
        · rw [hε']
    · intro v hv e
      apply hno
      obtain ⟨w, hw⟩ : ∃ w, w = (σ (v, 0)).1 := ⟨_, rfl⟩
      obtain ⟨α, hα⟩ : ∃ α, σ (v, 0) = (w, α) := ⟨_, Prod.ext hw.symm rfl⟩
      obtain ⟨β, hβ⟩ : ∃ β, σ (v, 1) = (w, β) := ⟨_, Prod.ext (e ▸ hw.symm) rfl⟩
      have hαβ : α ≠ β := by
        intro e'
        have := σ.injective (hα.trans ((by rw [e'] : (w, α) = (w, β)).trans hβ.symm))
        simp at this
      have m1 : (w, α) ∈ S := hα ▸ mOn_apply_mem h (mem_of_Two hv 0)
      have m2 : (w, β) ∈ S := hβ ▸ mOn_apply_mem h (mem_of_Two hv 1)
      have b1 : σ (w, α) = (v, 0) := by rw [← hα, hinv]
      have b2 : σ (w, β) = (v, 1) := by rw [← hβ, hinv]
      refine ⟨{v, w}, ⟨v, by simp⟩, ?_, ?_⟩
      · intro z hz
        rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hv
        · rw [mem_Two]
          rcases fin2_cases α with rfl | rfl <;> rcases fin2_cases β with rfl | rfl
          exacts [absurd rfl hαβ, ⟨m1, m2⟩, ⟨m2, m1⟩, absurd rfl hαβ]
      · intro z hz δ
        rw [mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl | rfl
        · right
          rcases fin2_cases δ with rfl | rfl
          · rw [hα]
          · rw [hβ]
        · left
          rcases fin2_ne α β δ hαβ with rfl | rfl
          · rw [b1]
          · rw [b2]
    · intro x c hc
      apply hno
      refine ⟨univ.filter fun z => z ∈ c.support, ⟨x, by simp⟩, ?_⟩
      have key : ∀ z ∈ c.support, z ∈ Two S ∧ ∀ ε, (σ (z, ε)).1 ∈ c.support := by
        intro z hz
        have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hz
        obtain ⟨p, q, hpq, hset⟩ := Set.ncard_eq_two.1 h2
        have hp : c.toSubgraph.Adj z p := by
          have : p ∈ c.toSubgraph.neighborSet z := by rw [hset]; simp
          exact this
        have hq : c.toSubgraph.Adj z q := by
          have : q ∈ c.toSubgraph.neighborSet z := by rw [hset]; simp
          exact this
        obtain ⟨_, ε, hε, e1⟩ := (gr_adj h).1 hp.adj_sub
        obtain ⟨_, ε', hε', e2⟩ := (gr_adj h).1 hq.adj_sub
        have hne : ε ≠ ε' := by rintro rfl; exact hpq (e1.symm.trans e2)
        have sp : p ∈ c.support := by
          rw [← SimpleGraph.Walk.mem_verts_toSubgraph]; exact c.toSubgraph.edge_vert hp.symm
        have sq : q ∈ c.support := by
          rw [← SimpleGraph.Walk.mem_verts_toSubgraph]; exact c.toSubgraph.edge_vert hq.symm
        constructor
        · rw [mem_Two]
          rcases fin2_cases ε with rfl | rfl <;> rcases fin2_cases ε' with rfl | rfl
          exacts [absurd rfl hne, ⟨hε, hε'⟩, ⟨hε', hε⟩, absurd rfl hne]
        · intro δ
          rcases fin2_cases ε with rfl | rfl <;> rcases fin2_cases ε' with rfl | rfl <;>
            rcases fin2_cases δ with rfl | rfl
          · exact absurd rfl hne
          · exact absurd rfl hne
          · rw [e1]; exact sp
          · rw [e2]; exact sq
          · rw [e2]; exact sq
          · rw [e1]; exact sp
          · exact absurd rfl hne
          · exact absurd rfl hne
      constructor
      · intro z hz
        exact (key z (mem_filter.1 hz).2).1
      · intro z hz ε
        exact mem_filter.2 ⟨mem_univ _, (key z (mem_filter.1 hz).2).2 ε⟩

/-! ## Removing a vertex of degree two -/

/-- The half-edges without those of `v`. -/
abbrev rmv (S : Finset (Fin N × Fin 2)) (v : Fin N) : Finset (Fin N × Fin 2) := S \ {(v, 0), (v, 1)}

theorem mem_Two_rmv : w ∈ Two (rmv S v) ↔ w ∈ Two S ∧ w ≠ v := by
  rw [mem_Two, mem_Two]
  simp only [mem_sdiff, mem_insert, mem_singleton, Prod.mk.injEq, not_or]
  constructor
  · rintro ⟨⟨a, b, _⟩, c, _⟩
    exact ⟨⟨a, c⟩, fun e => b ⟨e, trivial⟩⟩
  · rintro ⟨⟨a, b⟩, c⟩
    exact ⟨⟨a, fun e => c e.1, fun e => c e.1⟩, b, fun e => c e.1, fun e => c e.1⟩

/-- The removal does not change the existence of a cycle. -/
theorem cyc_del (h : σ ∈ mOn S) (hv : v ∈ Two S) (hl : σ (v, 0) ≠ (v, 1)) :
    Cyc S σ ↔ Cyc (rmv S v) (del σ (v, 0) (v, 1)) := by
  have hinv := inv_of_mem h
  have v0 := mem_of_Two hv 0
  have v1 := mem_of_Two hv 1
  have hne : ((v, 0) : Fin N × Fin 2) ≠ (v, 1) := by simp
  have d0 := del_v h v0 v1 hne hl
  have d1 := del_u h v0 v1 hne hl
  have dz : ∀ z : Fin N × Fin 2, z.1 ≠ v → z ≠ σ (v, 0) → z ≠ σ (v, 1) → del σ (v, 0) (v, 1) z = σ z := by
    intro z hz e1 e2
    exact del_of h v0 v1 hne hl (fun e => hz (by rw [e])) (fun e => hz (by rw [e])) e1 e2
  have n0 : (σ (v, 0)).1 ≠ v := by
    intro e
    rcases fin2_cases (σ (v, 0)).2 with e' | e'
    · exact ne_of_mem h v0 (Prod.ext e e')
    · exact hl (Prod.ext e e')
  have n1 : (σ (v, 1)).1 ≠ v := by
    intro e
    rcases fin2_cases (σ (v, 1)).2 with e' | e'
    · have : σ (v, 1) = (v, 0) := Prod.ext e e'
      exact hl (by rw [← this, hinv])
    · exact ne_of_mem h v1 (Prod.ext e e')
  have back : ∀ z ε, (z : Fin N × Fin 2) = σ (v, ε) → σ z = (v, ε) := by rintro z ε rfl; exact hinv _
  constructor
  · rintro ⟨U, hU, hUS, hcl⟩
    by_cases hvU : v ∈ U
    · refine ⟨U.erase v, ⟨(σ (v, 0)).1, mem_erase.2 ⟨n0, hcl v hvU 0⟩⟩, fun w hw => ?_, fun w hw ε => ?_⟩
      · obtain ⟨a, b⟩ := mem_erase.1 hw
        exact mem_Two_rmv.2 ⟨hUS b, a⟩
      · obtain ⟨a, b⟩ := mem_erase.1 hw
        by_cases e1 : ((w, ε) : Fin N × Fin 2) = σ (v, 0)
        · rw [e1, d0]; exact mem_erase.2 ⟨n1, hcl v hvU 1⟩
        by_cases e2 : ((w, ε) : Fin N × Fin 2) = σ (v, 1)
        · rw [e2, d1]; exact mem_erase.2 ⟨n0, hcl v hvU 0⟩
        rw [dz _ a e1 e2]
        refine mem_erase.2 ⟨fun e => ?_, hcl w b ε⟩
        rcases fin2_cases (σ (w, ε)).2 with e' | e'
        · exact e1 (by rw [← (Prod.ext e e' : σ (w, ε) = (v, 0)), hinv])
        · exact e2 (by rw [← (Prod.ext e e' : σ (w, ε) = (v, 1)), hinv])
    · refine ⟨U, hU, fun w hw => mem_Two_rmv.2 ⟨hUS hw, fun e => hvU (e ▸ hw)⟩, fun w hw ε => ?_⟩
      have hwv : w ≠ v := fun e => hvU (e ▸ hw)
      have a : ∀ δ, ((w, ε) : Fin N × Fin 2) ≠ σ (v, δ) := by
        intro δ e
        have := hcl w hw ε
        rw [back _ _ e] at this
        exact hvU this
      rw [dz _ hwv (a 0) (a 1)]
      exact hcl w hw ε
  · rintro ⟨U, hU, hUS, hcl⟩
    have hvU : v ∉ U := fun e => (mem_Two_rmv.1 (hUS e)).2 rfl
    by_cases h0 : (σ (v, 0)).1 ∈ U
    · have h1 : (σ (v, 1)).1 ∈ U := by
        have := hcl _ h0 (σ (v, 0)).2
        rwa [Prod.mk.eta, d0] at this
      refine ⟨insert v U, insert_nonempty _ _, fun w hw => ?_, fun w hw ε => ?_⟩
      · rcases mem_insert.1 hw with rfl | hw
        exacts [hv, (mem_Two_rmv.1 (hUS hw)).1]
      · rcases mem_insert.1 hw with rfl | hw
        · rcases fin2_cases ε with rfl | rfl
          exacts [mem_insert_of_mem h0, mem_insert_of_mem h1]
        · by_cases e1 : ((w, ε) : Fin N × Fin 2) = σ (v, 0)
          · rw [back _ _ e1]; exact mem_insert_self _ _
          by_cases e2 : ((w, ε) : Fin N × Fin 2) = σ (v, 1)
          · rw [back _ _ e2]; exact mem_insert_self _ _
          have := hcl w hw ε
          rw [dz _ (fun e => hvU (e ▸ hw)) e1 e2] at this
          exact mem_insert_of_mem this
    · have h1 : (σ (v, 1)).1 ∉ U := by
        intro h1
        have := hcl _ h1 (σ (v, 1)).2
        rw [Prod.mk.eta, d1] at this
        exact h0 this
      refine ⟨U, hU, fun w hw => (mem_Two_rmv.1 (hUS hw)).1, fun w hw ε => ?_⟩
      have := hcl w hw ε
      rwa [dz _ (fun e => hvU (e ▸ hw)) (fun e => h0 (by rw [← e]; exact hw)) (fun e => h1 (by rw [← e]; exact hw))] at this

/-- The inverse of `del`: the vertex is inserted in the edge which starts at `x`. -/
def ins (τ : Perm (Fin N × Fin 2)) (v : Fin N) (x : Fin N × Fin 2) : Perm (Fin N × Fin 2) :=
  swap x (v, 1) * (swap (v, 0) (v, 1) * τ) * swap x (v, 1)

/-- **The recursion.** -/
theorem card_nocyc (hv : v ∈ Two S) :
    ((mOn S).filter fun σ => ¬Cyc S σ).card = (S.card - 2) * ((mOn (rmv S v)).filter fun σ => ¬Cyc (rmv S v) σ).card := by
  have v0 := mem_of_Two hv 0
  have v1 := mem_of_Two hv 1
  have hne : ((v, 0) : Fin N × Fin 2) ≠ (v, 1) := by simp
  have hcard : (rmv S v).card = S.card - 2 := by
    rw [card_sdiff_of_subset (by intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption),
      card_pair hne]
  rw [← hcard, card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin N × Fin 2) => σ (v, 0)) (t := rmv S v)]
  · rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hxS, hx'⟩ := mem_sdiff.1 hx
    rw [mem_insert, mem_singleton, not_or] at hx'
    refine card_bij' (fun σ _ => del σ (v, 0) (v, 1)) (fun τ _ => ins τ v x) (fun σ hσ => ?_) (fun τ hτ => ?_)
      (fun σ hσ => ?_) (fun τ hτ => ?_)
    · obtain ⟨hσ, hσx⟩ := mem_filter.1 hσ
      obtain ⟨hσ, hc⟩ := mem_filter.1 hσ
      have hl : σ (v, 0) ≠ (v, 1) := by rw [hσx]; exact hx'.2
      exact mem_filter.2 ⟨del_mem hσ v0 v1 hne hl, by rwa [← cyc_del hσ hv hl]⟩
    · obtain ⟨hτ, hc⟩ := mem_filter.1 hτ
      obtain ⟨hρ, hρv⟩ := swap_mul_mem' hne v0 v1 hτ
      set ρ := swap ((v, 0) : Fin N × Fin 2) (v, 1) * τ with hρd
      have hinv := inv_of_mem hρ
      have hρv' : ρ (v, 1) = (v, 0) := by rw [← hρv, hinv]
      -- `ins τ v x` is the conjugate of `ρ` by the swap of `x` and `(v, 1)`
      have hι : ∀ z, ins τ v x z = swap x (v, 1) (ρ (swap x (v, 1) z)) := fun z => rfl
      have hιmem : ins τ v x ∈ mOn S := by
        rw [mem_mOn]
        refine ⟨fun z => ?_, fun z => ?_⟩
        · rw [hι, hι, swap_apply_self, hinv, swap_apply_self]
        · rw [hι, Ne, swap_apply_eq_iff, ← Ne, (mem_mOn.1 hρ).2, swap_apply_def]
          split_ifs with h1 h2
          · rw [h1]; exact ⟨fun _ => hxS, fun _ => v1⟩
          · rw [h2]; exact ⟨fun _ => v1, fun _ => hxS⟩
          · rfl
      have hιv : ins τ v x (v, 0) = x := by
        rw [hι, swap_apply_of_ne_of_ne (Ne.symm hx'.1) hne, hρv, swap_apply_right]
      have hl : ins τ v x (v, 0) ≠ (v, 1) := by rw [hιv]; exact hx'.2
      have hdel : del (ins τ v x) (v, 0) (v, 1) = τ := by
        unfold del
        rw [hιv]
        ext1 z
        simp only [Perm.mul_apply, hι, swap_apply_self, hρd]
      refine mem_filter.2 ⟨mem_filter.2 ⟨hιmem, ?_⟩, hιv⟩
      rw [cyc_del hιmem hv hl, hdel]; exact hc
    · obtain ⟨_, hσx⟩ := mem_filter.1 hσ
      ext1 z
      unfold ins del
      rw [hσx]
      simp only [Perm.mul_apply, swap_apply_self]
    · obtain ⟨hτ, _⟩ := mem_filter.1 hτ
      obtain ⟨_, hρv⟩ := swap_mul_mem' hne v0 v1 hτ
      have hιv : ins τ v x (v, 0) = x := by
        change swap x (v, 1) ((swap ((v, 0) : Fin N × Fin 2) (v, 1) * τ) (swap x (v, 1) (v, 0))) = x
        rw [swap_apply_of_ne_of_ne (Ne.symm hx'.1) hne, hρv, swap_apply_right]
      unfold del
      rw [hιv]
      ext1 z
      unfold ins
      simp only [Perm.mul_apply, swap_apply_self]
  · intro σ hσ
    obtain ⟨hσ, hc⟩ := mem_filter.1 (mem_coe.1 hσ)
    rw [mem_coe, mem_sdiff, mem_insert, mem_singleton, not_or]
    refine ⟨mOn_apply_mem hσ v0, ne_of_mem hσ v0, fun e => hc ?_⟩
    have hinv := inv_of_mem hσ
    have e : σ (v, 0) = (v, 1) := e
    refine ⟨{v}, singleton_nonempty _, singleton_subset_iff.2 hv, fun w hw ε => ?_⟩
    rw [mem_singleton] at hw ⊢
    subst hw
    rcases fin2_cases ε with rfl | rfl
    · rw [e]
    · rw [← e, hinv]

/-- **Proposition 5.2 (1).** -/
theorem acyclicCells : AcyclicCells := by
  intro N h n₂
  have cardS : ∀ a : Fin N → ℕ, (∀ v, a v ≤ 2) → (halfs a).card =
      (univ.filter fun v => a v = 1).card + 2 * (univ.filter fun v => a v = 2).card := by
    intro a ha
    have h1 : (halfs a).card = ∑ v, a v := TwoFactorizations.Cell.card_halfs ha
    rw [h1, card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have := ha v
    interval_cases a v <;> simp
  induction n₂ with
  | zero =>
    intro a ha _ h2
    rw [range_zero, prod_empty, one_mul]
    congr 2
    refine filter_true_of_mem fun σ hσ => ?_
    rw [cellAcyc_iff hσ (fun v hv => by rw [mem_halfs] at hv ⊢; simp only [Fin.val_zero, Fin.val_one] at hv ⊢; omega)]
    rintro ⟨U, ⟨u, hu⟩, hUS, _⟩
    have h3 := (mem_Two.1 (hUS hu)).2
    rw [mem_halfs] at h3
    have h4 : u ∈ univ.filter fun v => a v = 2 := mem_filter.2 ⟨mem_univ _, by
      have := ha u; simp only [Fin.val_one] at h3; omega⟩
    rw [card_eq_zero.1 h2] at h4
    exact absurd h4 (notMem_empty _)
  | succ n ih =>
    intro a ha h1 h2
    obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < (univ.filter fun v => a v = 2).card)
    have hav : a v = 2 := (mem_filter.1 hv).2
    set b := Function.update a v 0 with hb
    have hbv : ∀ w, b w = if w = v then 0 else a w := fun w => by rw [hb, Function.update_apply]
    have hb2 : ∀ w, b w ≤ 2 := fun w => by rw [hbv]; split; exacts [by omega, ha w]
    have hv2 : v ∈ Two (halfs a) := by rw [mem_Two, mem_halfs, mem_halfs]; simp [hav]
    have hrm : rmv (halfs a) v = halfs b := by
      ext ⟨w, ε⟩
      rw [mem_sdiff, mem_halfs, mem_halfs, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      simp only [hbv]
      by_cases e : w = v
      · rcases fin2_cases ε with rfl | rfl <;> simp [e]
      · simp [e]
    have e1 : (univ.filter fun w => b w = 1) = univ.filter fun w => a w = 1 := by
      ext w
      simp only [mem_filter, mem_univ, true_and, hbv]
      by_cases e : w = v
      · simp [e, hav]
      · simp [e]
    have e2 : (univ.filter fun w => b w = 2) = (univ.filter fun w => a w = 2).erase v := by
      ext w
      simp only [mem_filter, mem_univ, true_and, hbv, mem_erase]
      by_cases e : w = v
      · simp [e]
      · simp [e]
    have hb1 : (univ.filter fun w => b w = 1).card = 2 * h := by rw [e1, h1]
    have hb22 : (univ.filter fun w => b w = 2).card = n := by rw [e2, card_erase_of_mem hv, h2]; omega
    have IH := ih b hb2 hb1 hb22
    have cA := cardS a ha
    have cB := cardS b hb2
    rw [h1, h2] at cA
    rw [hb1, hb22] at cB
    have hsupp : ∀ c : Fin N → ℕ, ∀ w, (w, (1 : Fin 2)) ∈ halfs c → (w, (0 : Fin 2)) ∈ halfs c := by
      intro c w hw; rw [mem_halfs] at hw ⊢; simp only [Fin.val_zero, Fin.val_one] at hw ⊢; omega
    have f1 : (mOn (halfs a)).filter (CellAcyc (halfs a)) = (mOn (halfs a)).filter fun σ => ¬Cyc (halfs a) σ :=
      filter_congr fun σ hσ => cellAcyc_iff hσ (hsupp a)
    have f2 : (mOn (halfs b)).filter (CellAcyc (halfs b)) = (mOn (halfs b)).filter fun σ => ¬Cyc (halfs b) σ :=
      filter_congr fun σ hσ => cellAcyc_iff hσ (hsupp b)
    have hrec := card_nocyc hv2
    rw [hrm, ← f1, ← f2, cA] at hrec
    have hm : ((mOn (halfs a)).card : ℝ) = (2 * h + 2 * n + 1) * (mOn (halfs b)).card := by
      rw [card_mOn, card_mOn, cA, cB, if_pos (by exact ⟨h + (n + 1), by ring⟩), if_pos (by exact ⟨h + n, by ring⟩)]
      rcases Nat.eq_zero_or_pos (h + n) with h0 | h0
      · have hh : h = 0 := by omega
        have hn : n = 0 := by omega
        rw [hh, hn]
        norm_num
      · rw [show 2 * h + 2 * (n + 1) - 1 = (2 * h + 2 * n - 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * h + 2 * n - 1 + 2 = 2 * h + 2 * n + 1 by omega]
        push_cast; ring
    rw [hrec, prod_range_succ, hm, show 2 * h + 2 * (n + 1) - 2 = 2 * h + 2 * n by omega]
    push_cast
    rw [IH]
    have : (2 * (h : ℝ) + 2 * n + 1) ≠ 0 := by positivity
    field_simp

end

end HamiltonDecompositions
