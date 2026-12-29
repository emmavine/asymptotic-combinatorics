module

public import Decomp.Color.Propagation

@[expose] public section

/-!
# Two greedy choices

* `spaced`: items with prescribed properties whose vertices are pairwise far from each other;
* `complete`: completing a partial proper colouring with forbidden colours and a capacity for each colour.
-/

namespace Decomp.Absorb

open Finset Function Decomp.Color

/-- **A spaced family of items.** Each vertex belongs to at most `dg` items, an item has at most `b` vertices, and a vertex has at most `Λ`
neighbours in the sense of `bl`. -/
theorem spaced {ι I V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq I] [DecidableEq V] (verts : I → Finset V) (bl : V → Finset V) {b Λ dg : ℕ}
    (sym : ∀ u v, u ∈ bl v ↔ v ∈ bl u) (hΛ : ∀ v, #(bl v) ≤ Λ) (hb : ∀ e, #(verts e) ≤ b) (cand : ι → Finset I)
    (hdg : ∀ i v, #{e ∈ cand i | v ∈ verts e} ≤ dg) (h : ∀ i, Fintype.card ι * (b * Λ * dg) < #(cand i)) :
    ∃ f : ι → I, (∀ i, f i ∈ cand i) ∧ ∀ i j, i ≠ j → ∀ u ∈ verts (f i), ∀ v ∈ verts (f j), v ∉ bl u := by
  classical
  have key : ∀ T : Finset ι, ∃ f : ι → I, (∀ i, f i ∈ cand i) ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ u ∈ verts (f i), ∀ v ∈ verts (f j), v ∉ bl u := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : ∀ i, ∃ e, e ∈ cand i := fun i => card_pos.1 ((Nat.zero_le _).trans_lt (h i))
      choose f hf using this
      exact ⟨f, hf, by simp⟩
    | insert i T hi ih =>
      obtain ⟨f, hf, hs⟩ := ih
      set bad : Finset I := T.biUnion fun j => (verts (f j)).biUnion fun u => (bl u).biUnion fun v => {e ∈ cand i | v ∈ verts e} with hbad
      have hc : #bad ≤ Fintype.card ι * (b * Λ * dg) := by
        refine (card_biUnion_le_card_mul _ _ (b * Λ * dg) fun j _ => ?_).trans (Nat.mul_le_mul_right _ (card_le_univ _))
        refine (card_biUnion_le_card_mul _ _ (Λ * dg) fun u _ => ?_).trans ?_
        · exact (card_biUnion_le_card_mul _ _ dg fun v _ => hdg i v).trans (Nat.mul_le_mul_right _ (hΛ u))
        · rw [mul_assoc]; exact Nat.mul_le_mul_right _ (hb _)
      obtain ⟨e, he, hne⟩ := exists_mem_notMem_of_card_lt_card (hc.trans_lt (h i))
      have far : ∀ j ∈ T, ∀ u ∈ verts (f j), ∀ v ∈ verts e, v ∉ bl u := fun j hj u hu v hv c => hne (by
        rw [hbad]
        exact mem_biUnion.2 ⟨j, hj, mem_biUnion.2 ⟨u, hu, mem_biUnion.2 ⟨v, c, mem_filter.2 ⟨he, hv⟩⟩⟩⟩)
      refine ⟨update f i e, fun j => ?_, fun j hj l hl hjl => ?_⟩
      · rcases eq_or_ne j i with rfl | c
        · rw [update_self]; exact he
        · rw [update_of_ne c]; exact hf j
      · rcases eq_or_ne j i with rfl | c
        · have hl' : l ∈ T := (mem_insert.1 hl).resolve_left hjl.symm
          rw [update_self, update_of_ne hjl.symm]
          intro u hu v hv k
          exact far l hl' v hv u hu ((sym _ _).1 k)
        · have hj' : j ∈ T := (mem_insert.1 hj).resolve_left c
          rcases eq_or_ne l i with rfl | c'
          · rw [update_self, update_of_ne c]
            exact far j hj'
          · rw [update_of_ne c, update_of_ne c']
            exact hs j hj' l ((mem_insert.1 hl).resolve_left c') hjl
  obtain ⟨f, hf, hs⟩ := key univ
  exact ⟨f, hf, fun i j => hs i (mem_univ _) j (mem_univ _)⟩

section

variable {V E κ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] {G : OGraph V E} {a : ℕ}

/-- **Completing a colouring.** `Forb e` are the forbidden colours of `e`; at most `s` arcs receive the same colour. -/
theorem complete (hG : G.DegLE a) (φ : E → Option κ) (hφ : ∀ e f c, G.Adj e f → φ e = some c → φ f ≠ some c) (Forb : E → Finset κ) {f s : ℕ}
    (hf : ∀ e, #(Forb e) ≤ f) (h : (4 * a + f) * s + #{e | φ e = none} < Fintype.card κ * s) :
    ∃ φ' : E → κ, (∀ e c, φ e = some c → φ' e = c) ∧ (∀ e f, G.Adj e f → φ' e ≠ φ' f) ∧ (∀ e, φ e = none → φ' e ∉ Forb e) ∧
      ∀ c, #{e | φ e = none ∧ φ' e = c} ≤ s := by
  classical
  set X : Finset E := {e | φ e = none} with hX
  have key : ∀ T ⊆ X, ∃ ψ : E → Option κ, (∀ e, e ∉ T → ψ e = φ e) ∧ (∀ e ∈ T, ∃ c, ψ e = some c ∧ c ∉ Forb e) ∧
      (∀ e f c, G.Adj e f → ψ e = some c → ψ f ≠ some c) ∧ ∀ c, #{e ∈ X | ψ e = some c} ≤ s := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨φ, fun _ _ => rfl, by simp, hφ, fun c => ?_⟩
      rw [filter_eq_empty_iff.2 fun e he => by rw [(mem_filter.1 he).2]; simp]
      exact Nat.zero_le _
    | insert e T he ih =>
      intro hT
      obtain ⟨ψ, h1, h2, h3, h4⟩ := ih ((subset_insert _ _).trans hT)
      set near : Finset κ := univ.filter fun c => ∃ g, G.Adj g e ∧ ψ g = some c with hnear
      set sat : Finset κ := univ.filter fun c => #{g ∈ X | ψ g = some c} = s with hsat
      have c1 : #near ≤ 4 * a := by
        have : near ⊆ ((univ.filter fun g => G.Adj g e).image ψ).biUnion fun o => o.toFinset := by
          intro c hc
          obtain ⟨g, hg, e1⟩ := (mem_filter.1 hc).2
          exact mem_biUnion.2 ⟨ψ g, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hg⟩), by rw [e1]; simp⟩
        refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ 1 fun o _ => ?_).trans ?_)
        · rcases o with _ | o <;> simp
        · rw [mul_one]
          exact card_image_le.trans (card_adj hG e)
      have c2 : #sat * s ≤ #X := by
        have e1 : ∑ c ∈ sat, #{g ∈ X | ψ g = some c} = #sat * s := by
          rw [sum_congr rfl fun c hc => (mem_filter.1 hc).2, sum_const, smul_eq_mul]
        rw [← e1, ← card_biUnion]
        · exact card_le_card (biUnion_subset.2 fun c _ => filter_subset _ _)
        · intro c _ d _ hcd
          refine disjoint_left.2 fun g hg hg' => hcd ?_
          exact Option.some_injective _ ((mem_filter.1 hg).2.symm.trans (mem_filter.1 hg').2)
      obtain ⟨c, hc⟩ : ∃ c, c ∉ near ∪ Forb e ∪ sat := by
        by_contra hn
        push Not at hn
        have h5 : Fintype.card κ ≤ #near + #(Forb e) + #sat := by
          rw [← card_univ, ← (eq_univ_iff_forall.2 hn)]
          exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
        have h6 := Nat.mul_le_mul_right s h5
        have h7 : (#near + #(Forb e) + #sat) * s ≤ (4 * a + f) * s + #X := by
          rw [add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add c1 (hf e))) c2
        omega
      simp only [mem_union, not_or] at hc
      obtain ⟨⟨n1, n2⟩, n3⟩ := hc
      have n1 : ∀ g, G.Adj g e → ψ g ≠ some c := fun g hg k => n1 (mem_filter.2 ⟨mem_univ _, g, hg, k⟩)
      have n3 : #{g ∈ X | ψ g = some c} < s := lt_of_le_of_ne (h4 c) fun k => n3 (mem_filter.2 ⟨mem_univ _, k⟩)
      refine ⟨update ψ e (some c), fun g hg => ?_, fun g hg => ?_, fun g g' d hgg => ?_, fun d => ?_⟩
      · rw [mem_insert, not_or] at hg
        rw [update_of_ne hg.1]; exact h1 g hg.2
      · rcases eq_or_ne g e with rfl | k
        · exact ⟨c, update_self _ _ _, n2⟩
        · rw [update_of_ne k]; exact h2 g ((mem_insert.1 hg).resolve_left k)
      · rcases eq_or_ne g e with rfl | k
        · rw [update_self, update_of_ne hgg.1.symm]
          intro e1
          rw [← Option.some_injective _ e1]
          exact n1 g' hgg.symm
        · rw [update_of_ne k]
          rcases eq_or_ne g' e with rfl | k'
          · rw [update_self]
            intro e1 e2
            exact n1 g hgg (e1.trans e2.symm)
          · rw [update_of_ne k']; exact h3 g g' d hgg
      · rcases eq_or_ne d c with rfl | k
        · have : ({g ∈ X | update ψ e (some d) g = some d} : Finset E) ⊆ insert e {g ∈ X | ψ g = some d} := by
            intro g hg
            rcases eq_or_ne g e with rfl | k
            · exact mem_insert_self _ _
            · have := mem_filter.1 hg
              rw [update_of_ne k] at this
              exact mem_insert_of_mem (mem_filter.2 this)
          exact (card_le_card this).trans ((card_insert_le _ _).trans n3)
        · refine (card_le_card fun g hg => ?_).trans (h4 d)
          have := mem_filter.1 hg
          rcases eq_or_ne g e with rfl | k'
          · rw [update_self] at this
            exact absurd (Option.some_injective _ this.2).symm k
          · rw [update_of_ne k'] at this
            exact mem_filter.2 this
  obtain ⟨ψ, h1, h2, h3, h4⟩ := key X Subset.rfl
  have h5 : ∀ e, ∃ c, ψ e = some c ∧ (φ e = none → c ∉ Forb e) := by
    intro e
    by_cases he : e ∈ X
    · obtain ⟨c, hc, hc'⟩ := h2 e he
      exact ⟨c, hc, fun _ => hc'⟩
    · have : φ e ≠ none := fun k => he (mem_filter.2 ⟨mem_univ _, k⟩)
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 this
      exact ⟨c, (h1 e he).trans hc, fun k => absurd k this⟩
  choose φ' hφ' hF using h5
  refine ⟨φ', fun e c hc => ?_, fun e g heg k => ?_, hF, fun c => ?_⟩
  · have : e ∉ X := fun k => by rw [(mem_filter.1 k).2] at hc; simp at hc
    exact Option.some_injective _ ((hφ' e).symm.trans ((h1 e this).trans hc))
  · exact h3 e g _ heg (hφ' e) ((hφ' g).trans (congrArg some k.symm))
  · refine (card_le_card fun e he => ?_).trans (h4 c)
    obtain ⟨-, e1, e2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, e1⟩, (hφ' e).trans (congrArg some e2)⟩

end

end Decomp.Absorb
