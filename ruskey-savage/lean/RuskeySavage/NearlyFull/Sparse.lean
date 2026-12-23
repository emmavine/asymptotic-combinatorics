module

public import RuskeySavage.Tools.DispersionOfProducts
public import RuskeySavage.NearlyFull.Regions

@[expose] public section

/-!
# Few free edges in one direction, step 3: two consequences of the edge isoperimetric inequality

* `sparse`: a small set of vertices of the cube contains few edges.
* `half_small`: in a subcube, a set with few outgoing edges is small or has a small complement.
-/

set_option linter.unusedSectionVars false

namespace Combined.FewHoles

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- If every vertex of `A ⊆ S` has at least `k` neighbours in `S`, then `k |A| ≤ |S| log₂ |S|`. -/
theorem sparse {A S : Finset (V n)} (hA : A ⊆ S) {k : ℕ}
    (h : ∀ v ∈ A, k ≤ (univ.filter fun i : Fin n => fl i v ∈ S).card) :
    (k : ℝ) * A.card ≤ S.card * Real.logb 2 S.card := by
  classical
  refine le_trans ?_ (Proofs.card_adj_inside_le S)
  have h1 : k * A.card ≤ (A.sigma fun v => univ.filter fun i : Fin n => fl i v ∈ S).card := by
    rw [card_sigma, mul_comm]
    exact card_nsmul_le_sum _ _ _ h
  have h2 : (A.sigma fun v => univ.filter fun i : Fin n => fl i v ∈ S).card ≤
      (univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∈ S ∧ (Q n).Adj q.1 q.2).card := by
    refine card_le_card_of_injOn (fun q => (q.1, fl q.2 q.1)) (fun q hq => ?_) ?_
    · obtain ⟨h3, h4⟩ := mem_sigma.1 (mem_coe.1 hq)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, hA h3, (mem_filter.1 h4).2, adj_flip _ _⟩)
    · rintro ⟨v, i⟩ _ ⟨w, j⟩ _ hvw
      obtain ⟨h3, h4⟩ := Prod.mk.inj hvw
      dsimp only at h3 h4
      subst h3
      rw [flip_inj_left h4]
  exact_mod_cast h1.trans h2

lemma fl_mem_region_iff {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) (x v : V n) :
    fl i v ∈ Fink.region J x ↔ v ∈ Fink.region J x := by
  rw [Fink.mem_region, Fink.mem_region]
  refine forall₂_congr fun k hk => ?_
  rw [fl_ne (fun h : k = i => hk (h ▸ hi))]

/-- The edge isoperimetric inequality inside a subcube. -/
theorem region_iso {J : Finset (Fin n)} {x : V n} {S : Finset (V n)} (hS : S ⊆ Fink.region J x) {b : ℕ}
    (hb : ∑ i ∈ J, (S.filter fun y => fl i y ∉ S).card ≤ b) :
    (S.card : ℝ) * (J.card - Real.logb 2 S.card) ≤ b := by
  classical
  have h1 := edgeIso_proved n S
  have h2 : (univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∉ S ∧ (Q n).Adj q.1 q.2).card ≤
      ∑ i : Fin n, (S.filter fun y => fl i y ∉ S).card := by
    rw [← card_sigma]
    refine card_le_card_of_surjOn (fun q => (q.2, fl q.1 q.2)) ?_
    rintro ⟨u, w⟩ hq
    obtain ⟨h3, h4, h5⟩ := (mem_filter.1 (mem_coe.1 hq)).2
    obtain ⟨i, hi⟩ := adj_iff_flip.1 h5
    dsimp only at h3 h4 hi
    subst hi
    exact ⟨⟨i, u⟩, mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨h3, h4⟩⟩), rfl⟩
  have h3 : ∑ i : Fin n, (S.filter fun y => fl i y ∉ S).card ≤ b + (n - J.card) * S.card := by
    rw [← sum_add_sum_compl J]
    refine add_le_add hb ?_
    have h4 : (Jᶜ).card = n - J.card := by rw [card_compl, Fintype.card_fin]
    rw [← h4, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => card_filter_le _ _
  have hJ : J.card ≤ n := by simpa using card_le_univ J
  have h5 : ((univ.filter fun q : V n × V n => q.1 ∈ S ∧ q.2 ∉ S ∧ (Q n).Adj q.1 q.2).card : ℝ) ≤
      b + (n - J.card) * S.card := by
    have := h2.trans h3
    have h6 : ((n - J.card : ℕ) : ℝ) = n - J.card := Nat.cast_sub hJ
    rw [← h6]; exact_mod_cast this
  have h7 : (S.card : ℝ) * (n - Real.logb 2 S.card) ≤ b + (n - J.card) * S.card := by
    refine le_trans ?_ h5
    convert h1
  nlinarith

/-- In a subcube, a set with few outgoing edges is small or has a small complement. -/
theorem half_small {J : Finset (Fin n)} {x : V n} {S : Finset (V n)} (hS : S ⊆ Fink.region J x) {b : ℕ}
    (hb : ∑ i ∈ J, (S.filter fun y => fl i y ∉ S).card ≤ b) :
    S.card ≤ b ∨ (Fink.region J x \ S).card ≤ b := by
  classical
  have key : ∀ U : Finset (V n), U ⊆ Fink.region J x →
      ∑ i ∈ J, (U.filter fun y => fl i y ∉ U).card ≤ b → 2 * U.card ≤ 2 ^ J.card → U.card ≤ b := by
    intro U hU hUb hle
    rcases Nat.eq_zero_or_pos U.card with h0 | h0
    · omega
    have h1 := region_iso hU hUb
    have h2 : Real.logb 2 U.card ≤ J.card - 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast h0), Real.rpow_sub (by norm_num),
        Real.rpow_natCast, Real.rpow_one, le_div_iff₀ (by norm_num), mul_comm]
      exact_mod_cast hle
    have h3 : (0 : ℝ) < U.card := by exact_mod_cast h0
    have h4 : (U.card : ℝ) ≤ b := by nlinarith
    exact_mod_cast h4
  have hcard : S.card + (Fink.region J x \ S).card = 2 ^ J.card := by
    rw [← Fink.card_region J x, add_comm, card_sdiff_add_card_eq_card hS]
  by_cases h : 2 * S.card ≤ 2 ^ J.card
  · exact Or.inl (key S hS hb h)
  · refine Or.inr (key _ sdiff_subset (le_trans (sum_le_sum fun i hi => ?_) hb) (by omega))
    refine card_le_card_of_injOn (fl i) (fun y hy => ?_) (fun a _ c _ h => ?_)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨h1, h3⟩ := mem_sdiff.1 h1
      have h4 : fl i y ∈ S := by
        by_contra h5
        exact h2 (mem_sdiff.2 ⟨(fl_mem_region_iff hi x y).2 h1, h5⟩)
      exact mem_coe.2 (mem_filter.2 ⟨h4, by rwa [fl_fl]⟩)
    · simpa [fl_fl] using congrArg (fl i) h

end Combined.FewHoles
