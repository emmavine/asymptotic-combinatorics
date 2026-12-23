module

public import RuskeySavage.Levels.ContractingLinks

@[expose] public section

/-!
# Contracting links and forbidding links, inside one region

`contract`: from (F1) to (F3) for a forest `P`, contract a set `K` of links (all in different pieces) and forbid a
small set `X` of links. If the positions touched, `Θ`, are locally few, one gets (F1) to (F3) for the new forest
`P' = P ∪ K`, with `(a, B)` replaced by `(a/2, B + 1)` and a loss of `3 m₀` rows in the lists 1 to 3 and of `2 |Θ|`
rows in the lists 4. The correction of the weights is the removal proposition (`ToolRemoval`), applied in each region.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ}

/-- Links of `P` that would join the two ends of a new piece. -/
def Merged (P : Finset (Sym2 (V n))) (K : Finset (Place n × Place n)) (x y : V n) : Prop :=
  ∃ κ ∈ K, (Reach P x κ.1.1 ∧ Reach P κ.2.1 y) ∨ (Reach P x κ.2.1 ∧ Reach P κ.1.1 y)

lemma Merged.symm {P : Finset (Sym2 (V n))} {K : Finset (Place n × Place n)} {x y : V n}
    (h : Merged P K x y) : Merged P K y x := by
  obtain ⟨κ, hκ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨κ, hκ, Or.inr ⟨h2.symm', h1.symm'⟩⟩
  · exact ⟨κ, hκ, Or.inl ⟨h2.symm', h1.symm'⟩⟩

/-- The positions touched: closed under pieces, with the ends of the contracted pieces and of the forbidden
links; at most `m₀` in every ball of radius `r`. -/
structure Touched (P : Finset (Sym2 (V n))) (K : Finset (Place n × Place n)) (X : Finset (Sym2 (Place n)))
    (Θ : Finset (V n)) (r m₀ : ℕ) : Prop where
  ends : ∀ κ ∈ K, κ.1.1 ∈ Θ ∧ κ.2.1 ∈ Θ
  closed : ∀ v ∈ Θ, ∀ w, Reach P v w → deg P w ≤ 1 → w ∈ Θ
  forb : ∀ e ∈ X, ∀ p ∈ e, p.1 ∈ Θ
  loc : ∀ x : V n, (Θ.filter fun v => hammingDist x v ≤ r).card ≤ m₀
  deg_forb : ∀ p, deg X p ≤ m₀

section OneRegion

variable {a B t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {P : Finset (Sym2 (V n))}
  {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool} {A : V n → Finset (V n)}
  {K : Finset (Place n × Place n)} {X : Finset (Sym2 (Place n))} {Θ : Finset (V n)} {r m₀ : ℕ}

/-- A walk along links moves by at most one per step. -/
lemma walk_dist {S : Finset (Place n)} {Y : Sym2 {p // p ∈ S} → ℝ}
    (hY : ∀ p q, Y s(p, q) ≠ 0 → (Q n).Adj p.1.1 q.1.1) {p q : {p // p ∈ S}}
    (w : (edgeGraph (wsupp Y)).Walk p q) : hammingDist p.1.1 q.1.1 ≤ w.length := by
  induction w with
  | nil => simp
  | @cons p s q h w ih =>
    rw [edgeGraph, fromEdgeSet_adj] at h
    have h1 := hY p s (mem_wsupp.1 (mem_coe.1 h.1))
    obtain ⟨i, hi⟩ := adj_iff_flip.1 h1
    have h2 : hammingDist p.1.1 s.1.1 = 1 := by rw [hi]; exact hammingDist_fl i _
    have := hammingDist_triangle p.1.1 s.1.1 q.1.1
    rw [Walk.length_cons]; omega

/-- The signs of the used places of a region add up to zero. -/
lemma sgn_used (hW : Wiring a B t₁ t₄ M o P W Prot priv A) (hK : Links P K)
    (hKW : ∀ κ ∈ K, W s(κ.1, κ.2) ≠ 0) (j : Bool) :
    ∑ p ∈ (used K).filter (fun p => regBit o p.1 = j), sgn p.1 = 0 := by
  have hdis : ∀ κ ∈ K, ∀ κ' ∈ K, κ.1 ≠ κ'.2 := by
    intro κ hκ κ' hκ' h
    have hr : Reach P κ.1.1 κ'.2.1 := by rw [h]; exact Reachable.refl _
    by_cases hne : κ = κ'
    · subst hne; exact (hK.act κ hκ).2.2 hr
    · exact (hK.diff κ hκ κ' hκ' hne).2.1 hr
  have hinj1 : ∀ κ ∈ K, ∀ κ' ∈ K, κ.1 = κ'.1 → κ = κ' := by
    intro κ hκ κ' hκ' h
    by_contra hne
    exact (hK.diff κ hκ κ' hκ' hne).1 (by rw [h]; exact Reachable.refl _)
  have hinj2 : ∀ κ ∈ K, ∀ κ' ∈ K, κ.2 = κ'.2 → κ = κ' := by
    intro κ hκ κ' hκ' h
    by_contra hne
    exact (hK.diff κ hκ κ' hκ' hne).2.2.2 (by rw [h]; exact Reachable.refl _)
  have e1 : (used K).filter (fun p => regBit o p.1 = j) =
      (K.filter fun κ => regBit o κ.1.1 = j).image Prod.fst ∪
        (K.filter fun κ => regBit o κ.1.1 = j).image Prod.snd := by
    ext p
    rw [mem_filter, mem_used, mem_union, mem_image, mem_image]
    constructor
    · rintro ⟨⟨κ, hκ, rfl | rfl⟩, h⟩
      · exact Or.inl ⟨κ, mem_filter.2 ⟨hκ, h⟩, rfl⟩
      · exact Or.inr ⟨κ, mem_filter.2 ⟨hκ, by rw [Wiring.reg_eq hW (hKW κ hκ)]; exact h⟩, rfl⟩
    · rintro (⟨κ, hκ, rfl⟩ | ⟨κ, hκ, rfl⟩)
      · obtain ⟨h1, h2⟩ := mem_filter.1 hκ
        exact ⟨⟨κ, h1, Or.inl rfl⟩, h2⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hκ
        exact ⟨⟨κ, h1, Or.inr rfl⟩, by rw [← Wiring.reg_eq hW (hKW κ h1)]; exact h2⟩
  rw [e1, sum_union, sum_image, sum_image, ← sum_add_distrib]
  · refine sum_eq_zero fun κ hκ => ?_
    have h1 := hKW κ (mem_filter.1 hκ).1
    have h2 : (Q n).Adj κ.1.1 κ.2.1 := (mem_freeE.1 (freeHor_free (hW.link _ _ h1).2.2.1)).1
    rw [sgn_adj h2]; ring
  · exact fun κ hκ κ' hκ' h => hinj2 κ (mem_filter.1 (mem_coe.1 hκ)).1 κ' (mem_filter.1 (mem_coe.1 hκ')).1 h
  · exact fun κ hκ κ' hκ' h => hinj1 κ (mem_filter.1 (mem_coe.1 hκ)).1 κ' (mem_filter.1 (mem_coe.1 hκ')).1 h
  · rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hp
    obtain ⟨κ', hκ', h⟩ := mem_image.1 hp'
    exact hdis κ (mem_filter.1 hκ).1 κ' (mem_filter.1 hκ').1 h.symm

set_option maxHeartbeats 1000000 in
/-- **The removal in both regions**, on the old places. -/
theorem removed_weight (a B C₅ : ℝ) (ha : 0 < a) (hC₅ : 0 ≤ C₅) : ∃ H₀ : ℕ, ∀ m₀ : ℕ, 1 ≤ m₀ →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (t₁ t₄ : ℝ) (M : Finset (Sym2 (V n)))
      (o : Option (Fin n)) (P : Finset (Sym2 (V n))) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n))
      (priv : V n → Bool) (A : V n → Finset (V n)) (K : Finset (Place n × Place n))
      (X : Finset (Sym2 (Place n))) (Θ : Finset (V n)), (∀ v, deg M v ≤ 1) → 1 ≤ t₁ →
      (n : ℝ) ^ (-4 : ℝ) * regSize o ≤ t₄ → Wiring a B t₁ t₄ M o P W Prot priv A → Links P K →
      (∀ κ ∈ K, W s(κ.1, κ.2) ≠ 0) → Touched P K X Θ H₀ m₀ → (X.card : ℝ) ≤ (n : ℝ) ^ C₅ →
      ∃ W₁ : Sym2 (Place n) → ℝ, (∀ e, 0 ≤ W₁ e) ∧
        (∀ p q, W₁ s(p, q) ≠ 0 ↔ W s(p, q) ≠ 0 ∧ ¬ Merged P K p.1 q.1 ∧ s(p, q) ∉ X ∧ p ∉ used K ∧ q ∉ used K) ∧
        (∀ p, Active P p → p ∉ used K → wdeg W₁ p = 1) ∧
        ∀ e, W₁ e ≠ 0 → |W₁ e - W e| ≤ ε n * W e := by
  obtain ⟨H₀, hR⟩ := toolRemoval a (2 * max B 4 + 7) C₅ ha (by linarith [le_max_right B 4]) hC₅
  refine ⟨H₀, fun m₀ hm₀ => ?_⟩
  obtain ⟨ε, hε, n₀, hR⟩ := hR (2 * m₀) (by
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    linarith)
  refine ⟨ε, hε, max 20 n₀, ?_⟩
  intro n hn t₁ t₄ M o P W Prot priv A K X Θ hM ht₁ ht₄ hW hK hKW hΘ hX
  have hn20 : 20 ≤ n := (le_max_left _ _).trans hn
  have hmg : ∀ p q : Place n, Active P p → Merged P K p.1 q.1 → p.1 ∈ Θ := by
    rintro p q hp ⟨κ, hκ, ⟨h1, -⟩ | ⟨h1, -⟩⟩
    · exact hΘ.closed _ (hΘ.ends κ hκ).1 _ h1.symm' hp.deg_le_one
    · exact hΘ.closed _ (hΘ.ends κ hκ).2 _ h1.symm' hp.deg_le_one
  have hadj : ∀ p q : Place n, W s(p, q) ≠ 0 → (Q n).Adj p.1 q.1 := fun p q h =>
    (mem_freeE.1 (freeHor_free (hW.link _ _ h).2.2.1)).1
  -- one region
  have hone : ∀ j : Bool, ∃ Y' : Sym2 {p // p ∈ plR o P j} → ℝ, (∀ e, 0 ≤ Y' e) ∧
      (∀ p q, Y' s(p, q) ≠ 0 ↔ W s(p.1, q.1) ≠ 0 ∧ ¬ Merged P K p.1.1 q.1.1 ∧ s(p.1, q.1) ∉ X ∧
        p.1 ∉ used K ∧ q.1 ∉ used K) ∧
      (∀ p, p.1 ∉ used K → wdeg Y' p = 1) ∧
      ∀ p q, Y' s(p, q) ≠ 0 → |Y' s(p, q) - W s(p.1, q.1)| ≤ ε n * W s(p.1, q.1) := by
    intro j
    let α := {p // p ∈ plR o P j}
    let Y : Sym2 α → ℝ := subW W (plR o P j)
    let Us : Finset α := univ.filter fun p => p.1 ∈ used K
    let E₁ : Finset (Sym2 α) := univ.filter fun e => ∃ p q : α, e = s(p, q) ∧ Merged P K p.1.1 q.1.1
    let E₂ : Finset (Sym2 α) := univ.filter fun e => e.map Subtype.val ∈ X
    have hinj : Function.Injective (Sym2.map (Subtype.val : α → Place n)) :=
      Sym2.map.injective Subtype.val_injective
    have g1 : ∀ x : V n, (univ.filter fun p : α => p.1.1 = x).card ≤ 2 := by
      intro x
      calc (univ.filter fun p : α => p.1.1 = x).card ≤ (univ : Finset Bool).card := by
            refine card_le_card_of_injOn (fun p => p.1.2) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
            intro p hp q hq h
            exact Subtype.ext (Prod.ext ((mem_filter.1 (mem_coe.1 hp)).2.trans
              (mem_filter.1 (mem_coe.1 hq)).2.symm) h)
        _ = 2 := by simp
    have g4 : ∑ p ∈ Us, sgn p.1.1 = 0 := by
      rw [← sgn_used hW hK hKW j]
      refine sum_bij (fun p _ => p.1) (fun p hp => ?_) (fun p _ q _ h => Subtype.ext h) (fun q hq => ?_)
        (fun _ _ => rfl)
      · exact mem_filter.2 ⟨(mem_filter.1 hp).2, (mem_plR.1 p.2).2⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hq
        exact ⟨⟨q, mem_plR.2 ⟨hK.used_active h1, h2⟩⟩, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩
    have g5 : ∀ p : α, (Nat.card {q // (q ∈ Us ∨ ∃ e ∈ E₁, q ∈ e) ∧
        ∃ w : (edgeGraph (wsupp Y)).Walk p q, w.length ≤ H₀} : ℝ) ≤ 2 * m₀ := by
      intro p
      have h6 : Nat.card {q // (q ∈ Us ∨ ∃ e ∈ E₁, q ∈ e) ∧
          ∃ w : (edgeGraph (wsupp Y)).Walk p q, w.length ≤ H₀} ≤ 2 * m₀ := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        calc _ ≤ ((Θ.filter fun v => hammingDist p.1.1 v ≤ H₀) ×ˢ (univ : Finset Bool)).card := by
              refine card_le_card_of_injOn (fun q => q.1) (fun q hq => ?_) fun q _ q' _ h => Subtype.ext h
              obtain ⟨-, h1, w, hw⟩ := mem_filter.1 (mem_coe.1 hq)
              have h2 : hammingDist p.1.1 q.1.1 ≤ H₀ :=
                (walk_dist (fun p q h => hadj _ _ h) w).trans hw
              refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨?_, h2⟩, mem_univ _⟩)
              show q.1.1 ∈ Θ
              rcases h1 with h1 | ⟨e, he, hqe⟩
              · obtain ⟨κ, hκ, h3 | h3⟩ := mem_used.1 (mem_filter.1 h1).2
                · rw [h3]; exact (hΘ.ends κ hκ).1
                · rw [h3]; exact (hΘ.ends κ hκ).2
              · obtain ⟨-, u, v, rfl, huv⟩ := mem_filter.1 he
                rcases Sym2.mem_iff.1 hqe with rfl | rfl
                · exact hmg _ v.1 (mem_plR.1 q.2).1 huv
                · exact hmg _ u.1 (mem_plR.1 q.2).1 huv.symm
          _ ≤ 2 * m₀ := by
              rw [card_product, card_univ, Fintype.card_bool, mul_comm]
              exact Nat.mul_le_mul_left _ (hΘ.loc _)
      exact_mod_cast h6
    have g6 : (E₂.card : ℝ) ≤ (n : ℝ) ^ C₅ := by
      refine le_trans ?_ hX
      exact_mod_cast card_le_card_of_injOn (Sym2.map Subtype.val) (fun e he => (mem_filter.1 (mem_coe.1 he)).2)
        hinj.injOn
    have g7 : ∀ p : α, (deg E₂ p : ℝ) ≤ 2 * m₀ := by
      intro p
      have h1 : deg E₂ p ≤ deg X p.1 := by
        unfold deg
        refine card_le_card_of_injOn (Sym2.map Subtype.val) (fun e he => ?_) hinj.injOn
        obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 he)
        exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 h2).2, Sym2.mem_map.2 ⟨p, h3, rfl⟩⟩)
      have h2 := h1.trans (hΘ.deg_forb p.1)
      have h3 : (deg E₂ p : ℝ) ≤ m₀ := by exact_mod_cast h2
      have h4 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      linarith
    obtain ⟨Y', y1, y2, y3, y4, -⟩ := hR n ((le_max_right _ _).trans hn) α inferInstance inferInstance
      (fun p => p.1.1) (wsupp Y) Y Us E₁ E₂ (fun x => by convert g1 x)
      (fun p q h => hadj p.1 q.1 (show Y s(p, q) ≠ 0 from mem_wsupp.1 h))
      ⟨fun e => hW.nonneg _, fun e he => by by_contra h0; exact he (mem_wsupp.2 h0)⟩
      (fun p => by rw [wdeg_subW]; exact Wiring.deg_region hW p.2) (fun e => hW.max_le _)
      ((hasGap_subW W (plR o P j) _).2 (gap_of_wiring hW hM ht₁ ht₄ hn20 j)) (by convert g4)
      (fun p => by convert g5 p) g6 (fun p => by convert g7 p)
    refine ⟨Y', y1, fun p q => ?_, fun p hp => y3 p fun h => hp (mem_filter.1 h).2, fun p q h => y4 _ h⟩
    rw [y2, mem_union, not_or]
    have m1 : s(p, q) ∈ E₁ ↔ Merged P K p.1.1 q.1.1 := by
      constructor
      · intro h
        obtain ⟨-, u, v, h1, h2⟩ := mem_filter.1 h
        rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h2, h2.symm]
      · exact fun h => mem_filter.2 ⟨mem_univ _, p, q, rfl, h⟩
    have m2 : s(p, q) ∈ E₂ ↔ s(p.1, q.1) ∈ X :=
      ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
    have m3 : (∀ r ∈ s(p, q), r ∉ Us) ↔ p.1 ∉ used K ∧ q.1 ∉ used K := by
      constructor
      · intro h
        exact ⟨fun h' => h p (Sym2.mem_mk_left _ _) (mem_filter.2 ⟨mem_univ _, h'⟩),
          fun h' => h q (Sym2.mem_mk_right _ _) (mem_filter.2 ⟨mem_univ _, h'⟩)⟩
      · rintro ⟨h1, h2⟩ r hr
        rcases Sym2.mem_iff.1 hr with rfl | rfl
        · exact fun h => h1 (mem_filter.1 h).2
        · exact fun h => h2 (mem_filter.1 h).2
    rw [m1, m2, m3]
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, ⟨h2, h3⟩, h4, h5⟩⟩
  choose Y' y1 y2 y3 y4 using hone
  -- the two regions together
  let W₁ : Sym2 (Place n) → ℝ := fun e => extW _ (Y' false) e + extW _ (Y' true) e
  have hin : ∀ j (p q : Place n) (hp : p ∈ plR o P j) (hq : q ∈ plR o P j),
      W₁ s(p, q) = Y' j s(⟨p, hp⟩, ⟨q, hq⟩) := by
    intro j p q hp hq
    have hoff : ∀ j', j' ≠ j → extW _ (Y' j') s(p, q) = 0 := fun j' hj' =>
      extW_off _ fun h => hj' ((mem_plR.1 h.1).2.symm.trans (mem_plR.1 hp).2)
    have hon := extW_mk (Y' j) ⟨p, hp⟩ ⟨q, hq⟩
    simp only [W₁]
    cases j
    · rw [hoff true (by simp), add_zero]; exact hon
    · rw [hoff false (by simp), zero_add]; exact hon
  have hout : ∀ p q : Place n, (¬ ∃ j, p ∈ plR o P j ∧ q ∈ plR o P j) → W₁ s(p, q) = 0 := by
    intro p q h
    simp only [W₁]
    rw [extW_off _ fun h' => h ⟨_, h'⟩, extW_off _ fun h' => h ⟨_, h'⟩, add_zero]
  have hreg : ∀ p q : Place n, W s(p, q) ≠ 0 → p ∈ plR o P (regBit o p.1) ∧ q ∈ plR o P (regBit o p.1) :=
    fun p q h => ⟨mem_plR.2 ⟨(hW.link _ _ h).1, rfl⟩,
      mem_plR.2 ⟨(hW.link _ _ h).2.1, (Wiring.reg_eq hW h).symm⟩⟩
  have hsupp : ∀ p q, W₁ s(p, q) ≠ 0 ↔ W s(p, q) ≠ 0 ∧ ¬ Merged P K p.1 q.1 ∧ s(p, q) ∉ X ∧
      p ∉ used K ∧ q ∉ used K := by
    intro p q
    by_cases h : ∃ j, p ∈ plR o P j ∧ q ∈ plR o P j
    · obtain ⟨j, hp, hq⟩ := h
      rw [hin j p q hp hq]; exact y2 j ⟨p, hp⟩ ⟨q, hq⟩
    · exact ⟨fun h' => absurd (hout p q h) h', fun h' => absurd ⟨_, hreg p q h'.1⟩ h⟩
  refine ⟨W₁, fun e => ?_, hsupp, fun p hp hu => ?_, fun e he => ?_⟩
  · refine add_nonneg (sum_nonneg fun e' _ => ?_) (sum_nonneg fun e' _ => ?_)
    · split_ifs <;> [exact y1 _ _; exact le_rfl]
    · split_ifs <;> [exact y1 _ _; exact le_rfl]
  · have hpj : p ∈ plR o P (regBit o p.1) := mem_plR.2 ⟨hp, rfl⟩
    rw [← y3 (regBit o p.1) ⟨p, hpj⟩ hu]
    unfold wdeg
    rw [← sum_sub (plR o P (regBit o p.1)) (fun q => W₁ s(p, q)) fun q hq => by
      by_contra h0
      exact hq (hreg p q ((hsupp p q).1 h0).1).2]
    exact sum_congr rfl fun q _ => hin _ p q.1 hpj q.2
  · induction e using Sym2.ind with
    | h p q =>
      obtain ⟨hp, hq⟩ := hreg p q ((hsupp p q).1 he).1
      rw [hin _ p q hp hq] at he ⊢
      exact y4 _ ⟨p, hp⟩ ⟨q, hq⟩ he

end OneRegion

end Combined.Lev
