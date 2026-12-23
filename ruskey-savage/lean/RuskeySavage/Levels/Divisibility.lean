module

public import RuskeySavage.Levels.Pieces

@[expose] public section

/-!
# The first contractions (divisibility)

`divide`: at most `4 k` links, in different pieces, whose contraction makes the number of places of each type a
multiple of `2 k`. The links are chosen one by one, away from the pieces already used.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel Filter Topology
open Classical

variable {n : ℕ}

/-- Positions of the ends of the pieces met by `K`. -/
noncomputable def touch (P : Finset (Sym2 (V n))) (K : Finset (Place n × Place n)) : Finset (V n) :=
  univ.filter fun v => deg P v ≤ 1 ∧ ∃ κ ∈ K, Reach P κ.1.1 v ∨ Reach P κ.2.1 v

lemma mem_touch {P : Finset (Sym2 (V n))} {K : Finset (Place n × Place n)} {v : V n} :
    v ∈ touch P K ↔ deg P v ≤ 1 ∧ ∃ κ ∈ K, Reach P κ.1.1 v ∨ Reach P κ.2.1 v := by
  unfold touch; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- A component has at most two ends. -/
lemma card_ends {P : Finset (Sym2 (V n))} (hP : IsLinearForest P) {p : Place n} (hp : Active P p) :
    (univ.filter fun v => deg P v ≤ 1 ∧ Reach P p.1 v).card ≤ 2 := by
  obtain ⟨q, hq, huniq⟩ := existsUnique_mate hP hp
  refine (card_le_card fun v hv => ?_).trans (card_le_two (a := p.1) (b := q.1))
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
  rw [mem_insert, mem_singleton]
  by_cases h : v = p.1
  · exact Or.inl h
  · right
    have h3 : Active P (v, false) := by simpa [Active] using h1
    rw [← huniq (v, false) ⟨hp, h3, fun h' => h (by rw [h']), h2⟩]

lemma card_touch {P : Finset (Sym2 (V n))} {K : Finset (Place n × Place n)} (hP : IsLinearForest P)
    (hK : Links P K) : (touch P K).card ≤ 4 * K.card := by
  have h1 : touch P K ⊆ K.biUnion fun κ => (univ.filter fun v => deg P v ≤ 1 ∧ Reach P κ.1.1 v) ∪
      univ.filter fun v => deg P v ≤ 1 ∧ Reach P κ.2.1 v := by
    intro v hv
    obtain ⟨h1, κ, hκ, h⟩ := mem_touch.1 hv
    refine mem_biUnion.2 ⟨κ, hκ, ?_⟩
    rcases h with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, h⟩)
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 4 fun κ hκ => ?_).trans
    (by rw [smul_eq_mul, mul_comm])))
  have h2 := card_ends hP (hK.act κ hκ).1
  have h3 := card_ends hP (hK.act κ hκ).2.1
  have h4 := card_union_le (univ.filter fun v => deg P v ≤ 1 ∧ Reach P κ.1.1 v)
    (univ.filter fun v => deg P v ≤ 1 ∧ Reach P κ.2.1 v)
  omega

/-- The touched positions satisfy the hypotheses of `contract`. -/
lemma touched_touch {P : Finset (Sym2 (V n))} {K : Finset (Place n × Place n)} (hP : IsLinearForest P)
    (hK : Links P K) {r m₀ : ℕ} (hm : 4 * K.card ≤ m₀) : Touched P K ∅ (touch P K) r m₀ where
  ends κ hκ := by
    obtain ⟨h1, h2, -⟩ := hK.act κ hκ
    exact ⟨mem_touch.2 ⟨h1.deg_le_one, κ, hκ, Or.inl (Reachable.refl _)⟩,
      mem_touch.2 ⟨h2.deg_le_one, κ, hκ, Or.inr (Reachable.refl _)⟩⟩
  closed v hv w hvw hw := by
    obtain ⟨-, κ, hκ, h⟩ := mem_touch.1 hv
    exact mem_touch.2 ⟨hw, κ, hκ, h.imp (fun h => h.trans' hvw) fun h => h.trans' hvw⟩
  forb e he := absurd he (notMem_empty _)
  loc x := (card_le_card (filter_subset _ _)).trans ((card_touch hP hK).trans hm)
  deg_forb p := by simp [deg]

section Grow

variable {a B t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {P : Finset (Sym2 (V n))}
  {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool} {A : V n → Finset (V n)}
  (hW : Wiring a B t₁ t₄ M o P W Prot priv A)
include hW

/-- **One more link**, away from `K`, in the region of `x`. -/
lemma add_link {K : Finset (Place n × Place n)} (hK : Links P K) {m : ℕ} (hm : K.card ≤ m)
    (ht : (4 * m : ℝ) < t₁) (hsm : (8 * m : ℝ) * (n : ℝ) ^ (-a) < 1) (x : V n) :
    ∃ κ, κ ∉ K ∧ Links P (insert κ K) ∧ W s(κ.1, κ.2) ≠ 0 ∧ regBit o κ.1.1 = regBit o x := by
  have hP := hW.forest
  have hc := (card_touch hP hK).trans (Nat.mul_le_mul_left 4 hm)
  -- a protected position that is not touched
  obtain ⟨y, hy, hyt⟩ : ∃ y ∈ A x, y ∉ touch P K := by
    by_contra hno
    push Not at hno
    have h1 : (A x).card ≤ 4 * m := (card_le_card hno).trans hc
    have h2 : ((A x).card : ℝ) ≤ 4 * m := by exact_mod_cast h1
    linarith [hW.A_card x]
  obtain ⟨hyP, i, hyi, hd⟩ := hW.A_sub x y hy
  have hp := hW.prot_active y hyP
  set p : Place n := (y, priv y) with hpd
  -- a neighbour that is not touched
  obtain ⟨q, hq, hqt⟩ : ∃ q, W s(p, q) ≠ 0 ∧ q.1 ∉ touch P K := by
    by_contra hno
    push Not at hno
    have h1 : wdeg W p ≤ 8 * m * (n : ℝ) ^ (-a) := by
      unfold wdeg
      calc ∑ q, W s(p, q) = ∑ q ∈ (touch P K) ×ˢ (univ : Finset Bool), W s(p, q) := by
            symm
            refine sum_subset (subset_univ _) fun q _ hq => ?_
            by_contra h0
            exact hq (mem_product.2 ⟨hno q h0, mem_univ _⟩)
        _ ≤ ∑ _q ∈ (touch P K) ×ˢ (univ : Finset Bool), (n : ℝ) ^ (-a) := sum_le_sum fun q _ => hW.max_le _
        _ = ((touch P K).card * 2 : ℕ) * (n : ℝ) ^ (-a) := by
            rw [sum_const, card_product, card_univ, Fintype.card_bool, nsmul_eq_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            have : (touch P K).card * 2 ≤ 8 * m := by omega
            exact_mod_cast this
    rw [hW.deg_one p hp] at h1
    linarith
  have hl := hW.link _ _ hq
  have hadj : (Q n).Adj p.1 q.1 := (mem_freeE.1 (freeHor_free hl.2.2.1)).1
  have hnr : ¬ Reach P p.1 q.1 := fun h => hl.2.2.2 ⟨hl.1, hl.2.1, fun h' => hadj.ne (by rw [h']), h⟩
  -- the new pieces are not touched
  have hnew : ∀ r : Place n, Active P r → r.1 ∉ touch P K → ∀ κ ∈ K, ¬ Reach P r.1 κ.1.1 ∧ ¬ Reach P r.1 κ.2.1 :=
    fun r hr hrt κ hκ => ⟨fun h => hrt (mem_touch.2 ⟨hr.deg_le_one, κ, hκ, Or.inl h.symm'⟩),
      fun h => hrt (mem_touch.2 ⟨hr.deg_le_one, κ, hκ, Or.inr h.symm'⟩)⟩
  have h1 := hnew p hp hyt
  have h2 := hnew q hl.2.1 hqt
  refine ⟨(p, q), fun h => (h1 _ h).1 (Reachable.refl _), ⟨fun κ hκ => ?_, fun κ hκ κ' hκ' hne => ?_⟩, hq, ?_⟩
  · rcases mem_insert.1 hκ with rfl | hκ
    · exact ⟨hp, hl.2.1, hnr⟩
    · exact hK.act κ hκ
  · rcases mem_insert.1 hκ with rfl | hκ <;> rcases mem_insert.1 hκ' with rfl | hκ'
    · exact absurd rfl hne
    · exact ⟨(h1 _ hκ').1, (h1 _ hκ').2, (h2 _ hκ').1, (h2 _ hκ').2⟩
    · exact ⟨fun h => (h1 _ hκ).1 h.symm', fun h => (h2 _ hκ).1 h.symm', fun h => (h1 _ hκ).2 h.symm',
        fun h => (h2 _ hκ).2 h.symm'⟩
    · exact hK.diff κ hκ κ' hκ' hne
  · show regBit o y = regBit o x
    rw [hyi]; exact regBit_fl hd.1 x

/-- `c` more links in the region of `x`. -/
lemma add_links (x : V n) {m : ℕ} (ht : (4 * m : ℝ) < t₁) (hsm : (8 * m : ℝ) * (n : ℝ) ^ (-a) < 1) :
    ∀ (c : ℕ) (K : Finset (Place n × Place n)), Links P K → (∀ κ ∈ K, W s(κ.1, κ.2) ≠ 0) → K.card + c ≤ m →
      ∃ K', K ⊆ K' ∧ Links P K' ∧ (∀ κ ∈ K', W s(κ.1, κ.2) ≠ 0) ∧ K'.card = K.card + c ∧
        ∀ κ ∈ K' \ K, regBit o κ.1.1 = regBit o x := by
  intro c
  induction c with
  | zero => exact fun K h1 h2 _ => ⟨K, Subset.refl _, h1, h2, rfl, fun κ hκ => by simp at hκ⟩
  | succ c ih =>
    intro K h1 h2 h3
    obtain ⟨κ, g1, g2, g3, g4⟩ := add_link hW h1 (m := m) (by omega) ht hsm x
    obtain ⟨K', j1, j2, j3, j4, j5⟩ := ih (insert κ K) g2 (fun κ' hκ' => by
      rcases mem_insert.1 hκ' with rfl | h
      exacts [g3, h2 _ h]) (by rw [card_insert_of_notMem g1]; omega)
    refine ⟨K', (subset_insert _ _).trans j1, j2, j3, by rw [j4, card_insert_of_notMem g1]; omega,
      fun κ' hκ' => ?_⟩
    obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 hκ'
    by_cases h : κ' = κ
    · rw [h]; exact g4
    · exact j5 κ' (Finset.mem_sdiff.2 ⟨h4, fun h' => by
        rcases mem_insert.1 h' with h6 | h6
        exacts [h h6, h5 h6]⟩)

/-- Each contracted link uses one place of each parity of its region. -/
lemma card_used_type {K : Finset (Place n × Place n)} (hK : Links P K) (hKW : ∀ κ ∈ K, W s(κ.1, κ.2) ≠ 0)
    (j e : Bool) : ((used K).filter fun p => ptype o p = (j, e)).card =
      (K.filter fun κ => regBit o κ.1.1 = j).card := by
  have hty : ∀ κ ∈ K, ptype o κ.2 = ((ptype o κ.1).1, !(ptype o κ.1).2) := fun κ hκ =>
    Wiring.ptype_eq hW (hKW κ hκ)
  symm
  refine card_bij (fun κ _ => if (ptype o κ.1).2 = e then κ.1 else κ.2) (fun κ hκ => ?_)
    (fun κ hκ κ' hκ' h => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hκ
    have h2' : (ptype o κ.1).1 = j := h2
    split_ifs with h
    · exact mem_filter.2 ⟨mem_used.2 ⟨κ, h1, Or.inl rfl⟩, Prod.ext h2' h⟩
    · refine mem_filter.2 ⟨mem_used.2 ⟨κ, h1, Or.inr rfl⟩, ?_⟩
      rw [hty κ h1]
      exact Prod.ext h2' (by revert h; simp only; cases (ptype o κ.1).2 <;> cases e <;> simp)
  · have h1 := (mem_filter.1 hκ).1
    have h2 := (mem_filter.1 hκ').1
    by_contra hne
    obtain ⟨d1, d2, d3, d4⟩ := hK.diff κ h1 κ' h2 hne
    split_ifs at h
    · exact d1 (by rw [h]; exact Reachable.refl _)
    · exact d2 (by rw [h]; exact Reachable.refl _)
    · exact d3 (by rw [h]; exact Reachable.refl _)
    · exact d4 (by rw [h]; exact Reachable.refl _)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨κ, hκ, rfl | rfl⟩ := mem_used.1 h1
    · exact ⟨κ, mem_filter.2 ⟨hκ, congrArg Prod.fst h2⟩, if_pos (congrArg Prod.snd h2)⟩
    · have h3 := hty κ hκ
      rw [h2] at h3
      refine ⟨κ, mem_filter.2 ⟨hκ, (congrArg Prod.fst h3).symm⟩, if_neg fun h => ?_⟩
      have h4 := congrArg Prod.snd h3
      simp only [h] at h4
      cases e <;> simp at h4

/-- **Divisibility.** -/
theorem divide {k : ℕ} (hk : 1 ≤ k) (ht : (16 * k : ℝ) < t₁) (hsm : (32 * k : ℝ) * (n : ℝ) ^ (-a) < 1) :
    ∃ K : Finset (Place n × Place n), Links P K ∧ (∀ κ ∈ K, W s(κ.1, κ.2) ≠ 0) ∧ K.card ≤ 4 * k ∧
      ∀ t, 2 * k ∣ (univ.filter fun p : Place n => Active (newP P K) p ∧ ptype o p = t).card := by
  let N : Bool × Bool → ℕ := fun t => (univ.filter fun p : Place n => Active P p ∧ ptype o p = t).card
  let c : Bool → ℕ := fun j => N (j, true) % (2 * k)
  have hck : ∀ j, c j < 2 * k := fun j => Nat.mod_lt _ (by omega)
  have hNN : ∀ j e, N (j, e) = N (j, true) := by
    intro j e; cases e
    · exact (Wiring.balance hW j).symm
    · rfl
  -- links in one region
  have hreg : ∀ (j : Bool) (K : Finset (Place n × Place n)), Links P K → (∀ κ ∈ K, W s(κ.1, κ.2) ≠ 0) →
      K.card ≤ 2 * k → ∃ K', K ⊆ K' ∧ Links P K' ∧ (∀ κ ∈ K', W s(κ.1, κ.2) ≠ 0) ∧ K'.card = K.card + c j ∧
        ∀ κ ∈ K' \ K, regBit o κ.1.1 = j := by
    intro j K h1 h2 h3
    by_cases h0 : c j = 0
    · exact ⟨K, Subset.refl _, h1, h2, by rw [h0, Nat.add_zero], fun κ hκ => by simp at hκ⟩
    · -- the region is not empty
      have h4 : N (j, true) ≠ 0 := fun h => h0 (by show N (j, true) % (2 * k) = 0; rw [h]; simp)
      obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero h4)
      have h5 : regBit o p.1 = j := congrArg Prod.fst (mem_filter.1 hp).2.2
      have h6 := add_links hW p.1 (m := 4 * k) (by push_cast; linarith) (by push_cast; linarith) (c j) K h1 h2
        (by have := hck j; omega)
      rwa [h5] at h6
  obtain ⟨K₀, -, a2, a3, a4, a5⟩ := hreg false ∅ ⟨fun κ h => absurd h (notMem_empty _),
    fun κ h => absurd h (notMem_empty _)⟩ (fun κ h => absurd h (notMem_empty _)) (by simp)
  rw [card_empty, zero_add] at a4
  obtain ⟨K, b1, b2, b3, b4, b5⟩ := hreg true K₀ a2 a3 (by rw [a4]; exact (hck false).le)
  refine ⟨K, b2, b3, by have := hck false; have := hck true; omega, fun t => ?_⟩
  -- number of links in each region
  have hcnt : ∀ j, (K.filter fun κ => regBit o κ.1.1 = j).card = c j := by
    have e1 : (K.filter fun κ => regBit o κ.1.1 = false) = K₀ := by
      ext κ
      rw [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h3
        rw [b5 κ (Finset.mem_sdiff.2 ⟨h1, h3⟩)] at h2; exact absurd h2 (by simp)
      · exact fun h => ⟨b1 h, a5 κ (by simpa using h)⟩
    have e2 : (K.filter fun κ => regBit o κ.1.1 = true) = K \ K₀ := by
      ext κ
      rw [mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun h3 => ?_⟩
        rw [a5 κ (by simpa using h3)] at h2; exact absurd h2 (by simp)
      · exact fun h => ⟨h.1, b5 κ (Finset.mem_sdiff.2 h)⟩
    intro j
    cases j
    · rw [e1, a4]
    · rw [e2, card_sdiff_of_subset b1, b4]; omega
  obtain ⟨j, e⟩ := t
  have h1 := b2.card_new hW.forest fun v => ptype o (v, false) = (j, e)
  have h2 := card_used_type hW b2 b3 j e
  rw [hcnt j] at h2
  have h3 : ((used K).filter fun p => ptype o (p.1, false) = (j, e)).card = c j := h2
  rw [h3] at h1
  have h4 : (univ.filter fun p : Place n => Active (newP P K) p ∧ ptype o p = (j, e)).card + c j = N (j, e) := h1
  rw [hNN] at h4
  have h5 := Nat.div_add_mod (N (j, true)) (2 * k)
  exact ⟨N (j, true) / (2 * k), by
    have : c j = N (j, true) % (2 * k) := rfl
    omega⟩

end Grow

end Combined.Lev
