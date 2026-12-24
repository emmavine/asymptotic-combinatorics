module

public import OneFactorizations.Steps

@[expose] public section

/-!
# Injective copies of a fixed graph: a random set of colours versus a random regular graph
-/

namespace OneFactorizations.Sequential

open Finset Filter Equiv OneFactorizations
open scoped Classical

noncomputable section

variable {N v d j : ℕ}

/-- The number of injective copies of `F` in `G`. -/
def inj (F : SimpleGraph (Fin v)) (G : SimpleGraph (Fin N)) : ℝ :=
  ((univ.filter fun φ : Fin v ↪ Fin N => F.map φ ≤ G).card : ℝ)

/-- The colour of a pair in a factorization. -/
def colOf [NeZero d] (T : Fin d → Perm (Fin N)) (z : Sym2 (Fin N)) : Fin d :=
  if h : ∃ i, ∀ x ∈ z, T i x ∈ z ∧ T i x ≠ x then h.choose else 0

lemma exists_colour {T : Fin (N - 1) → Perm (Fin N)} (hT : IsPartial T) {x y : Fin N}
    (hxy : x ≠ y) : ∃ i, T i x = y := by
  have hinj : Function.Injective fun i => T i x := by
    intro a b h
    by_contra hab
    exact hT.2 hab x h
  have himg : univ.image (fun i => T i x) = univ.erase x := by
    refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hw
      exact mem_erase.2 ⟨(hT.1 i).1 x, mem_univ _⟩
    · rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ _)]
      simp
  have : y ∈ univ.image (fun i => T i x) := himg ▸ mem_erase.2 ⟨hxy.symm, mem_univ _⟩
  obtain ⟨i, -, h⟩ := mem_image.1 this
  exact ⟨i, h⟩

lemma colOf_iff [NeZero d] {T : Fin d → Perm (Fin N)} (hT : IsPartial T)
    (hex : ∀ x y : Fin N, x ≠ y → ∃ i, T i x = y) {x y : Fin N} (hxy : x ≠ y) (i : Fin d) :
    colOf T s(x, y) = i ↔ T i x = y := by
  have hP : ∀ k, (∀ z ∈ s(x, y), T k z ∈ s(x, y) ∧ T k z ≠ z) ↔ T k x = y := by
    intro k
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := h x (Sym2.mem_mk_left _ _)
      rcases Sym2.mem_iff.1 h1 with h3 | h3
      · exact absurd h3 h2
      · exact h3
    · intro h z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · rw [h]; exact ⟨Sym2.mem_mk_right _ _, hxy.symm⟩
      · have : T k z = x := by rw [← h]; exact (hT.1 k).2 x
        rw [this]; exact ⟨Sym2.mem_mk_left _ _, hxy⟩
  have hE : ∃ k, ∀ z ∈ s(x, y), T k z ∈ s(x, y) ∧ T k z ≠ z := by
    obtain ⟨k, hk⟩ := hex x y hxy
    exact ⟨k, (hP k).2 hk⟩
  unfold colOf
  rw [dif_pos hE]
  have h0 := (hP _).1 hE.choose_spec
  constructor
  · rintro rfl; exact h0
  · intro h
    by_contra hne
    exact hT.2 hne x (h0.trans h.symm)

/-- The data of a factorization. -/
structure Fac (N d : ℕ) where
  T : Fin d → Perm (Fin N)
  partl : IsPartial T
  total : ∀ x y : Fin N, x ≠ y → ∃ i, T i x = y

variable [NeZero d] (Φ : Fac N d) (F : SimpleGraph (Fin v))

lemma Fac.col_iff {x y : Fin N} (hxy : x ≠ y) (i : Fin d) :
    colOf Φ.T s(x, y) = i ↔ Φ.T i x = y := colOf_iff Φ.partl Φ.total hxy i

lemma Fac.apply_col {x y : Fin N} (hxy : x ≠ y) : Φ.T (colOf Φ.T s(x, y)) x = y :=
  (Φ.col_iff hxy _).1 rfl

/-- The colour of the image of an edge of `F`. -/
def ecol (φ : Fin v ↪ Fin N) (e : Sym2 (Fin v)) : Fin d := colOf Φ.T (e.map φ)

/-- The colours used by the copy `φ`. -/
def used (φ : Fin v ↪ Fin N) : Finset (Fin d) := F.edgeFinset.image (ecol Φ φ)

lemma map_le_iff (φ : Fin v ↪ Fin N) (S : Finset (Fin d)) :
    F.map φ ≤ colourGraphOn Φ.T S ↔ used Φ F φ ⊆ S := by
  rw [SimpleGraph.map_le_iff_le_comap]
  unfold used
  rw [image_subset_iff]
  have key : ∀ a b, F.Adj a b →
      ((colourGraphOn Φ.T S).Adj (φ a) (φ b) ↔ ecol Φ φ s(a, b) ∈ S) := by
    intro a b h
    have hne : φ a ≠ φ b := φ.injective.ne h.ne
    rw [colourGraphOn_adj Φ.partl]
    unfold ecol
    rw [Sym2.map_mk]
    constructor
    · rintro ⟨i, hi, hT⟩
      rwa [(Φ.col_iff hne i).2 hT]
    · intro h'
      exact ⟨_, h', Φ.apply_col hne⟩
  constructor
  · intro h e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact (key a b he).1 (h he)
  · intro h a b hab
    exact (key a b hab).2 (h _ (SimpleGraph.mem_edgeFinset.2 hab))

/-- Two adjacent edges have different colours. -/
lemma ecol_adj_ne (φ : Fin v ↪ Fin N) {a b c : Fin v} (hab : F.Adj a b) (hbc : F.Adj b c)
    (hac : a ≠ c) : ecol Φ φ s(a, b) ≠ ecol Φ φ s(b, c) := by
  intro h
  unfold ecol at h
  simp only [Sym2.map_mk] at h
  have h1 := Φ.apply_col (φ.injective.ne hab.ne.symm)
  have h2 := Φ.apply_col (φ.injective.ne hbc.ne)
  rw [Sym2.eq_swap, h] at h1
  exact hac (φ.injective (h1.symm.trans h2))

/-! ## The probability that given colours are chosen -/

def Del (d j i : ℕ) : ℝ := (j.descFactorial i : ℝ) / d.descFactorial i

lemma card_supersets (U : Finset (Fin d)) (hj : j ≤ d) :
    ((((powersetCard j (univ : Finset (Fin d))).filter fun S => U ⊆ S).card : ℝ)) /
      (powersetCard j (univ : Finset (Fin d))).card = Del d j U.card := by
  have hU : U.card ≤ d := by simpa using card_le_univ U
  have hd : (d.descFactorial U.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.2 (by omega))
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hC : (d.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  unfold Del
  rw [div_eq_div_iff hC hd]
  by_cases h : U.card ≤ j
  swap
  · have h1 : (powersetCard j (univ : Finset (Fin d))).filter (fun S => U ⊆ S) = ∅ := by
      refine filter_eq_empty_iff.2 fun S hS hUS => h ?_
      rw [← (mem_powersetCard.1 hS).2]
      exact card_le_card hUS
    rw [h1, Nat.descFactorial_eq_zero_iff_lt.2 (show j < U.card by omega)]
    simp
  have e : ((powersetCard j (univ : Finset (Fin d))).filter fun S => U ⊆ S).card
      = (d - U.card).choose (j - U.card) := by
    have hc : (univ \ U).card = d - U.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [← hc, ← card_powersetCard]
    refine card_nbij' (fun S => S \ U) (fun S => S ∪ U) (fun S hS => ?_) (fun S hS => ?_)
      (fun S hS => ?_) (fun S hS => ?_)
    · rw [mem_coe, mem_filter, mem_powersetCard] at hS
      rw [mem_coe, mem_powersetCard]
      refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
      rw [card_sdiff_of_subset hS.2, hS.1.2]
    · rw [mem_coe, mem_powersetCard] at hS
      rw [mem_coe, mem_filter, mem_powersetCard]
      have hdis : Disjoint S U := disjoint_of_subset_left hS.1 sdiff_disjoint
      refine ⟨⟨subset_univ _, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint hdis, hS.2]; omega
    · rw [mem_coe, mem_filter] at hS
      exact sdiff_union_of_subset hS.2
    · rw [mem_coe, mem_powersetCard] at hS
      have hdis : Disjoint S U := disjoint_of_subset_left hS.1 sdiff_disjoint
      exact union_sdiff_cancel_right hdis
  rw [e]
  have h1 := Nat.choose_mul (n := d) h
  have h2 : (d - U.card).choose (j - U.card) * d.descFactorial U.card
      = j.descFactorial U.card * d.choose j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc (d - U.card).choose (j - U.card) * (U.card.factorial * d.choose U.card)
        = U.card.factorial * (d.choose U.card * (d - U.card).choose (j - U.card)) := by ring
      _ = U.card.factorial * j.choose U.card * d.choose j := by rw [← h1]; ring
  exact_mod_cast h2

lemma avgSub_inj (hj : j ≤ d) :
    avgSub j Φ.T (inj F) = ∑ φ : Fin v ↪ Fin N, Del d j (used Φ F φ).card := by
  have h1 : ∀ S : Finset (Fin d), inj F (colourGraphOn Φ.T S)
      = ∑ φ : Fin v ↪ Fin N, if used Φ F φ ⊆ S then (1 : ℝ) else 0 := by
    intro S
    unfold inj
    rw [sum_boole]
    congr 2
    ext φ
    simp only [mem_filter, mem_univ, true_and, map_le_iff]
  unfold avgSub
  simp only [h1]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun φ _ => ?_
  rw [sum_boole, card_supersets _ hj]

lemma Emu_inj {N : ℕ} (j : ℕ) : Emu N j (inj F) =
    ∑ φ : Fin v ↪ Fin N, Emu N j (fun G => if F.map φ ≤ G then 1 else 0) := by
  unfold Emu
  rw [← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  unfold inj
  rw [sum_boole]

/-! ## Pairs of edges of the same colour -/

/-- Ordered pairs of edges without a common vertex. -/
def Dpairs : Finset (Sym2 (Fin v) × Sym2 (Fin v)) :=
  F.edgeFinset.offDiag.filter fun q => ¬ ∃ x, x ∈ q.1 ∧ x ∈ q.2

lemma card_adj_pairs :
    (F.edgeFinset.offDiag.filter fun q => ∃ x, x ∈ q.1 ∧ x ∈ q.2).card
      = ∑ x, (F.incidenceFinset x).offDiag.card := by
  have e : (F.edgeFinset.offDiag.filter fun q => ∃ x, x ∈ q.1 ∧ x ∈ q.2)
      = univ.biUnion fun x => (F.incidenceFinset x).offDiag := by
    ext q
    simp only [mem_filter, mem_offDiag, mem_biUnion, mem_univ, true_and,
      SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq,
      SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, x, h4, h5⟩
      exact ⟨x, ⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
    · rintro ⟨x, ⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
      exact ⟨⟨h1, h2, h3⟩, x, h4, h5⟩
  rw [e, card_biUnion]
  intro x _ y _ hxy
  rw [Function.onFun, Finset.disjoint_left]
  intro q hx hy
  simp only [mem_offDiag, SimpleGraph.mem_incidenceFinset] at hx hy
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, h3⟩ := hx
  obtain ⟨⟨-, h4⟩, ⟨-, h5⟩, -⟩ := hy
  exact h3 (((Sym2.mem_and_mem_iff hxy).1 ⟨h1, h4⟩).trans
    ((Sym2.mem_and_mem_iff hxy).1 ⟨h2, h5⟩).symm)

lemma card_Dpairs : ((Dpairs F).card : ℝ) + 2 * ∑ x, ((F.degree x).choose 2 : ℝ)
    = F.edgeFinset.card * ((F.edgeFinset.card : ℝ) - 1) := by
  have h := card_filter_add_card_filter_not (s := F.edgeFinset.offDiag)
    (fun q => ∃ x, x ∈ q.1 ∧ x ∈ q.2)
  rw [card_adj_pairs, offDiag_card] at h
  have h2 : ∀ x, ((F.incidenceFinset x).offDiag.card : ℝ) = 2 * ((F.degree x).choose 2 : ℝ) := by
    intro x
    rw [offDiag_card, SimpleGraph.card_incidenceFinset_eq_degree, Nat.cast_choose_two,
      Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  have h3 := congrArg (fun k : ℕ => (k : ℝ)) h
  simp only [Nat.cast_add, Nat.cast_sum, h2, ← mul_sum] at h3
  rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul] at h3
  unfold Dpairs
  linear_combination h3

/-- For two edges without common vertex, a proportion `1/(N-3)` of the copies gives them the same
colour. -/
lemma card_same {a b c e : Fin v} (hab : a ≠ b) (hce : c ≠ e) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) :
    (univ.filter fun φ : Fin v ↪ Fin N => ecol Φ φ s(a, b) = ecol Φ φ s(c, e)).card * (N - 3)
      = Fintype.card (Fin v ↪ Fin N) := by
  set G := univ.filter fun φ : Fin v ↪ Fin N => ecol Φ φ s(a, b) = ecol Φ φ s(c, e) with hG
  set W : (Fin v ↪ Fin N) → Finset (Fin N) := fun φ => univ \ {φ a, φ b, φ c} with hW
  have hWcard : ∀ φ, (W φ).card = N - 3 := by
    intro φ
    rw [hW]
    simp only
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    congr 1
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using φ.injective.ne hbc
    · simp [φ.injective.ne hab, φ.injective.ne hac]
  have key : (G.sigma W).card = (univ : Finset (Fin v ↪ Fin N)).card := by
    have hne : ∀ φ : Fin v ↪ Fin N, φ a ≠ φ b := fun φ => φ.injective.ne hab
    set y : (Fin v ↪ Fin N) → Fin N := fun φ => Φ.T (ecol Φ φ s(a, b)) (φ c) with hy
    have hya : ∀ φ : Fin v ↪ Fin N, y φ ≠ φ a ∧ y φ ≠ φ b ∧ y φ ≠ φ c := by
      intro φ
      have hi : Φ.T (ecol Φ φ s(a, b)) (φ a) = φ b := Φ.apply_col (hne φ)
      have hi' : Φ.T (ecol Φ φ s(a, b)) (φ b) = φ a := by rw [← hi]; exact (Φ.partl.1 _).2 _
      refine ⟨fun h => ?_, fun h => ?_, (Φ.partl.1 _).1 _⟩
      · exact φ.injective.ne hbc ((Φ.T (ecol Φ φ s(a, b))).injective (hi'.trans h.symm))
      · exact φ.injective.ne hac ((Φ.T (ecol Φ φ s(a, b))).injective (hi.trans h.symm))
    have hfix : ∀ (φ : Fin v ↪ Fin N) (p q : Fin N), φ a ≠ p → φ a ≠ q → φ b ≠ p → φ b ≠ q →
        φ c ≠ p → φ c ≠ q →
        (φ.trans (swap p q).toEmbedding) a = φ a ∧ (φ.trans (swap p q).toEmbedding) b = φ b ∧
          (φ.trans (swap p q).toEmbedding) c = φ c := by
      intro φ p q h1 h2 h3 h4 h5 h6
      exact ⟨swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h3 h4,
        swap_apply_of_ne_of_ne h5 h6⟩
    have hgood : ∀ φ ∈ G, φ e = y φ := by
      intro φ hφ
      rw [hG, mem_filter] at hφ
      simp only [hy]
      rw [hφ.2]
      exact (Φ.apply_col (φ.injective.ne hce)).symm
    have hW' : ∀ (φ : Fin v ↪ Fin N) w, w ∈ W φ → φ a ≠ w ∧ φ b ≠ w ∧ φ c ≠ w := by
      intro φ w hw
      simp only [hW, Finset.mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hw
      exact ⟨Ne.symm hw.1, Ne.symm hw.2.1, Ne.symm hw.2.2⟩
    refine card_bij (fun q _ => q.1.trans (swap (q.1 e) q.2).toEmbedding)
      (fun _ _ => mem_univ _) ?_ ?_
    · rintro ⟨φ, w⟩ h1 ⟨φ', w'⟩ h2 h
      rw [mem_sigma] at h1 h2
      dsimp only at h
      have hw : w = w' := by
        have := DFunLike.congr_fun h e
        simpa using this
      subst hw
      have fix : ∀ ψ ∈ G, w ∈ W ψ →
          (ψ.trans (swap (ψ e) w).toEmbedding) a = ψ a ∧
          (ψ.trans (swap (ψ e) w).toEmbedding) b = ψ b ∧
          (ψ.trans (swap (ψ e) w).toEmbedding) c = ψ c := by
        intro ψ _ hψw
        obtain ⟨k1, k2, k3⟩ := hW' ψ w hψw
        exact hfix ψ _ _ (ψ.injective.ne hae) k1 (ψ.injective.ne hbe) k2 (ψ.injective.ne hce) k3
      have f1 := fix φ h1.1 h1.2
      have f2 := fix φ' h2.1 h2.2
      have e1 : φ a = φ' a := by rw [← f1.1, h, f2.1]
      have e2 : φ b = φ' b := by rw [← f1.2.1, h, f2.2.1]
      have e3 : φ c = φ' c := by rw [← f1.2.2, h, f2.2.2]
      have e4 : φ e = φ' e := by
        rw [hgood φ h1.1, hgood φ' h2.1]
        simp only [hy, ecol, Sym2.map_mk, e1, e2, e3]
      have : φ = φ' := by
        ext x
        have := DFunLike.congr_fun h x
        simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, e4] at this
        exact congrArg Fin.val ((swap (φ' e) w).injective this)
      subst this; rfl
    · intro ψ _
      obtain ⟨k1, k2, k3⟩ := hya ψ
      set φ := ψ.trans (swap (y ψ) (ψ e)).toEmbedding with hφ
      have f := hfix ψ (y ψ) (ψ e) k1.symm (ψ.injective.ne hae) k2.symm (ψ.injective.ne hbe)
        k3.symm (ψ.injective.ne hce)
      rw [← hφ] at f
      have hφe : φ e = y ψ := by simp [hφ]
      have hy' : y φ = y ψ := by simp only [hy, ecol, Sym2.map_mk, f.1, f.2.1, f.2.2]
      have hφG : φ ∈ G := by
        rw [hG, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have h1 : Φ.T (ecol Φ φ s(a, b)) (φ c) = φ e := by
          rw [hφe]; exact hy'
        exact ((Φ.col_iff (φ.injective.ne hce) _).2 h1).symm
      have hw : ψ e ∈ W φ := by
        simp only [hW, Finset.mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or,
          f.1, f.2.1, f.2.2]
        exact ⟨ψ.injective.ne hae.symm, ψ.injective.ne hbe.symm, ψ.injective.ne hce.symm⟩
      refine ⟨⟨φ, ψ e⟩, mem_sigma.2 ⟨hφG, hw⟩, ?_⟩
      ext x
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, hφe]
      simp only [hφ, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
      rw [swap_apply_self]
  rw [card_sigma, sum_congr rfl fun φ _ => hWcard φ, sum_const, smul_eq_mul, card_univ] at key
  exact key

lemma card_same_pair {q : Sym2 (Fin v) × Sym2 (Fin v)} (hq : q ∈ Dpairs F) :
    (univ.filter fun φ : Fin v ↪ Fin N => ecol Φ φ q.1 = ecol Φ φ q.2).card * (N - 3)
      = Fintype.card (Fin v ↪ Fin N) := by
  obtain ⟨e1, e2⟩ := q
  simp only [Dpairs, mem_filter, mem_offDiag, SimpleGraph.mem_edgeFinset] at hq
  obtain ⟨⟨h1, h2, -⟩, h3⟩ := hq
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c e =>
      rw [SimpleGraph.mem_edgeSet] at h1 h2
      push Not at h3
      have ha := h3 a (Sym2.mem_mk_left _ _)
      have hb := h3 b (Sym2.mem_mk_right _ _)
      rw [Sym2.mem_iff, not_or] at ha hb
      exact card_same Φ h1.ne h2.ne ha.1 ha.2 hb.1 hb.2

/-- Number of ordered pairs of disjoint edges with equal colour. -/
def msame (φ : Fin v ↪ Fin N) : ℕ :=
  ((Dpairs F).filter fun q => ecol Φ φ q.1 = ecol Φ φ q.2).card

lemma sum_msame (hN : 4 ≤ N) : ∑ φ : Fin v ↪ Fin N, (msame Φ F φ : ℝ)
    = (Dpairs F).card * (Fintype.card (Fin v ↪ Fin N) : ℝ) / ((N : ℝ) - 3) := by
  have h3 : (0 : ℝ) < (N : ℝ) - 3 := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [eq_div_iff h3.ne']
  have e : ∑ φ : Fin v ↪ Fin N, (msame Φ F φ : ℝ) = ∑ q ∈ Dpairs F,
      ((univ.filter fun φ : Fin v ↪ Fin N => ecol Φ φ q.1 = ecol Φ φ q.2).card : ℝ) := by
    unfold msame
    simp only [← sum_boole]
    rw [sum_comm]
  rw [e, sum_mul]
  have : ∀ q ∈ Dpairs F,
      ((univ.filter fun φ : Fin v ↪ Fin N => ecol Φ φ q.1 = ecol Φ φ q.2).card : ℝ) * ((N : ℝ) - 3)
        = (Fintype.card (Fin v ↪ Fin N) : ℝ) := by
    intro q hq
    have h := congrArg (fun k : ℕ => (k : ℝ)) (card_same_pair Φ F hq)
    simpa [Nat.cast_sub (by omega : 3 ≤ N)] using h
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]

lemma msame_of_injOn {φ : Fin v ↪ Fin N} (h : (used Φ F φ).card = F.edgeFinset.card) :
    msame Φ F φ = 0 := by
  rw [msame, card_eq_zero, filter_eq_empty_iff]
  intro q hq h'
  simp only [Dpairs, mem_filter, mem_offDiag] at hq
  exact hq.1.2.2 (card_image_iff.1 h hq.1.1 hq.1.2.1 h')

lemma msame_of_one {φ : Fin v ↪ Fin N} (h : (used Φ F φ).card + 1 = F.edgeFinset.card) :
    msame Φ F φ = 2 := by
  set f := ecol Φ φ with hf
  have hni : ¬ Set.InjOn f F.edgeFinset := by
    intro hi
    have := card_image_of_injOn hi
    unfold used at h
    rw [← hf] at h
    omega
  obtain ⟨x, hx, y, hy, hxy, hne⟩ : ∃ x ∈ F.edgeFinset, ∃ y ∈ F.edgeFinset,
      f x = f y ∧ x ≠ y := by
    simp only [Set.InjOn, not_forall] at hni
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hni
    exact ⟨x, hx, y, hy, h1, h2⟩
  have hinj : Set.InjOn f (F.edgeFinset.erase y) := by
    refine card_image_iff.1 ?_
    have : (F.edgeFinset.erase y).image f = used Φ F φ := by
      unfold used
      rw [← hf]
      refine subset_antisymm (image_subset_image (erase_subset _ _)) fun c hc => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hc
      by_cases hzy : z = y
      · exact mem_image.2 ⟨x, mem_erase.2 ⟨hne, hx⟩, by rw [hzy, hxy]⟩
      · exact mem_image_of_mem _ (mem_erase.2 ⟨hzy, hz⟩)
    rw [this, card_erase_of_mem hy]
    omega
  have hnadj : ¬ ∃ z, z ∈ x ∧ z ∈ y := by
    rintro ⟨z, h1, h2⟩
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 h1
    obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 h2
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hx hy
    have hac : a ≠ c := fun h => hne (by rw [h])
    refine ecol_adj_ne Φ F φ hx.symm hy hac ?_
    rw [Sym2.eq_swap]
    exact hxy
  have key : (Dpairs F).filter (fun q => f q.1 = f q.2) = {(x, y), (y, x)} := by
    ext ⟨a, b⟩
    simp only [Dpairs, mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, hb, hab⟩, -⟩, hfab⟩
      by_cases h1 : a = y
      · subst h1
        have hb' : b ∈ F.edgeFinset.erase a := mem_erase.2 ⟨Ne.symm hab, hb⟩
        have hx' : x ∈ F.edgeFinset.erase a := mem_erase.2 ⟨hne, hx⟩
        exact Or.inr ⟨rfl, hinj hb' hx' (hfab.symm.trans hxy.symm)⟩
      · have ha' : a ∈ F.edgeFinset.erase y := mem_erase.2 ⟨h1, ha⟩
        by_cases h2 : b = y
        · subst h2
          have hx' : x ∈ F.edgeFinset.erase b := mem_erase.2 ⟨hne, hx⟩
          exact Or.inl ⟨hinj ha' hx' (hfab.trans hxy.symm), rfl⟩
        · have hb' : b ∈ F.edgeFinset.erase y := mem_erase.2 ⟨h2, hb⟩
          exact absurd (hinj ha' hb' hfab) hab
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hx, hy, hne⟩, hnadj⟩, hxy⟩
      · exact ⟨⟨⟨hy, hx, hne.symm⟩, fun ⟨z, h1, h2⟩ => hnadj ⟨z, h2, h1⟩⟩, hxy.symm⟩
  unfold msame
  rw [← hf, key, card_pair]
  intro h
  exact hne (Prod.mk.inj h).1

/-! ## Decomposition of the average -/

/-- The part of `Δ_ν` which is not given by the two main terms. -/
def brk (j : ℕ) (φ : Fin v ↪ Fin N) : ℝ :=
  Del d j (used Φ F φ).card - Del d j F.edgeFinset.card -
    (msame Φ F φ : ℝ) / 2 * (Del d j (F.edgeFinset.card - 1) - Del d j F.edgeFinset.card)

lemma avgSub_inj_decomp (hj : j ≤ d) (hN : 4 ≤ N) :
    avgSub j Φ.T (inj F) = (Fintype.card (Fin v ↪ Fin N) : ℝ) *
        (Del d j F.edgeFinset.card + ((Dpairs F).card : ℝ) / 2 / ((N : ℝ) - 3) *
          (Del d j (F.edgeFinset.card - 1) - Del d j F.edgeFinset.card))
      + ∑ φ : Fin v ↪ Fin N, brk Φ F j φ := by
  rw [avgSub_inj Φ F hj]
  have e : ∀ φ : Fin v ↪ Fin N, Del d j (used Φ F φ).card
      = Del d j F.edgeFinset.card + (msame Φ F φ : ℝ) *
        ((Del d j (F.edgeFinset.card - 1) - Del d j F.edgeFinset.card) / 2) + brk Φ F j φ := by
    intro φ; unfold brk; ring
  simp only [e, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
  rw [sum_msame Φ F hN]
  ring

lemma Del_nonneg (d j i : ℕ) : 0 ≤ Del d j i := by unfold Del; positivity

lemma Del_succ (d j i : ℕ) (hi : i < d) (hij : i ≤ j) :
    Del d j (i + 1) = Del d j i * (((j : ℝ) - i) / ((d : ℝ) - i)) := by
  unfold Del
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hij, Nat.cast_sub hi.le, div_mul_div_comm, mul_comm (j.descFactorial i : ℝ),
    mul_comm (d.descFactorial i : ℝ)]

lemma Del_antitone (hj : j ≤ d) : Antitone (Del d j) := by
  refine antitone_nat_of_succ_le fun i => ?_
  by_cases hi : i < j
  · rw [Del_succ d j i (by omega) hi.le]
    refine mul_le_of_le_one_right (Del_nonneg _ _ _) ?_
    have h1 : (i : ℝ) < d := by exact_mod_cast (by omega : i < d)
    rw [div_le_one (by linarith)]
    have : (j : ℝ) ≤ d := by exact_mod_cast hj
    linarith
  · have : Del d j (i + 1) = 0 := by
      unfold Del
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.cast_zero, zero_div]
    rw [this]; exact Del_nonneg _ _ _

lemma Del_le_pow (hj : j ≤ d) (hd : 0 < d) : ∀ i ≤ d, Del d j i ≤ ((j : ℝ) / d) ^ i := by
  intro i
  induction i with
  | zero => intro _; simp [Del]
  | succ i ih =>
    intro hi
    by_cases hij : i < j
    · rw [Del_succ d j i (by omega) hij.le, pow_succ]
      have h1 : (i : ℝ) < d := by exact_mod_cast (by omega : i < d)
      have h2 : (i : ℝ) < j := by exact_mod_cast hij
      have h3 : (j : ℝ) ≤ d := by exact_mod_cast hj
      have h4 : (0 : ℝ) < d := by exact_mod_cast hd
      have h5 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      refine mul_le_mul (ih (by omega)) ?_ (div_nonneg (by linarith) (by linarith)) (by positivity)
      rw [div_le_div_iff₀ (by linarith) h4]
      nlinarith [mul_le_mul_of_nonneg_left h3 h5]
    · have : Del d j (i + 1) = 0 := by
        unfold Del
        rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.cast_zero, zero_div]
      rw [this]; positivity

lemma abs_brk_le (hj : j ≤ d) (φ : Fin v ↪ Fin N) :
    |brk Φ F j φ| ≤ if (used Φ F φ).card + 2 ≤ F.edgeFinset.card then
      (1 + (F.edgeFinset.card : ℝ) ^ 2) * Del d j (used Φ F φ).card else 0 := by
  set E := F.edgeFinset.card with hE
  have hν : (used Φ F φ).card ≤ E := card_image_le
  split
  swap
  · rename_i h
    have : (used Φ F φ).card = E ∨ (used Φ F φ).card + 1 = E := by omega
    have hz : brk Φ F j φ = 0 := by
      unfold brk
      rcases this with h1 | h1
      · rw [msame_of_injOn Φ F h1, ← hE, h1]; simp
      · rw [msame_of_one Φ F h1, ← hE, show E - 1 = (used Φ F φ).card by omega]
        push_cast; ring
    rw [hz, abs_zero]
  rename_i h
  have h1 := Del_antitone (d := d) hj (show (used Φ F φ).card ≤ E - 1 by omega)
  have h2 := Del_antitone (d := d) hj (show E - 1 ≤ E by omega)
  have h3 := Del_nonneg d j E
  have hm : (msame Φ F φ : ℝ) ≤ (E : ℝ) ^ 2 := by
    have : msame Φ F φ ≤ E * E := by
      refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
      rw [offDiag_card, ← hE]; omega
    rw [sq]; exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ msame Φ F φ := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left (show Del d j (E - 1) - Del d j E ≤
    Del d j (used Φ F φ).card by linarith) (show 0 ≤ (msame Φ F φ : ℝ) / 2 by positivity)
  have h5 := mul_nonneg (show 0 ≤ (msame Φ F φ : ℝ) / 2 by positivity)
    (show 0 ≤ Del d j (E - 1) - Del d j E by linarith)
  have h6 := mul_le_mul_of_nonneg_right (show (msame Φ F φ : ℝ) / 2 ≤ (E : ℝ) ^ 2 by
    linarith [sq_nonneg (E : ℝ)]) (Del_nonneg d j (used Φ F φ).card)
  unfold brk
  rw [← hE, abs_le]
  constructor <;> nlinarith

end

end OneFactorizations.Sequential
