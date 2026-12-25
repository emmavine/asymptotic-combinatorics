module

public import IndepPos.Main

/-!
# A polynomial gap from canonical paths

`partGap_of_narrow` : if the symmetric difference of two independent sets avoiding `R` always induces a graph of maximum
degree at most two, then the graph of these sets has a polynomial gap (`PartGap`). The elements of the symmetric
difference `D` are exchanged one at a time, in an order depending on `D` only (`sq`), such that at any time at most two
elements which are not yet exchanged have a neighbour already exchanged.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The order -/

section Order

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Elements of `D \ S` with a neighbour in `S`. -/
def bd (D S : Finset V) : Finset V := (D \ S).filter fun x => ∃ a ∈ S, H.Adj a x

variable {H}

lemma exists_next {D S : Finset V} (hD : ∀ y ∈ D, (D.filter fun x => H.Adj y x).card ≤ 2) (hS : S ⊆ D)
    (hb : (bd H D S).card ≤ 2) (hne : S ≠ D) : ∃ x ∈ D \ S, (bd H D (insert x S)).card ≤ 2 := by
  have hsub : ∀ x, bd H D (insert x S) ⊆ (bd H D S).erase x ∪ (D \ S).filter fun z => H.Adj x z := by
    intro x z hz
    simp only [bd, mem_filter, mem_sdiff, mem_insert, not_or, exists_eq_or_imp] at hz
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hz
    rw [mem_union, mem_erase, bd, mem_filter, mem_filter, mem_sdiff]
    rcases h4 with h4 | h4
    · exact Or.inr ⟨⟨h1, h3⟩, h4⟩
    · exact Or.inl ⟨h2, ⟨h1, h3⟩, h4⟩
  by_cases h0 : (bd H D S).Nonempty
  · obtain ⟨x, hx⟩ := h0
    have hx' := hx
    simp only [bd, mem_filter, mem_sdiff] at hx'
    obtain ⟨⟨h1, h2⟩, a, ha, hadj⟩ := hx'
    refine ⟨x, mem_sdiff.2 ⟨h1, h2⟩, ?_⟩
    have h3 : ((D \ S).filter fun z => H.Adj x z).card ≤ 1 := by
      have h4 : insert a ((D \ S).filter fun z => H.Adj x z) ⊆ D.filter fun z => H.Adj x z := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact mem_filter.2 ⟨hS ha, hadj.symm⟩
        · rw [mem_filter, mem_sdiff] at hz
          exact mem_filter.2 ⟨hz.1.1, hz.2⟩
      have h5 := card_le_card h4
      rw [card_insert_of_notMem (by rw [mem_filter, mem_sdiff]; tauto)] at h5
      have := hD x h1
      omega
    have h6 := (card_le_card (hsub x)).trans (card_union_le _ _)
    have h7 := card_erase_add_one hx
    omega
  · obtain ⟨x, hx, hxS⟩ := exists_of_ssubset (hS.ssubset_of_ne hne)
    refine ⟨x, mem_sdiff.2 ⟨hx, hxS⟩, ?_⟩
    have h6 := (card_le_card (hsub x)).trans (card_union_le _ _)
    rw [not_nonempty_iff_eq_empty.1 h0, erase_empty, card_empty, zero_add] at h6
    exact h6.trans ((card_le_card (filter_subset_filter _ sdiff_subset)).trans (hD x hx))

variable (H)

open Classical in
/-- Next initial segment. -/
noncomputable def nx (D S : Finset V) : Finset V :=
  if h : ∃ x ∈ D \ S, (bd H D (insert x S)).card ≤ 2 then insert h.choose S else S

/-- Initial segments of the order on `D`. -/
noncomputable def sq (D : Finset V) (j : ℕ) : Finset V := (nx H D)^[j] ∅

variable {H}

lemma sq_zero (D : Finset V) : sq H D 0 = ∅ := rfl

lemma sq_succ (D : Finset V) (j : ℕ) : sq H D (j + 1) = nx H D (sq H D j) := Function.iterate_succ_apply' _ _ _

lemma sq_step (D : Finset V) (j : ℕ) :
    sq H D (j + 1) = sq H D j ∨ ∃ y ∈ D \ sq H D j, sq H D (j + 1) = insert y (sq H D j) := by
  rw [sq_succ]; unfold nx
  split_ifs with h
  · exact Or.inr ⟨h.choose, h.choose_spec.1, rfl⟩
  · exact Or.inl rfl

lemma sq_prop {D : Finset V} (hD : ∀ y ∈ D, (D.filter fun x => H.Adj y x).card ≤ 2) (j : ℕ) :
    sq H D j ⊆ D ∧ (bd H D (sq H D j)).card ≤ 2 ∧ (sq H D j = D ∨ j ≤ (sq H D j).card) := by
  induction j with
  | zero => rw [sq_zero]; exact ⟨empty_subset _, by simp [bd], Or.inr (Nat.zero_le _)⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [sq_succ]
    by_cases h : ∃ x ∈ D \ sq H D j, (bd H D (insert x (sq H D j))).card ≤ 2
    · have e : nx H D (sq H D j) = insert h.choose (sq H D j) := by unfold nx; rw [dif_pos h]
      obtain ⟨k1, k2⟩ := h.choose_spec
      rw [mem_sdiff] at k1
      rw [e]
      refine ⟨insert_subset k1.1 h1, k2, Or.inr ?_⟩
      rw [card_insert_of_notMem k1.2]
      rcases h3 with h3 | h3
      · exact absurd (subset_of_eq h3.symm k1.1) k1.2
      · omega
    · have e : nx H D (sq H D j) = sq H D j := by unfold nx; rw [dif_neg h]
      rw [e]
      refine ⟨h1, h2, Or.inl ?_⟩
      by_contra hne
      exact h (exists_next hD h1 h2 hne)

lemma sq_last {D : Finset V} (hD : ∀ y ∈ D, (D.filter fun x => H.Adj y x).card ≤ 2) :
    sq H D (Fintype.card V) = D := by
  obtain ⟨h1, -, h3⟩ := sq_prop hD (Fintype.card V)
  rcases h3 with h3 | h3
  · exact h3
  · refine eq_of_subset_of_card_le h1 (le_trans (card_le_univ D) h3)

end Order

/-! ## The intermediate sets -/

section Inter

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Elements of `I \ S` with a neighbour in `F ∩ S`. -/
def dl (I F S : Finset V) : Finset V := (I \ S).filter fun x => ∃ a ∈ F ∩ S, H.Adj a x

/-- The set reached when the elements of `S` have been exchanged. -/
def im (I F S : Finset V) : Finset V := (F ∩ S) ∪ ((I \ S) \ dl H I F S)

variable {H}

lemma mem_im {I F S : Finset V} {x : V} :
    x ∈ im H I F S ↔ (x ∈ F ∧ x ∈ S) ∨ (x ∈ I ∧ x ∉ S ∧ ∀ a ∈ F, a ∈ S → ¬ H.Adj a x) := by
  simp only [im, dl, mem_union, mem_inter, mem_sdiff, mem_filter, not_and, not_exists]
  tauto

lemma im_union_dl (I F S : Finset V) : im H I F S ∪ dl H I F S = (F ∩ S) ∪ (I \ S) := by
  unfold im
  have : dl H I F S ⊆ I \ S := filter_subset _ _
  rw [union_assoc, sdiff_union_of_subset this]

lemma mem_mix {I F S : Finset V} {x : V} : x ∈ (F ∩ S) ∪ (I \ S) ↔ (x ∈ F ∧ x ∈ S) ∨ (x ∈ I ∧ x ∉ S) := by
  simp [mem_union, mem_inter, mem_sdiff]

lemma mix_symmDiff (I F S : Finset V) : symmDiff ((F ∩ S) ∪ (I \ S)) ((I ∩ S) ∪ (F \ S)) = symmDiff I F := by
  ext x
  simp only [mem_symmDiff, mem_mix]
  tauto

lemma im_empty (I F : Finset V) : im H I F ∅ = I := by
  ext x; simp [mem_im]

lemma im_full {I F : Finset V} (hF : ∀ a ∈ F, ∀ b ∈ F, ¬ H.Adj a b) : im H I F (symmDiff I F) = F := by
  ext x
  rw [mem_im]
  simp only [mem_symmDiff]
  constructor
  · rintro (h | h)
    · exact h.1
    · tauto
  · intro hx
    by_cases hxI : x ∈ I
    · exact Or.inr ⟨hxI, by tauto, fun a ha _ hadj => hF a ha x hx hadj⟩
    · exact Or.inl ⟨hx, Or.inr ⟨hx, hxI⟩⟩

/-- Exchange of an element of `I`. -/
lemma im_insert_left {I F S : Finset V} {y : V} (hyF : y ∉ F) :
    im H I F (insert y S) = (im H I F S).erase y := by
  ext x
  rw [mem_erase, mem_im, mem_im]
  simp only [mem_insert]
  constructor
  · rintro (⟨h1, rfl | h2⟩ | ⟨h1, h2, h3⟩)
    · exact absurd h1 hyF
    · exact ⟨by rintro rfl; exact hyF h1, Or.inl ⟨h1, h2⟩⟩
    · push Not at h2
      exact ⟨h2.1, Or.inr ⟨h1, h2.2, fun a ha haS => h3 a ha (Or.inr haS)⟩⟩
  · rintro ⟨h0, h | ⟨h1, h2, h3⟩⟩
    · exact Or.inl ⟨h.1, Or.inr h.2⟩
    · refine Or.inr ⟨h1, by tauto, fun a ha haS => ?_⟩
      rcases haS with rfl | haS
      · exact absurd ha hyF
      · exact h3 a ha haS

/-- Exchange of an element of `F`. -/
lemma im_insert_right {I F S : Finset V} {y : V} (hF : ∀ a ∈ F, ∀ b ∈ F, ¬ H.Adj a b) (hyF : y ∈ F) (hyI : y ∉ I)
    (hyS : y ∉ S) : (im H I F (insert y S)).erase y = im H I F S \ univ.filter fun x => H.Adj y x := by
  ext x
  rw [mem_erase, mem_sdiff, mem_im, mem_im]
  simp only [mem_insert, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2, h3⟩⟩
    · exact ⟨Or.inl ⟨h1, h2.resolve_left h0⟩, hF y hyF x h1⟩
    · push Not at h2
      exact ⟨Or.inr ⟨h1, h2.2, fun a ha haS => h3 a ha (Or.inr haS)⟩, h3 y hyF (Or.inl rfl)⟩
  · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2, h3⟩, h4⟩
    · exact ⟨by rintro rfl; exact hyS h2, Or.inl ⟨h1, Or.inr h2⟩⟩
    · have hxy : x ≠ y := by rintro rfl; exact hyI h1
      refine ⟨hxy, Or.inr ⟨h1, by tauto, fun a ha haS => ?_⟩⟩
      rcases haS with rfl | haS
      · exact h4
      · exact h3 a ha haS

lemma im_indep {I F S : Finset V} (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b) (hF : ∀ a ∈ F, ∀ b ∈ F, ¬ H.Adj a b) :
    ∀ a ∈ im H I F S, ∀ b ∈ im H I F S, ¬ H.Adj a b := by
  intro a ha b hb hadj
  rw [mem_im] at ha hb
  rcases ha with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases hb with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
  · exact hF a a1 b b1 hadj
  · exact b3 a a1 a2 hadj
  · exact a3 b b1 b2 hadj.symm
  · exact hI a a1 b b1 hadj

lemma dl_subset {I F S : Finset V} (hS : S ⊆ symmDiff I F) (hF : ∀ a ∈ F, ∀ b ∈ F, ¬ H.Adj a b) :
    dl H I F S ⊆ bd H (symmDiff I F) S := by
  intro x hx
  simp only [dl, bd, mem_filter, mem_sdiff, mem_inter] at hx ⊢
  obtain ⟨⟨h1, h2⟩, a, ⟨h3, h4⟩, h5⟩ := hx
  refine ⟨⟨mem_symmDiff.2 (Or.inl ⟨h1, fun hc => hF a h3 x hc h5⟩), h2⟩, a, h4, h5⟩

lemma dl_subset' {I F S : Finset V} (hS : S ⊆ symmDiff I F) (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b) :
    dl H F I S ⊆ bd H (symmDiff I F) S := by
  rw [symmDiff_comm] at hS ⊢; exact dl_subset hS hI

end Inter

/-! ## The comparison -/

lemma card_small_le : (univ.filter fun T : Finset V => T.card ≤ 2).card ≤ (Fintype.card V + 1) ^ 2 := by
  have h : (univ.filter fun T : Finset V => T.card ≤ 2) ⊆
      (univ : Finset (Option V × Option V)).image fun p => p.1.toFinset ∪ p.2.toFinset := by
    intro T hT
    have hT := (mem_filter.1 hT).2
    rw [mem_image]
    rcases Nat.lt_or_ge T.card 1 with h | h
    · exact ⟨(none, none), mem_univ _, by rw [card_eq_zero.1 (by omega : T.card = 0)]; rfl⟩
    rcases Nat.lt_or_ge T.card 2 with h' | h'
    · obtain ⟨a, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
      exact ⟨(some a, none), mem_univ _, by simp⟩
    · obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 (by omega : T.card = 2)
      exact ⟨(some a, some b), mem_univ _, by ext x; simp⟩
  refine (card_le_card h).trans (card_image_le.trans_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_option, pow_two]

/-- A set `M` is met, at a given time, by few of the paths. -/
lemma count_im {H : SimpleGraph V} [DecidableRel H.Adj] {B : Finset (Finset V)}
    (hB : ∀ X ∈ B, ∀ a ∈ X, ∀ b ∈ X, ¬ H.Adj a b)
    (hD : ∀ p ∈ B ×ˢ B, ∀ y ∈ symmDiff p.1 p.2, ((symmDiff p.1 p.2).filter fun x => H.Adj y x).card ≤ 2) {j : ℕ}
    (hpB : ∀ p ∈ B ×ˢ B, im H p.1 p.2 (sq H (symmDiff p.1 p.2) j) ∈ B) (M : Finset V) :
    ((B ×ˢ B).filter fun p => im H p.1 p.2 (sq H (symmDiff p.1 p.2) j) = M).card ≤
      B.card * (Fintype.card V + 1) ^ 4 := by
  set S2 := univ.filter fun T : Finset V => T.card ≤ 2 with hS2
  have h1 : ((B ×ˢ B).filter fun p => im H p.1 p.2 (sq H (symmDiff p.1 p.2) j) = M).card ≤
      (B ×ˢ (S2 ×ˢ S2)).card := by
    refine card_le_card_of_injOn (fun p => (im H p.2 p.1 (sq H (symmDiff p.1 p.2) j),
      dl H p.1 p.2 (sq H (symmDiff p.1 p.2) j), dl H p.2 p.1 (sq H (symmDiff p.1 p.2) j)))
      (fun p hp => ?_) fun p hp q hq h => ?_
    · obtain ⟨hp, -⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨hp1, hp2⟩ := mem_product.1 hp
      obtain ⟨a1, a2, -⟩ := sq_prop (hD p hp) j
      have a3 := hpB (p.2, p.1) (mem_product.2 ⟨hp2, hp1⟩)
      simp only [symmDiff_comm p.2 p.1] at a3
      refine mem_coe.2 (mem_product.2 ⟨a3, mem_product.2 ⟨?_, ?_⟩⟩)
      · exact mem_filter.2 ⟨mem_univ _, (card_le_card (dl_subset a1 (hB _ hp2))).trans a2⟩
      · exact mem_filter.2 ⟨mem_univ _, (card_le_card (dl_subset' a1 (hB _ hp1))).trans a2⟩
    · have hp' := (mem_filter.1 (mem_coe.1 hp)).2
      have hq' := (mem_filter.1 (mem_coe.1 hq)).2
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have p1 := im_union_dl (H := H) p.1 p.2 (sq H (symmDiff p.1 p.2) j)
      have p2 := im_union_dl (H := H) p.2 p.1 (sq H (symmDiff p.1 p.2) j)
      have q1 := im_union_dl (H := H) q.1 q.2 (sq H (symmDiff q.1 q.2) j)
      have q2 := im_union_dl (H := H) q.2 q.1 (sq H (symmDiff q.1 q.2) j)
      rw [hp', h2, ← hq', q1] at p1
      rw [h1, h3, q2] at p2
      have hDD : symmDiff p.1 p.2 = symmDiff q.1 q.2 := by
        rw [← mix_symmDiff p.1 p.2 (sq H (symmDiff p.1 p.2) j), ← p1, ← p2, mix_symmDiff]
      rw [hDD] at p1 p2
      generalize sq H (symmDiff q.1 q.2) j = S at p1 p2
      have e1 : ∀ x, ((x ∈ q.2 ∧ x ∈ S) ∨ (x ∈ q.1 ∧ x ∉ S)) ↔ ((x ∈ p.2 ∧ x ∈ S) ∨ (x ∈ p.1 ∧ x ∉ S)) := fun x => by
        rw [← mem_mix, ← mem_mix, p1]
      have e2 : ∀ x, ((x ∈ q.1 ∧ x ∈ S) ∨ (x ∈ q.2 ∧ x ∉ S)) ↔ ((x ∈ p.1 ∧ x ∈ S) ∨ (x ∈ p.2 ∧ x ∉ S)) := fun x => by
        rw [← mem_mix, ← mem_mix, p2]
      clear p1 p2 q1 q2 h1 h2 h3 hp' hq' hp hq hDD hpB hD hB
      refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun x => ?_)
      · have := e1 x; have := e2 x; clear e1 e2; tauto
      · have := e1 x; have := e2 x; clear e1 e2; tauto
  refine h1.trans ?_
  rw [card_product, card_product]
  refine Nat.mul_le_mul_left _ ?_
  calc S2.card * S2.card ≤ (Fintype.card V + 1) ^ 2 * (Fintype.card V + 1) ^ 2 :=
        Nat.mul_le_mul card_small_le card_small_le
    _ = _ := by ring

section Family

variable {B : Finset (Finset V)} (hB : ∀ X ∈ B, ∀ Y ⊆ X, Y ∈ B)
include hB

lemma fam_erase_le (φ : Finset V → ℝ) (hφ : ∀ X, 0 ≤ φ X) (v : V) :
    ∑ X ∈ B, φ (X.erase v) ≤ 2 * ∑ X ∈ B, φ X := by
  rw [← sum_filter_add_sum_filter_not B (fun X => v ∈ X), two_mul]
  refine add_le_add ?_ ?_
  · rw [← sum_image (s := B.filter fun X => v ∈ X) (g := fun X => X.erase v) (f := φ)]
    · refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => hφ _
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      exact hB X (mem_filter.1 hX).1 _ (erase_subset _ _)
    · intro X hX Y hY h
      have hX' := (mem_filter.1 (mem_coe.1 hX)).2
      have hY' := (mem_filter.1 (mem_coe.1 hY)).2
      have h' : X.erase v = Y.erase v := h
      rw [← insert_erase hX', ← insert_erase hY', h']
  · refine le_trans (sum_le_sum fun X hX => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hφ _)
    rw [erase_eq_of_notMem (mem_filter.1 hX).2]

lemma fam_sdiff_energy (f : Finset V → ℝ) (T : Finset V) :
    ∑ X ∈ B, (f X - f (X \ T)) ^ 2 ≤ 4 ^ T.card * ∑ v ∈ T, ∑ X ∈ B, (f X - f (X.erase v)) ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    simp only [Setup.sdiff_insert']
    rw [card_insert_of_notMem hv, sum_insert hv]
    have h1 : ∑ X ∈ B, (f X - f ((X.erase v) \ T)) ^ 2 ≤
        2 * ∑ X ∈ B, (f X - f (X.erase v)) ^ 2 + 2 * ∑ X ∈ B, (f (X.erase v) - f ((X.erase v) \ T)) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun X _ => ?_
      nlinarith [sq_nonneg ((f X - f (X.erase v)) - (f (X.erase v) - f ((X.erase v) \ T)))]
    have h2 := fam_erase_le hB (fun Z => (f Z - f (Z \ T)) ^ 2) (fun Z => sq_nonneg _) v
    set A := ∑ X ∈ B, (f X - f (X.erase v)) ^ 2
    have hA : 0 ≤ A := sum_nonneg fun X _ => sq_nonneg _
    have h4 : (1 : ℝ) ≤ 4 ^ T.card := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h4 hA]

end Family

set_option maxHeartbeats 1000000 in
/-- **Canonical paths.** -/
theorem gap_of_narrow (H : SimpleGraph V) [DecidableRel H.Adj] (R : Finset V) {Δ : ℕ}
    (hdeg : ∀ v, (univ.filter fun w => H.Adj v w).card ≤ Δ)
    (hN : ∀ I F : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b) → (∀ a ∈ F, ∀ b ∈ F, ¬ H.Adj a b) → Disjoint I R →
      Disjoint F R → ∀ y ∈ symmDiff I F, ((symmDiff I F).filter fun x => H.Adj y x).card ≤ 2) :
    PartGap H R (2 * Fintype.card V * (Fintype.card V + 1) ^ 5 * (4 ^ Δ * Fintype.card V + 1)) := by
  intro f
  set B := univ.filter (fun X : Finset V => (∀ a ∈ X, ∀ b ∈ X, ¬ H.Adj a b) ∧ Disjoint X R) with hBdef
  have hmem : ∀ X, X ∈ B ↔ (∀ a ∈ X, ∀ b ∈ X, ¬ H.Adj a b) ∧ Disjoint X R := fun X => by simp [hBdef]
  have hB : ∀ X ∈ B, ∀ Y ⊆ X, Y ∈ B := fun X hX Y hY => by
    rw [hmem] at hX ⊢
    exact ⟨fun a ha b hb => hX.1 a (hY ha) b (hY hb), disjoint_of_subset_left hY hX.2⟩
  have hne : B.Nonempty := ⟨∅, by rw [hmem]; exact ⟨fun a ha => by simp at ha, disjoint_empty_left _⟩⟩
  set n := Fintype.card V with hn
  set E := ∑ X ∈ B, ∑ v ∈ X, (f X - f (X.erase v)) ^ 2 with hE
  have hEv : ∑ v : V, ∑ X ∈ B, (f X - f (X.erase v)) ^ 2 = E := by
    rw [hE, sum_comm]
    refine sum_congr rfl fun X _ => (sum_subset (subset_univ X) fun v _ hv => ?_).symm
    rw [erase_eq_of_notMem hv]; simp
  -- local energy
  set nbh : V → Finset V := fun y => univ.filter fun x => H.Adj y x with hnbh
  set g : Finset V → V → ℝ := fun M y => (f M - f (M \ nbh y)) ^ 2 + (f M - f (M.erase y)) ^ 2 with hg
  have hg0 : ∀ M y, 0 ≤ g M y := fun M y => add_nonneg (sq_nonneg _) (sq_nonneg _)
  set G : Finset V → ℝ := fun M => ∑ y, g M y with hG
  have hG0 : ∀ M, 0 ≤ G M := fun M => sum_nonneg fun y _ => hg0 M y
  have hgG : ∀ M y, g M y ≤ G M := fun M y => single_le_sum (f := fun y => g M y) (fun y _ => hg0 M y) (mem_univ y)
  have hGE : ∑ M ∈ B, G M ≤ (4 ^ Δ * n + 1) * E := by
    simp only [hG, hg]
    rw [sum_comm]
    simp only [sum_add_distrib]
    rw [hEv, add_mul, one_mul]
    refine add_le_add ?_ le_rfl
    have h1 : ∀ y : V, ∑ M ∈ B, (f M - f (M \ nbh y)) ^ 2 ≤ 4 ^ Δ * E := fun y => by
      refine (fam_sdiff_energy hB f (nbh y)).trans ?_
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (hdeg y)) ?_
        (sum_nonneg fun v _ => sum_nonneg fun X _ => sq_nonneg _) (by positivity)
      rw [← hEv]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => sum_nonneg fun X _ => sq_nonneg _
    refine (sum_le_sum fun y _ => h1 y).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]; ring
  -- the paths
  set path : ℕ → Finset V × Finset V → Finset V := fun j p => im H p.1 p.2 (sq H (symmDiff p.1 p.2) j) with hpath
  have hD : ∀ p ∈ B ×ˢ B, ∀ y ∈ symmDiff p.1 p.2, ((symmDiff p.1 p.2).filter fun x => H.Adj y x).card ≤ 2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [hmem] at h1 h2
    exact hN _ _ h1.1 h2.1 h1.2 h2.2
  have hpB : ∀ j, ∀ p ∈ B ×ˢ B, path j p ∈ B := by
    intro j p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [hmem] at h1 h2 ⊢
    refine ⟨im_indep h1.1 h2.1, disjoint_left.2 fun a ha => ?_⟩
    rcases mem_im.1 ha with h | h
    · exact disjoint_left.1 h2.2 h.1
    · exact disjoint_left.1 h1.2 h.1
  have hstep : ∀ j, ∀ p ∈ B ×ˢ B, (f (path j p) - f (path (j + 1) p)) ^ 2 ≤
      2 * G (path j p) + 2 * G (path (j + 1) p) := by
    intro j p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [hmem] at h1 h2
    have k1 := hG0 (path j p); have k2 := hG0 (path (j + 1) p)
    rcases sq_step (H := H) (symmDiff p.1 p.2) j with h | ⟨y, hy, h⟩
    · have : path (j + 1) p = path j p := by simp only [hpath]; rw [h]
      rw [this, sub_self]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; linarith
    · obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
      have k3 := hgG (path j p) y; have k4 := hgG (path (j + 1) p) y
      simp only [hg] at k3 k4
      rcases mem_symmDiff.1 hy1 with ⟨hyI, hyF⟩ | ⟨hyF, hyI⟩
      · have : path (j + 1) p = (path j p).erase y := by simp only [hpath]; rw [h, im_insert_left hyF]
        rw [this] at k2 ⊢
        linarith [sq_nonneg (f (path j p) - f (path j p \ nbh y)), sq_nonneg (f (path j p) - f ((path j p).erase y))]
      · have : (path (j + 1) p).erase y = path j p \ nbh y := by
          simp only [hpath]; rw [h, im_insert_right h2.1 hyF hyI hy2]
        rw [this] at k4
        have k5 := sq_nonneg (f (path j p) - f ((path j p).erase y))
        have k6 := sq_nonneg (f (path (j + 1) p) - f (path (j + 1) p \ nbh y))
        nlinarith [sq_nonneg ((f (path j p) - f (path j p \ nbh y)) + (f (path (j + 1) p) - f (path j p \ nbh y)))]
  have htel : ∀ p ∈ B ×ˢ B, (f p.1 - f p.2) ^ 2 ≤ 4 * n * ∑ j ∈ range (n + 1), G (path j p) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [hmem] at h1 h2
    have e0 : path 0 p = p.1 := by simp only [hpath]; rw [sq_zero, im_empty]
    have e1 : path n p = p.2 := by simp only [hpath]; rw [sq_last (hD p hp), im_full h2.1]
    have e2 : f p.1 - f p.2 = ∑ j ∈ range n, (f (path j p) - f (path (j + 1) p)) := by
      rw [sum_range_sub', e0, e1]
    rw [e2]
    have k1 := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun j => f (path j p) - f (path (j + 1) p))
    rw [card_range] at k1
    refine k1.trans ?_
    have k2 : ∑ j ∈ range n, (f (path j p) - f (path (j + 1) p)) ^ 2 ≤ 4 * ∑ j ∈ range (n + 1), G (path j p) := by
      refine (sum_le_sum fun j _ => hstep j p hp).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have k3 : ∑ j ∈ range n, G (path j p) ≤ ∑ j ∈ range (n + 1), G (path j p) := by
        rw [sum_range_succ]; linarith [hG0 (path n p)]
      have k4 : ∑ j ∈ range n, G (path (j + 1) p) ≤ ∑ j ∈ range (n + 1), G (path j p) := by
        rw [sum_range_succ']; linarith [hG0 (path 0 p)]
      linarith
    have := mul_le_mul_of_nonneg_left k2 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  -- encoding
  have hcount : ∀ j, ∀ M, ((B ×ˢ B).filter fun p => path j p = M).card ≤ B.card * (n + 1) ^ 4 := fun j M =>
    count_im (fun X hX => ((hmem X).1 hX).1) hD (hpB j) M
  have hsum : ∑ p ∈ B ×ˢ B, (f p.1 - f p.2) ^ 2 ≤
      4 * n * ((n + 1) * (B.card * (n + 1) ^ 4 * ((4 ^ Δ * n + 1) * E))) := by
    refine (sum_le_sum htel).trans ?_
    rw [← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have k1 : ∀ j ∈ range (n + 1), ∑ p ∈ B ×ˢ B, G (path j p) ≤ B.card * (n + 1) ^ 4 * ((4 ^ Δ * n + 1) * E) := by
      intro j _
      rw [← sum_fiberwise_of_maps_to (s := B ×ˢ B) (t := B) (g := path j) (hpB j)]
      calc _ ≤ ∑ M ∈ B, (B.card * (n + 1) ^ 4 : ℝ) * G M := by
            refine sum_le_sum fun M _ => ?_
            rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (hG0 M)
            exact_mod_cast hcount j M
        _ ≤ _ := by
            rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hGE (by positivity)
    refine (sum_le_sum k1).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- variance
  set b : ℝ := (B.card : ℝ) with hb
  have hb0 : 0 < b := by rw [hb]; exact_mod_cast hne.card_pos
  set c := (∑ X ∈ B, f X) / b with hc
  have hS : ∑ X ∈ B, f X = b * c := by rw [hc]; field_simp
  refine ⟨c, ?_⟩
  have e1 : ∑ p ∈ B ×ˢ B, (f p.1 - f p.2) ^ 2 = 2 * b * ∑ X ∈ B, (f X - c) ^ 2 := by
    have k1 : ∑ p ∈ B ×ˢ B, (f p.1 - f p.2) ^ 2 = 2 * b * ∑ X ∈ B, f X ^ 2 - 2 * (∑ X ∈ B, f X) ^ 2 := by
      rw [sum_product]
      have k2 : ∀ X, ∑ Y ∈ B, (f X - f Y) ^ 2 = b * f X ^ 2 - 2 * f X * ∑ Y ∈ B, f Y + ∑ Y ∈ B, f Y ^ 2 := fun X => by
        rw [hb, ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun Y _ => by ring
      rw [sum_congr rfl fun X _ => k2 X, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sum_const,
        nsmul_eq_mul, ← hb]
      ring
    have k3 : ∑ X ∈ B, (f X - c) ^ 2 = ∑ X ∈ B, f X ^ 2 - b * c ^ 2 := by
      have : ∑ X ∈ B, (f X - c) ^ 2 = ∑ X ∈ B, f X ^ 2 - 2 * c * ∑ X ∈ B, f X + b * c ^ 2 := by
        rw [hb, ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun Y _ => by ring
      rw [this, hS]; ring
    rw [k1, k3, hS]; ring
  rw [e1] at hsum
  have h2 : 2 * b * ∑ X ∈ B, (f X - c) ^ 2 ≤ 2 * b * (2 * n * (n + 1) ^ 5 * (4 ^ Δ * n + 1) * E) := by
    refine hsum.trans_eq ?_; ring
  exact le_of_mul_le_mul_left h2 (mul_pos two_pos hb0)

end IndepPos
