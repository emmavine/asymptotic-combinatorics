module

public import RuskeySavage.Crossing.EndTypes.Couples

@[expose] public section

/-!
# Two regions: the contracted links and the four types of pieces

On the couples of `K₀` the link of the region `false` is contracted, on those of `K₁` the link of the region
`true`. The contracted links and the touched positions satisfy the hypotheses of `Combined.Lev.contract`
(`links_Klk`, `touched_Klk`). The new pieces have both ends in one region, the untouched couples give the pieces
that cross (`manyTypes_new`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Ty

open Finset SimpleGraph RuskeySavage Combined.Lev

variable {n : ℕ}

/-- Position of the couple `κ` in the region `b`, on its first vertical. -/
def cpt (s : Fin n) (b : Bool) (κ : V n × Fin n) : V n := if b = true then fl s κ.1 else κ.1

/-- Horizontal link of the couple `κ` in the region `b`. -/
def lkb (s : Fin n) (b : Bool) (κ : V n × Fin n) : Place n × Place n :=
  ((cpt s b κ, false), (fl κ.2 (cpt s b κ), false))

/-- The contracted links. -/
def Klk (s : Fin n) (K₀ K₁ : Finset (V n × Fin n)) : Finset (Place n × Place n) :=
  K₀.image (lkb s false) ∪ K₁.image (lkb s true)

/-- The touched positions. -/
def Tch (s : Fin n) (S : Finset (V n × Fin n)) : Finset (V n) := S.biUnion (couplePos s)

lemma mem_Tch {s : Fin n} {S : Finset (V n × Fin n)} {x : V n} :
    x ∈ Tch s S ↔ ∃ κ ∈ S, x ∈ couplePos s κ := mem_biUnion

lemma cpt_mem (s : Fin n) (b : Bool) (κ : V n × Fin n) : cpt s b κ ∈ couplePos s κ := by
  rw [mem_couplePos]; unfold cpt
  cases b
  · exact Or.inl (if_neg (by simp))
  · exact Or.inr (Or.inl (if_pos rfl))

lemma row_mem (s : Fin n) (b : Bool) (κ : V n × Fin n) : fl κ.2 (cpt s b κ) ∈ couplePos s κ := by
  rw [mem_couplePos]; unfold cpt
  cases b
  · rw [if_neg (by simp)]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [if_pos rfl, Proofs.fl_comm]; exact Or.inr (Or.inr (Or.inr rfl))

lemma fl_cpt (s : Fin n) (b : Bool) (κ : V n × Fin n) : fl s (cpt s b κ) = cpt s (!b) κ := by
  unfold cpt; cases b
  · rfl
  · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]; exact Proofs.fl_fl _ _

section Facts

variable {s : Fin n} {K : Finset (V n × Fin n)} {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ}
  (h : CoupleData s K P W)

include h

lemma CoupleData.cpt_bit {κ : V n × Fin n} (hκ : κ ∈ K) (b : Bool) : cpt s b κ s = b := by
  have h1 := (h.dir κ hκ).2
  unfold cpt; cases b
  · simpa using h1
  · rw [if_pos rfl, Proofs.fl_same, h1]; rfl

lemma CoupleData.row_bit {κ : V n × Fin n} (hκ : κ ∈ K) (b : Bool) : fl κ.2 (cpt s b κ) s = b := by
  rw [Proofs.fl_other (h.dir κ hκ).1.symm, h.cpt_bit hκ]

lemma CoupleData.link_ne {κ : V n × Fin n} (hκ : κ ∈ K) (b : Bool) :
    W s((lkb s b κ).1, (lkb s b κ).2) ≠ 0 := by
  unfold lkb cpt; cases b
  · exact h.low κ hκ
  · simp only [if_true]; rw [Proofs.fl_comm]; exact h.high κ hκ

end Facts

section Contraction

variable {s : Fin n} {K K₀ K₁ : Finset (V n × Fin n)} {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ}
  (h : CoupleData s K P W) (h₀ : K₀ ⊆ K) (h₁ : K₁ ⊆ K) (h01 : Disjoint K₀ K₁)

lemma mem_Klk {l : Place n × Place n} :
    l ∈ Klk s K₀ K₁ ↔ ∃ b κ, κ ∈ (if b = true then K₁ else K₀) ∧ l = lkb s b κ := by
  unfold Klk
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨κ, hκ, rfl⟩ | ⟨κ, hκ, rfl⟩)
    · exact ⟨false, κ, by simpa using hκ, rfl⟩
    · exact ⟨true, κ, by simpa using hκ, rfl⟩
  · rintro ⟨b, κ, hκ, rfl⟩
    cases b
    · exact Or.inl ⟨κ, by simpa using hκ, rfl⟩
    · exact Or.inr ⟨κ, by simpa using hκ, rfl⟩

include h₀ h₁ in
lemma side_mem {b : Bool} {κ : V n × Fin n} (hκ : κ ∈ (if b = true then K₁ else K₀)) :
    κ ∈ K ∧ κ ∈ K₀ ∪ K₁ := by
  cases b
  · have : κ ∈ K₀ := by simpa using hκ
    exact ⟨h₀ this, mem_union_left _ this⟩
  · have : κ ∈ K₁ := by simpa using hκ
    exact ⟨h₁ this, mem_union_right _ this⟩

include h01 in
lemma side_eq {b b' : Bool} {κ : V n × Fin n} (hκ : κ ∈ (if b = true then K₁ else K₀))
    (hκ' : κ ∈ (if b' = true then K₁ else K₀)) : b = b' := by
  cases b <;> cases b' <;> simp only [if_true, if_false, Bool.false_eq_true] at hκ hκ' ⊢
  · exact absurd hκ' (Finset.disjoint_left.1 h01 hκ)
  · exact absurd hκ (Finset.disjoint_left.1 h01 hκ')

include h h₀ h₁ h01

/-- The contracted links join distinct pieces. -/
theorem links_Klk : Links P (Klk s K₀ K₁) := by
  refine ⟨fun l hl => ?_, fun l hl l' hl' hne => ?_⟩
  · obtain ⟨b, κ, hκ, rfl⟩ := mem_Klk.1 hl
    have hκK := (side_mem h₀ h₁ hκ).1
    exact ⟨h.active hκK (cpt_mem s b κ), h.active hκK (row_mem s b κ), h.not_reach_row hκK (cpt_mem s b κ)⟩
  · obtain ⟨b, κ, hκ, rfl⟩ := mem_Klk.1 hl
    obtain ⟨b', κ', hκ', rfl⟩ := mem_Klk.1 hl'
    have hκK := (side_mem h₀ h₁ hκ).1
    have hκK' := (side_mem h₀ h₁ hκ').1
    have hkk : κ ≠ κ' := fun he => by
      subst he
      exact hne (by rw [side_eq h01 hκ hκ'])
    exact ⟨h.not_reach hκK hκK' hkk (cpt_mem s b κ) (cpt_mem s b' κ'),
      h.not_reach hκK hκK' hkk (cpt_mem s b κ) (row_mem s b' κ'),
      h.not_reach hκK hκK' hkk (row_mem s b κ) (cpt_mem s b' κ'),
      h.not_reach hκK hκK' hkk (row_mem s b κ) (row_mem s b' κ')⟩

omit h01 in
lemma weight_Klk : ∀ l ∈ Klk s K₀ K₁, W s(l.1, l.2) ≠ 0 := fun l hl => by
  obtain ⟨b, κ, hκ, rfl⟩ := mem_Klk.1 hl
  exact h.link_ne (side_mem h₀ h₁ hκ).1 b

omit h01 in
/-- The touched positions are dispersed. -/
theorem touched_Klk {r : ℕ} (hfar : ∀ κ ∈ K₀ ∪ K₁, ∀ κ' ∈ K₀ ∪ K₁, κ ≠ κ' → ∀ x ∈ couplePos s κ,
    ∀ y ∈ couplePos s κ', 2 * r < hammingDist x y) :
    Touched P (Klk s K₀ K₁) ∅ (Tch s (K₀ ∪ K₁)) r 4 := by
  classical
  have hsub : K₀ ∪ K₁ ⊆ K := union_subset h₀ h₁
  refine ⟨fun l hl => ?_, fun x hx y hr _ => ?_, fun e he => absurd he (notMem_empty e), fun x => ?_,
    fun p => by simp [deg]⟩
  · obtain ⟨b, κ, hκ, rfl⟩ := mem_Klk.1 hl
    have h2 := (side_mem h₀ h₁ hκ).2
    exact ⟨mem_Tch.2 ⟨κ, h2, cpt_mem s b κ⟩, mem_Tch.2 ⟨κ, h2, row_mem s b κ⟩⟩
  · obtain ⟨κ, hκ, hx⟩ := mem_Tch.1 hx
    refine mem_Tch.2 ⟨κ, hκ, ?_⟩
    rcases h.reach (hsub hκ) hx hr with rfl | rfl
    · exact hx
    · exact fl_mem_couplePos hx
  · rcases ((Tch s (K₀ ∪ K₁)).filter fun v => hammingDist x v ≤ r).eq_empty_or_nonempty with h2 | ⟨v, hv⟩
    · rw [h2, card_empty]; omega
    · obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
      obtain ⟨κ, hκ, hvκ⟩ := mem_Tch.1 hv1
      refine (card_le_card fun w hw => ?_).trans (card_couplePos_le' s κ)
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      obtain ⟨κ', hκ', hwκ⟩ := mem_Tch.1 hw1
      by_cases hne : κ = κ'
      · rw [hne]; exact hwκ
      · have h3 := hfar κ hκ κ' hκ' hne v hvκ w hwκ
        have h4 := hammingDist_triangle v x w
        rw [hammingDist_comm v x] at h4
        omega
where
  card_couplePos_le' (s : Fin n) (κ : V n × Fin n) : (couplePos s κ).card ≤ 4 := card_le_four

/-- A used place at a position of the couple `κ` is in the region where `κ` is contracted. -/
lemma used_bit {b : Bool} {κ : V n × Fin n} (hκ : κ ∈ (if b = true then K₁ else K₀)) {x : V n} {c : Bool}
    (hx : x ∈ couplePos s κ) (hu : (x, c) ∈ used (Klk s K₀ K₁)) : x s = b := by
  obtain ⟨l, hl, he⟩ := mem_used.1 hu
  obtain ⟨b', κ', hκ', rfl⟩ := mem_Klk.1 hl
  have hκK := (side_mem h₀ h₁ hκ).1
  have hκK' := (side_mem h₀ h₁ hκ').1
  have hx' : x ∈ couplePos s κ' ∧ x s = b' := by
    rcases he with he | he
    · have : x = cpt s b' κ' := congrArg Prod.fst he
      rw [this]; exact ⟨cpt_mem s b' κ', h.cpt_bit hκK' b'⟩
    · have : x = fl κ'.2 (cpt s b' κ') := congrArg Prod.fst he
      rw [this]; exact ⟨row_mem s b' κ', h.row_bit hκK' b'⟩
  have hkk : κ = κ' := by
    by_contra hne
    exact Finset.disjoint_left.1 (h.disj κ hκK κ' hκK' hne) hx hx'.1
  subst hkk
  rw [side_eq h01 hκ hκ']; exact hx'.2

/-- **The new piece** of a contracted couple: both ends are in the other region. -/
theorem new_piece (hP : IsLinearForest P) {b : Bool} {κ : V n × Fin n}
    (hκ : κ ∈ (if b = true then K₁ else K₀)) :
    SamePiece (newP P (Klk s K₀ K₁)) (cpt s (!b) κ, false) (fl κ.2 (cpt s (!b) κ), false) := by
  have hL := links_Klk h h₀ h₁ h01
  have hκK := (side_mem h₀ h₁ hκ).1
  have hact : ∀ x ∈ couplePos s κ, x s = !b → Active (newP P (Klk s K₀ K₁)) (x, false) := fun x hx hb => by
    have h2 : deg (newP P (Klk s K₀ K₁)) x = 1 := by
      rw [hL.deg_new hP, if_neg, h.deg κ hκK x hx]
      rintro ⟨c, hc⟩
      have := used_bit h h₀ h₁ h01 hκ hx hc
      rw [hb] at this; cases b <;> simp at this
    simp [Active, h2]
  refine ⟨hact _ (cpt_mem s _ κ) (h.cpt_bit hκK _), hact _ (row_mem s _ κ) (h.row_bit hκK _), fun he => ?_, ?_⟩
  · exact RuskeySavage.flip_ne κ.2 _ (congrArg Prod.fst he).symm
  · refine (hL.reach_new hP _ _).2 (Or.inr ⟨lkb s b κ, mem_Klk.2 ⟨b, κ, hκ, rfl⟩, Or.inl ⟨?_, ?_⟩⟩)
    · have h2 := Components.reach_of_pair_mem (h.vert κ hκK _ (cpt_mem s b κ))
      rw [fl_cpt] at h2; exact h2.symm'
    · have h2 := Components.reach_of_pair_mem (h.vert κ hκK _ (row_mem s b κ))
      rw [Proofs.fl_comm, fl_cpt] at h2; exact h2

open Classical in
/-- **(F4)** for the new forest. -/
theorem manyTypes_new (hP : IsLinearForest P) {r : ℕ}
    (hTc : Touched P (Klk s K₀ K₁) ∅ (Tch s (K₀ ∪ K₁)) r 4) {C : ℝ}
    (c₀ : (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ K₀.card) (c₁ : (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ K₁.card)
    (c₂ : (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ (K \ (K₀ ∪ K₁)).card) :
    ManyTypes C (some s) (newP P (Klk s K₀ K₁)) := by
  have hL := links_Klk h h₀ h₁ h01
  -- a family of pieces indexed by couples
  have hcount : ∀ (S : Finset (V n × Fin n)) (T : Finset (Place n × Place n)), S ⊆ K →
      (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ S.card →
      (∀ κ ∈ S, ∃ t ∈ T, t.1.1 ∈ couplePos s κ) → (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ T.card := by
    intro S T hS hc hex
    refine hc.trans (Nat.cast_le.2 ?_)
    choose! f hf1 hf2 using hex
    refine card_le_card_of_injOn f (fun κ hκ => hf1 κ (mem_coe.1 hκ)) fun κ hκ κ' hκ' he => ?_
    by_contra hne
    exact Finset.disjoint_left.1 (h.disj κ (hS hκ) κ' (hS hκ') hne) (hf2 κ hκ) (he ▸ hf2 κ' hκ')
  have hpar : ∀ (i : Fin n) (x : V n), IsEvenV (fl i x) ↔ ¬ IsEvenV x := fun i x => CubeParity.even_flip i x
  have htype : ∀ (x : V n) (c : Bool), ptype (some s) (x, c) = (x s, decide (IsEvenV x)) := fun x c => rfl
  -- pieces inside the region `j`, from the couples contracted in the other region
  have hin : ∀ b : Bool, (2 : ℝ) ^ n * (n : ℝ) ^ (-C) ≤ (univ.filter fun pq : Place n × Place n =>
      SamePiece (newP P (Klk s K₀ K₁)) pq.1 pq.2 ∧ ptype (some s) pq.1 = (!b, true) ∧
        ptype (some s) pq.2 = (!b, false)).card := by
    intro b
    refine hcount (if b = true then K₁ else K₀) _ (by cases b <;> simpa) (by cases b <;> simpa) fun κ hκ => ?_
    have hκK := (side_mem h₀ h₁ hκ).1
    have hsp := new_piece h h₀ h₁ h01 hP hκ
    have b1 := h.cpt_bit hκK (!b)
    have b2 := h.row_bit hκK (!b)
    by_cases he : IsEvenV (cpt s (!b) κ)
    · refine ⟨((cpt s (!b) κ, false), (fl κ.2 (cpt s (!b) κ), false)),
        mem_filter.2 ⟨mem_univ _, hsp, ?_, ?_⟩, cpt_mem s _ κ⟩
      · rw [htype, b1]; simp [he]
      · rw [htype, b2]; simp [hpar, he]
    · refine ⟨((fl κ.2 (cpt s (!b) κ), false), (cpt s (!b) κ, false)),
        mem_filter.2 ⟨mem_univ _, hsp.symm, ?_, ?_⟩, row_mem s _ κ⟩
      · rw [htype, b2]; simp [hpar, he]
      · rw [htype, b1]; simp [he]
  -- pieces that cross, from the untouched couples
  have hout : ∀ κ ∈ K \ (K₀ ∪ K₁), ∀ x ∈ couplePos s κ,
      SamePiece (newP P (Klk s K₀ K₁)) (x, false) (fl s x, false) := by
    intro κ hκ x hx
    obtain ⟨hκK, hκn⟩ := mem_sdiff.1 hκ
    refine samePiece_new hP hL hTc ⟨h.active hκK hx, h.active hκK (fl_mem_couplePos hx),
      fun he => RuskeySavage.flip_ne s x (congrArg Prod.fst he).symm,
      Components.reach_of_pair_mem (h.vert κ hκK x hx)⟩ fun hT => ?_
    obtain ⟨κ', hκ', hx'⟩ := mem_Tch.1 hT
    have hne : κ ≠ κ' := fun he => hκn (he ▸ hκ')
    exact Finset.disjoint_left.1 (h.disj κ hκK κ' (union_subset h₀ h₁ hκ') hne) hx hx'
  -- the end of given parity in the region `false`
  have hchoose : ∀ κ ∈ K, ∀ e : Bool, ∃ x ∈ couplePos s κ, x s = false ∧ decide (IsEvenV x) = e := by
    intro κ hκ e
    by_cases he : decide (IsEvenV (cpt s false κ)) = e
    · exact ⟨_, cpt_mem s false κ, h.cpt_bit hκ false, he⟩
    · refine ⟨_, row_mem s false κ, h.row_bit hκ false, ?_⟩
      by_cases h3 : IsEvenV (cpt s false κ) <;> cases e <;> simp [hpar, h3] at he ⊢
  intro j j' _
  cases j <;> cases j'
  · exact hin true
  · refine hcount (K \ (K₀ ∪ K₁)) _ sdiff_subset c₂ fun κ hκ => ?_
    obtain ⟨x, hx, hb, he⟩ := hchoose κ (mem_sdiff.1 hκ).1 true
    have he' : IsEvenV x := by simpa using he
    refine ⟨((x, false), (fl s x, false)), mem_filter.2 ⟨mem_univ _, hout κ hκ x hx, ?_, ?_⟩, hx⟩
    · rw [htype, hb, he]
    · rw [htype, Proofs.fl_same, hb]; simp [hpar, he']
  · refine hcount (K \ (K₀ ∪ K₁)) _ sdiff_subset c₂ fun κ hκ => ?_
    obtain ⟨x, hx, hb, he⟩ := hchoose κ (mem_sdiff.1 hκ).1 false
    have he' : ¬ IsEvenV x := by simpa using he
    refine ⟨((fl s x, false), (x, false)), mem_filter.2 ⟨mem_univ _, (hout κ hκ x hx).symm, ?_, ?_⟩,
      fl_mem_couplePos hx⟩
    · rw [htype, Proofs.fl_same, hb]; simp [hpar, he']
    · rw [htype, hb, he]
  · exact hin false

end Contraction

end Combined.Proofs.Ty
