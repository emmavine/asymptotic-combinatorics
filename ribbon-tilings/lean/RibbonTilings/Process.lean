module

public import RibbonTilings.Histories
public import RibbonTilings.OneColour
public import RibbonTilings.Signs

/-!
# All colours: from bins to words, and the entropy of one step

The hidden word lists the pairs (bin, colour) in the order of the bins. Only the colours are
observed. Instead of Shannon entropy we use one application of Jensen's inequality per step, with
a product decoder which guesses the new bins from the new word.
-/

@[expose] public section

open scoped Real
open Finset

namespace RibbonTilings

/-! ## Combinatorial lemmas -/

lemma card_below {M s : ℕ} {A : Finset (Fin M)} (h : A.card = s) (k : Fin s) :
    (A.filter fun j => j < A.orderEmbOfFin h k).card = k.val := by
  have : A.filter (fun j => j < A.orderEmbOfFin h k) = (Iio k).image (A.orderEmbOfFin h) := by
    ext j
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hj, hlt⟩
      obtain ⟨i, rfl⟩ : j ∈ Set.range (A.orderEmbOfFin h) := by
        rw [range_orderEmbOfFin]; exact hj
      exact ⟨i, mem_Iio.2 ((A.orderEmbOfFin h).lt_iff_lt.1 hlt), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, (A.orderEmbOfFin h).strictMono (mem_Iio.1 hi)⟩
  rw [this, card_image_of_injective _ (A.orderEmbOfFin h).injective, Fin.card_Iio]

lemma card_filter_lt_add_compl {M : ℕ} (A : Finset (Fin M)) (j : Fin M) :
    (A.filter fun x => x < j).card + (Aᶜ.filter fun x => x < j).card = j.val := by
  rw [← card_union_of_disjoint, ← filter_union, union_compl]
  · have : univ.filter (fun x : Fin M => x < j) = Iio j := by
      ext x; simp
    rw [this, Fin.card_Iio]
  · exact disjoint_filter_filter disjoint_compl_right

/-- In a sequence which is nondecreasing, the entries below `b` form an initial segment. -/
lemma lt_card_filter_iff {s : ℕ} {f : Fin s → ℤ} (hf : Monotone f) (P : ℤ → Prop) [DecidablePred P]
    (hP : ∀ a b, a ≤ b → P b → P a) (k : Fin s) :
    k.val < (univ.filter fun i => P (f i)).card ↔ P (f k) := by
  constructor
  · intro h
    by_contra hk
    have : (univ.filter fun i => P (f i)) ⊆ Iio k := by
      intro i hi
      rw [mem_Iio]
      by_contra hik
      exact hk (hP _ _ (hf (not_lt.1 hik)) (mem_filter.1 hi).2)
    have := card_le_card this
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have : Iic k ⊆ (univ.filter fun i => P (f i)) := fun i hi =>
      mem_filter.2 ⟨mem_univ _, hP _ _ (hf (mem_Iic.1 hi)) h⟩
    have := card_le_card this
    rw [Fin.card_Iic] at this
    omega

/-- Interlaced families: the numbers of points below any `b` differ by at most one. -/
lemma interlace_count {m : ℕ} (lo hi : Fin m → ℤ) (h1 : ∀ i, lo i < hi i)
    (h2 : ∀ i j, i < j → hi i < lo j) (b : ℤ) :
    ((univ.filter fun i => lo i < b).card = (univ.filter fun i => hi i < b).card ∧
        ∀ i, hi i ≠ b) ∨
      ((univ.filter fun i => lo i < b).card = (univ.filter fun i => hi i < b).card + 1 ∧
        ∀ i, lo i ≠ b) := by
  set A := univ.filter fun i => lo i < b with hA
  set B := univ.filter fun i => hi i < b with hB
  have BA : B ⊆ A := fun i hi' => by
    rw [hB, mem_filter] at hi'
    exact mem_filter.2 ⟨mem_univ _, (h1 i).trans hi'.2⟩
  have gap : ∀ i ∈ A \ B, ∀ j ∈ A \ B, i = j := by
    intro i hi' j hj
    rw [mem_sdiff, hA, hB, mem_filter, mem_filter] at hi' hj
    simp only [mem_univ, true_and, not_lt] at hi' hj
    rcases lt_trichotomy i j with h | h | h
    · have := h2 i j h; omega
    · exact h
    · have := h2 j i h; omega
  have le1 : (A \ B).card ≤ 1 := card_le_one.2 gap
  have eq := card_sdiff_add_card_eq_card BA
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 le1 with h0 | h0
  · left
    refine ⟨by omega, fun i hib => ?_⟩
    have hiA : i ∈ A := mem_filter.2 ⟨mem_univ _, hib ▸ h1 i⟩
    have hiB : i ∉ B := by rw [hB, mem_filter]; omega
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0
    exact hiB (h0 hiA)
  · right
    refine ⟨by omega, fun i hib => ?_⟩
    obtain ⟨j, hj⟩ := card_eq_one.1 h0
    have hjm : j ∈ A \ B := by rw [hj]; exact mem_singleton_self _
    rw [mem_sdiff, hA, hB, mem_filter, mem_filter] at hjm
    simp only [mem_univ, true_and, not_lt] at hjm
    rcases lt_trichotomy i j with h | h | h
    · have := h2 i j h; have := h1 i; omega
    · subst h; omega
    · have := h2 j i h; omega

/-! ## Hidden words -/

variable {n m B : ℕ} {C : Type} [Fintype C] (O : OneColour C m B)

/-- `h` lists, in the order of the bins, the pairs (bin, colour) of the state `Y`. -/
structure Valid (g : ℕ → Bool) (Y : Fin n → C) (h : Fin (n * m) → ℤ × Fin n) : Prop where
  inj : Function.Injective h
  mono : Monotone fun j => (h j).1
  mem : ∀ j, ∃ i, O.bins (g (h j).2.val) (Y (h j).2) i = (h j).1

variable {O}

/-- All pairs (bin, colour) of a state. -/
def pairs (g : ℕ → Bool) (Y : Fin n → C) : Finset (ℤ × Fin n) :=
  univ.image fun p : Fin n × Fin m => (O.bins (g p.1.val) (Y p.1) p.2, p.1)

lemma card_pairs (g : ℕ → Bool) (Y : Fin n → C) : (pairs (O := O) g Y).card = n * m := by
  unfold pairs
  rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp only at h2
  subst h2
  exact Prod.ext rfl ((O.bins_mono _ _).injective h1)

lemma Valid.surj {g : ℕ → Bool} {Y : Fin n → C} {h} (v : Valid O g Y h) (c : Fin n) (i : Fin m) :
    ∃ j, h j = (O.bins (g c.val) (Y c) i, c) := by
  have sub : univ.image h ⊆ pairs (O := O) g Y := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    obtain ⟨i, hi⟩ := v.mem j
    exact mem_image.2 ⟨((h j).2, i), mem_univ _, Prod.ext hi rfl⟩
  have e : univ.image h = pairs (O := O) g Y := by
    refine eq_of_subset_of_card_le sub ?_
    rw [card_pairs, card_image_of_injective _ v.inj, card_univ, Fintype.card_fin]
  have : (O.bins (g c.val) (Y c) i, c) ∈ univ.image h := by
    rw [e]; exact mem_image.2 ⟨(c, i), mem_univ _, rfl⟩
  obtain ⟨j, -, hj⟩ := mem_image.1 this
  exact ⟨j, hj⟩

/-- A state has a hidden word. -/
lemma exists_valid (g : ℕ → Bool) (Y : Fin n → C) : ∃ h, Valid O g Y h := by
  set A : Finset (ℤ ×ₗ Fin n) := (pairs (O := O) g Y).map toLex.toEmbedding with hA
  have hc : A.card = n * m := by rw [hA, card_map, card_pairs]
  set h := fun j => ofLex (A.orderEmbOfFin hc j) with hh
  have mem : ∀ j, h j ∈ pairs (O := O) g Y := by
    intro j
    have : A.orderEmbOfFin hc j ∈ (pairs (O := O) g Y).map toLex.toEmbedding :=
      orderEmbOfFin_mem A hc j
    rw [mem_map] at this
    obtain ⟨x, hx, e⟩ := this
    have : h j = x := by simp only [hh]; rw [← e]; rfl
    exact this ▸ hx
  refine ⟨h, ⟨fun i j e => ?_, fun i j hij => ?_, fun j => ?_⟩⟩
  · exact (A.orderEmbOfFin hc).injective (ofLex.injective e)
  · have := (A.orderEmbOfFin hc).monotone hij
    rcases Prod.Lex.le_iff.1 this with h1 | ⟨h1, -⟩
    · exact h1.le
    · exact h1.le
  · obtain ⟨⟨c, i⟩, -, e⟩ := mem_image.1 (mem j)
    exact ⟨i, by rw [← e]⟩

/-- Positions of the letters of colour `a`. -/
def apos (w : Fin (n * m) → Fin n) (a : Fin n) : Finset (Fin (n * m)) := univ.filter fun j => w j = a

lemma Valid.card_apos {g : ℕ → Bool} {Y : Fin n → C} {h} (v : Valid O g Y h) (a : Fin n) :
    (apos (fun j => (h j).2) a).card = m := by
  have : (apos (fun j => (h j).2) a).image (fun j => (h j).1)
      = univ.image (O.bins (g a.val) (Y a)) := by
    ext b
    simp only [apos, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi⟩ := v.mem j
      rw [hj] at hi
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := v.surj a i
      exact ⟨j, by rw [hj], by rw [hj]⟩
  have h2 := congrArg card this
  rw [card_image_of_injective _ (O.bins_mono _ _).injective, card_univ, Fintype.card_fin,
    card_image_of_injOn] at h2
  · exact h2
  intro i hi j hj e
  simp only [apos, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hj
  exact v.inj (Prod.ext e (hi.trans hj.symm))

lemma Valid.balanced {g : ℕ → Bool} {Y : Fin n → C} {h} (v : Valid O g Y h) :
    Balanced (n := n) (m := m) fun j => (h j).2 := fun r => v.card_apos r

/-- The number of letters of colour `a` before another letter of bin `β`. -/
lemma Valid.count_before {g : ℕ → Bool} {Y : Fin n → C} {h} (v : Valid O g Y h) (a : Fin n)
    (o : Fin (n * m)) (ho : (h o).2 ≠ a) :
    ∃ ε : ℕ, ε ≤ 1 ∧ (ε = 1 → ∃ i, O.bins (g a.val) (Y a) i = (h o).1) ∧
      ((apos (fun j => (h j).2) a).filter fun j => j < o).card
        = (univ.filter fun i => O.bins (g a.val) (Y a) i < (h o).1).card + ε := by
  set β := (h o).1 with hβ
  set x := O.bins (g a.val) (Y a) with hx
  set A := (apos (fun j => (h j).2) a).filter fun j => j < o with hA
  have memA : ∀ j ∈ A, (h j).2 = a ∧ j < o ∧ (h j).1 ≤ β := by
    intro j hj
    rw [hA, mem_filter, apos, mem_filter] at hj
    exact ⟨hj.1.2, hj.2, v.mono hj.2.le⟩
  set A1 := A.filter fun j => (h j).1 < β with hA1
  set A2 := A.filter fun j => ¬ (h j).1 < β with hA2
  have split : A1.card + A2.card = A.card := card_filter_add_card_filter_not _
  have c1 : A1.card = (univ.filter fun i => x i < β).card := by
    have img : A1.image (fun j => (h j).1) = (univ.filter fun i => x i < β).image x := by
      ext b
      rw [mem_image, mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [hA1, mem_filter] at hj
        obtain ⟨i, hi⟩ := v.mem j
        rw [(memA j hj.1).1] at hi
        exact ⟨i, mem_filter.2 ⟨mem_univ _, by rw [hx, hi]; exact hj.2⟩, hi⟩
      · rintro ⟨i, hi, rfl⟩
        rw [mem_filter] at hi
        obtain ⟨j, hj⟩ := v.surj a i
        have hj1 : (h j).1 = x i := by rw [hj]
        have hj2 : (h j).2 = a := by rw [hj]
        have hjo : j < o := by
          by_contra hc
          have := v.mono (not_lt.1 hc)
          simp only [← hβ, hj1] at this
          exact absurd hi.2 (not_lt.2 this)
        refine ⟨j, ?_, hj1⟩
        rw [hA1, mem_filter, hA, mem_filter, apos, mem_filter]
        exact ⟨⟨⟨mem_univ _, hj2⟩, hjo⟩, hj1 ▸ hi.2⟩
    have h2 := congrArg card img
    rw [card_image_of_injective _ (O.bins_mono _ _).injective, card_image_of_injOn] at h2
    · exact h2
    intro i hi j hj e
    have hi' := (memA i (mem_filter.1 hi).1).1
    have hj' := (memA j (mem_filter.1 hj).1).1
    exact v.inj (Prod.ext e (hi'.trans hj'.symm))
  have eqβ : ∀ j ∈ A2, (h j).2 = a ∧ (h j).1 = β := by
    intro j hj
    rw [hA2, mem_filter] at hj
    exact ⟨(memA j hj.1).1, le_antisymm (memA j hj.1).2.2 (not_lt.1 hj.2)⟩
  refine ⟨A2.card, ?_, fun h1 => ?_, by omega⟩
  · refine card_le_one.2 fun i hi j hj => v.inj (Prod.ext ?_ ?_)
    · rw [(eqβ i hi).2, (eqβ j hj).2]
    · rw [(eqβ i hi).1, (eqβ j hj).1]
  · obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < A2.card)
    obtain ⟨i, hi⟩ := v.mem j
    rw [(eqβ j hj).1, (eqβ j hj).2] at hi
    exact ⟨i, hi⟩

/-! ## One step -/

section Step

variable {g g' : ℕ → Bool} {Y : Fin n → C} {h : Fin (n * m) → ℤ × Fin n} (v : Valid O g Y h)
  (a : Fin n)

/-- Positions of the surviving letters. -/
def spos (h : Fin (n * m) → ℤ × Fin n) (a : Fin n) : Finset (Fin (n * m)) :=
  (apos (fun j => (h j).2) a)ᶜ

lemma mem_spos {j : Fin (n * m)} : j ∈ spos h a ↔ (h j).2 ≠ a := by simp [spos, apos]

include v in
lemma card_spos : (spos h a).card = n * m - m := by
  rw [spos, card_compl, v.card_apos, Fintype.card_fin]

/-- The surviving letters, from left to right. -/
noncomputable def surv' (k : Fin (n * m - m)) : ℤ × Fin n :=
  h ((spos h a).orderEmbOfFin (card_spos v a) k)

lemma surv'_ne (k : Fin (n * m - m)) : (surv' v a k).2 ≠ a :=
  (mem_spos a).1 (orderEmbOfFin_mem _ (card_spos v a) k)

lemma surv'_mono : Monotone fun k => (surv' v a k).1 := fun _ _ hij =>
  v.mono (((spos h a).orderEmbOfFin (card_spos v a)).monotone hij)

lemma surv'_inj : Function.Injective (surv' v a) := fun _ _ e =>
  ((spos h a).orderEmbOfFin (card_spos v a)).injective (v.inj e)

/-- Number of survivors in bin `b`. -/
noncomputable def inbin (b : ℤ) : ℕ := (univ.filter fun k => (surv' v a k).1 = b).card

noncomputable def below (b : ℤ) : ℕ := (univ.filter fun k => (surv' v a k).1 < b).card

lemma below_add_inbin_le (b : ℤ) : below v a b + inbin v a b ≤ n * m - m := by
  unfold below inbin
  rw [← card_union_of_disjoint]
  · exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  · exact disjoint_filter.2 fun k _ h1 h2 => by omega

variable (y : Fin m → ℤ) (gp : Fin m → ℕ)

/-- Number of survivors before the `i`-th new letter. -/
noncomputable def before (i : Fin m) : ℕ := below v a (y i) + gp i

variable (hy : StrictMono y) (hg : ∀ i, gp i ≤ inbin v a (y i))

include hg in
lemma before_le (i : Fin m) : before v a y gp i ≤ n * m - m :=
  (Nat.add_le_add_left (hg i) _).trans (below_add_inbin_le v a _)

include hy hg in
lemma before_mono : Monotone (before v a y gp) := by
  intro i j hij
  rcases hij.lt_or_eq with h1 | h1
  swap
  · rw [h1]
  have h2 := hy h1
  have : below v a (y i) + inbin v a (y i) ≤ below v a (y j) := by
    unfold below inbin
    rw [← card_union_of_disjoint]
    · refine card_le_card fun k hk => ?_
      rw [mem_union, mem_filter, mem_filter] at hk
      rw [mem_filter]
      rcases hk with ⟨-, hk⟩ | ⟨-, hk⟩ <;> exact ⟨mem_univ _, by omega⟩
    · exact disjoint_filter.2 fun k _ h1 h2 => by omega
  unfold before
  have := hg i
  omega

include hg in
lemma pos_lt (i : Fin m) : before v a y gp i + i.val < n * m := by
  have h1 := before_le v a y gp hg i
  have h2 := i.isLt
  have h3 : m ≤ n * m := Nat.le_mul_of_pos_left m a.pos
  omega

/-- Positions of the new letters. -/
noncomputable def npos (i : Fin m) : Fin (n * m) := ⟨before v a y gp i + i.val, pos_lt v a y gp hg i⟩

include hy in
lemma npos_strictMono : StrictMono (npos v a y gp hg) := fun i j hij => by
  have := before_mono v a y gp hy hg hij.le
  rw [Fin.lt_def] at hij ⊢
  simp only [npos]
  omega

noncomputable def newset : Finset (Fin (n * m)) := univ.image (npos v a y gp hg)

include hy in
lemma card_newset : (newset v a y gp hg).card = m := by
  unfold newset
  rw [card_image_of_injective _ (npos_strictMono v a y gp hy hg).injective, card_univ,
    Fintype.card_fin]

include hy in
lemma card_oldcompl : (newset v a y gp hg)ᶜ.card = n * m - m := by
  rw [card_compl, card_newset v a y gp hy hg, Fintype.card_fin]

/-- The new hidden word. -/
noncomputable def newword (j : Fin (n * m)) : ℤ × Fin n :=
  if hj : j ∈ newset v a y gp hg then
    (y (((newset v a y gp hg).orderIsoOfFin (card_newset v a y gp hy hg)).symm ⟨j, hj⟩), a)
  else surv' v a (((newset v a y gp hg)ᶜ.orderIsoOfFin (card_oldcompl v a y gp hy hg)).symm
    ⟨j, mem_compl.2 hj⟩)

lemma newword_npos (i : Fin m) : newword v a y gp hy hg (npos v a y gp hg i) = (y i, a) := by
  have hmem : npos v a y gp hg i ∈ newset v a y gp hg := mem_image_of_mem _ (mem_univ _)
  have e : (newset v a y gp hg).orderEmbOfFin (card_newset v a y gp hy hg) i
      = npos v a y gp hg i := by
    have := orderEmbOfFin_unique (card_newset v a y gp hy hg) (f := npos v a y gp hg)
      (fun i => mem_image_of_mem _ (mem_univ _)) (npos_strictMono v a y gp hy hg)
    exact (congrFun this i).symm
  unfold newword
  rw [dif_pos hmem]
  have : ((newset v a y gp hg).orderIsoOfFin (card_newset v a y gp hy hg)).symm
      ⟨npos v a y gp hg i, hmem⟩ = i := by
    rw [OrderIso.symm_apply_eq]
    exact Subtype.ext (by rw [coe_orderIsoOfFin_apply, e])
  rw [this]

lemma newword_surv (k : Fin (n * m - m)) :
    newword v a y gp hy hg
      ((newset v a y gp hg)ᶜ.orderEmbOfFin (card_oldcompl v a y gp hy hg) k) = surv' v a k := by
  set q := (newset v a y gp hg)ᶜ.orderEmbOfFin (card_oldcompl v a y gp hy hg) k with hq
  have hmem : q ∈ (newset v a y gp hg)ᶜ := orderEmbOfFin_mem _ _ _
  unfold newword
  rw [dif_neg (mem_compl.1 hmem)]
  congr 1
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (by rw [coe_orderIsoOfFin_apply])

/-- A survivor precedes the `i`-th new letter iff its rank is below `before i`. -/
lemma surv_lt_npos (i : Fin m) (k : Fin (n * m - m)) :
    (newset v a y gp hg)ᶜ.orderEmbOfFin (card_oldcompl v a y gp hy hg) k < npos v a y gp hg i
      ↔ k.val < before v a y gp i := by
  set A := (newset v a y gp hg)ᶜ with hA
  set q := A.orderEmbOfFin (card_oldcompl v a y gp hy hg) with hq
  have cnt : (A.filter fun x => x < npos v a y gp hg i).card = before v a y gp i := by
    have h1 := card_filter_lt_add_compl (newset v a y gp hg) (npos v a y gp hg i)
    have h2 : ((newset v a y gp hg).filter fun x => x < npos v a y gp hg i)
        = (Iio i).image (npos v a y gp hg) := by
      ext x
      simp only [newset, mem_filter, mem_image, mem_univ, true_and, mem_Iio]
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩
        exact ⟨j, (npos_strictMono v a y gp hy hg).lt_iff_lt.1 hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, rfl⟩, npos_strictMono v a y gp hy hg hj⟩
    rw [h2, card_image_of_injective _ (npos_strictMono v a y gp hy hg).injective, Fin.card_Iio,
      ← hA] at h1
    have h3 : (npos v a y gp hg i).val = before v a y gp i + i.val := rfl
    omega
  have img : (univ.filter fun k => q k < npos v a y gp hg i).card = before v a y gp i := by
    rw [← cnt, ← card_image_of_injective _ q.injective]
    congr 1
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, hk⟩
    · rintro ⟨hx, hlt⟩
      obtain ⟨k, rfl⟩ : x ∈ Set.range q := by rw [hq, range_orderEmbOfFin]; exact hx
      exact ⟨k, hlt, rfl⟩
  constructor
  · intro hk
    have : Iic k ⊆ univ.filter fun k => q k < npos v a y gp hg i := fun j hj =>
      mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt (q.monotone (mem_Iic.1 hj)) hk⟩
    have := card_le_card this
    rw [Fin.card_Iic, img] at this
    omega
  · intro hk
    by_contra hc
    have : (univ.filter fun k => q k < npos v a y gp hg i) ⊆ Iio k := by
      intro j hj
      rw [mem_Iio]
      by_contra hjk
      exact hc (lt_of_le_of_lt (q.monotone (not_lt.1 hjk)) (mem_filter.1 hj).2)
    have := card_le_card this
    rw [Fin.card_Iio, img] at this
    omega

end Step

/-- The new word is a hidden word of the new state. -/
lemma valid_newword {g g' : ℕ → Bool} {Y : Fin n → C} {h : Fin (n * m) → ℤ × Fin n}
    (v : Valid O g Y h) (a : Fin n) (c' : C) (gp : Fin m → ℕ)
    (hg' : ∀ c : Fin n, c ≠ a → g' c.val = g c.val) (hga : g' a.val = !g a.val)
    (hy : StrictMono (O.bins (!g a.val) c'))
    (hg : ∀ i, gp i ≤ inbin v a (O.bins (!g a.val) c' i)) :
    Valid O g' (Function.update Y a c') (newword v a (O.bins (!g a.val) c') gp hy hg) := by
  set y := O.bins (!g a.val) c' with hyd
  set W := newword v a y gp hy hg with hW
  set A := (newset v a y gp hg)ᶜ with hA
  set q := A.orderEmbOfFin (card_oldcompl v a y gp hy hg) with hq
  have cases' : ∀ j, (∃ i, j = npos v a y gp hg i) ∨ (∃ k, j = q k) := by
    intro j
    by_cases hj : j ∈ newset v a y gp hg
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hj
      exact Or.inl ⟨i, rfl⟩
    · have : j ∈ Set.range q := by
        rw [hq, range_orderEmbOfFin]; exact mem_compl.2 hj
      obtain ⟨k, hk⟩ := this
      exact Or.inr ⟨k, hk.symm⟩
  have wn : ∀ i, W (npos v a y gp hg i) = (y i, a) := newword_npos v a y gp hy hg
  have ws : ∀ k, W (q k) = surv' v a k := newword_surv v a y gp hy hg
  have nq : ∀ i k, npos v a y gp hg i ≠ q k := by
    intro i k e
    have : q k ∈ A := orderEmbOfFin_mem _ _ _
    rw [← e, hA, mem_compl] at this
    exact this (mem_image_of_mem _ (mem_univ _))
  -- a survivor before (after) a new letter has a smaller (larger) bin
  have le1 : ∀ i k, q k < npos v a y gp hg i → (surv' v a k).1 ≤ y i := by
    intro i k hlt
    have h1 := (surv_lt_npos v a y gp hy hg i k).1 hlt
    have h2 : (univ.filter fun k => (surv' v a k).1 ≤ y i).card
        = below v a (y i) + inbin v a (y i) := by
      unfold below inbin
      rw [← card_union_of_disjoint, ← filter_or]
      · congr 1
        ext j; simp [le_iff_lt_or_eq]
      · exact disjoint_filter.2 fun k _ h1 h2 => by omega
    refine (lt_card_filter_iff (surv'_mono v a) (fun b => b ≤ y i)
      (fun _ _ h1 h2 => h1.trans h2) k).1 ?_
    have := hg i
    rw [h2]; unfold before at h1; omega
  have le2 : ∀ i k, npos v a y gp hg i < q k → y i ≤ (surv' v a k).1 := by
    intro i k hlt
    have h1 : ¬ k.val < before v a y gp i := fun hc =>
      lt_asymm hlt ((surv_lt_npos v a y gp hy hg i k).2 hc)
    refine not_lt.1 fun hc => h1 ?_
    have := (lt_card_filter_iff (surv'_mono v a) (fun b => b < y i)
      (fun _ _ h1 h2 => lt_of_le_of_lt h1 h2) k).2 hc
    unfold before below
    omega
  refine ⟨fun j j' e => ?_, fun j j' hjj => ?_, fun j => ?_⟩
  · rcases cases' j with ⟨i, rfl⟩ | ⟨k, rfl⟩ <;> rcases cases' j' with ⟨i', rfl⟩ | ⟨k', rfl⟩
    · rw [wn, wn] at e
      rw [hy.injective (Prod.mk.inj e).1]
    · rw [wn, ws] at e
      exact absurd (congrArg Prod.snd e).symm (surv'_ne v a k')
    · rw [ws, wn] at e
      exact absurd (congrArg Prod.snd e) (surv'_ne v a k)
    · rw [ws, ws] at e
      rw [surv'_inj v a e]
  · rcases hjj.lt_or_eq with hlt | heq
    swap
    · rw [heq]
    show (W j).1 ≤ (W j').1
    rcases cases' j with ⟨i, rfl⟩ | ⟨k, rfl⟩ <;> rcases cases' j' with ⟨i', rfl⟩ | ⟨k', rfl⟩
    · rw [wn, wn]
      exact (hy ((npos_strictMono v a y gp hy hg).lt_iff_lt.1 hlt)).le
    · rw [wn, ws]; exact le2 _ _ hlt
    · rw [ws, wn]; exact le1 _ _ hlt
    · rw [ws, ws]; exact surv'_mono v a (q.lt_iff_lt.1 hlt).le
  · rcases cases' j with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · rw [wn]
      refine ⟨i, ?_⟩
      simp only [Function.update_self, hga, hyd]
    · rw [ws]
      obtain ⟨i, hi⟩ := v.mem ((spos h a).orderEmbOfFin (card_spos v a) k)
      have hne := surv'_ne v a k
      refine ⟨i, ?_⟩
      rw [Function.update_of_ne hne, hg' _ hne]
      exact hi

/-- The step of the observed words is legal. -/
lemma legal_newword {g g' : ℕ → Bool} {Y : Fin n → C} {h : Fin (n * m) → ℤ × Fin n}
    (v : Valid O g Y h) (a : Fin n) (c' : C) (gp : Fin m → ℕ)
    (hg' : ∀ c : Fin n, c ≠ a → g' c.val = g c.val) (hga : g' a.val = !g a.val)
    (y : Fin m → ℤ) (hyd : y = O.bins (!g a.val) c') (hy : StrictMono y)
    (hg : ∀ i, gp i ≤ inbin v a (y i))
    (hP : 0 < O.P (g a.val) (Y a) c') :
    LegalStep (g a.val) a.val (fun j => (h j).2)
      (fun j => (newword v a y gp hy hg j).2) := by
  have v' : Valid O g' (Function.update Y a c') (newword v a y gp hy hg) := by
    subst hyd
    exact valid_newword v a c' gp hg' hga hy hg
  set A := (newset v a y gp hg)ᶜ with hA
  set q := A.orderEmbOfFin (card_oldcompl v a y gp hy hg) with hq
  set p := (spos h a).orderEmbOfFin (card_spos v a) with hp
  set f : Fin (n * m) → Fin (n * m) := fun j =>
    if hj : j ∈ spos h a then q (((spos h a).orderIsoOfFin (card_spos v a)).symm ⟨j, hj⟩) else j
    with hf
  have fp : ∀ k, f (p k) = q k := by
    intro k
    have hm : p k ∈ spos h a := orderEmbOfFin_mem _ _ _
    simp only [hf, dif_pos hm]
    congr 1
    rw [OrderIso.symm_apply_eq]
    exact Subtype.ext (by rw [coe_orderIsoOfFin_apply])
  have rank : ∀ j : Fin (n * m), ((h j).2).val ≠ a.val → ∃ k, j = p k := by
    intro j hj
    have : j ∈ Set.range p := by
      rw [hp, range_orderEmbOfFin]
      exact (mem_spos a).2 fun e => hj (by rw [e])
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk.symm⟩
  have ws : ∀ k, newword v a y gp hy hg (q k) = h (p k) := newword_surv v a y gp hy hg
  refine ⟨f, fun j hj => ?_, fun j hj => ?_, fun j hj j' hj' hlt => ?_⟩
  · obtain ⟨k, rfl⟩ := rank j hj
    simp only [fp, ws]
  · obtain ⟨k, rfl⟩ := rank j hj
    rw [fp]
    have hne : (h (p k)).2 ≠ a := surv'_ne v a k
    -- old position
    obtain ⟨ε, ε1, εm, e1⟩ := v.count_before a (p k) hne
    have o1 : (p k).val = k.val + ((apos (fun j => (h j).2) a).filter fun x => x < p k).card := by
      have h1 := card_filter_lt_add_compl (apos (fun j => (h j).2) a) (p k)
      have h2 : ((spos h a).filter fun x => x < p k).card = k.val := card_below (card_spos v a) k
      change _ + ((spos h a).filter fun x => x < p k).card = _ at h1
      omega
    -- new position
    have hne' : (newword v a y gp hy hg (q k)).2 ≠ a := by rw [ws]; exact hne
    obtain ⟨ε', ε1', εm', e2⟩ := v'.count_before a (q k) hne'
    have o2 : (q k).val = k.val
        + ((apos (fun j => (newword v a y gp hy hg j).2) a).filter fun x => x < q k).card := by
      have h1 := card_filter_lt_add_compl (apos (fun j => (newword v a y gp hy hg j).2) a) (q k)
      have h2 : (A.filter fun x => x < q k).card = k.val :=
        card_below (card_oldcompl v a y gp hy hg) k
      have e : (apos (fun j => (newword v a y gp hy hg j).2) a)ᶜ = A := by
        congr 1
        refine (eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          show (newword v a y gp hy hg (npos v a y gp hg i)).2 = a
          rw [newword_npos v a y gp hy hg i]
        · rw [v'.card_apos, card_newset v a y gp hy hg]
      rw [e] at h1
      omega
    rw [ws] at e2
    have εm'' : ε' = 1 → ∃ i, y i = (h (p k)).1 := by
      intro h1
      obtain ⟨i, hi⟩ := εm' h1
      rw [Function.update_self, hga, ← hyd, ws] at hi
      exact ⟨i, hi⟩
    rw [Function.update_self, hga, ← hyd] at e2
    have il := O.interlace _ _ _ hP
    set β := (h (p k)).1 with hβ
    set x := O.bins (g a.val) (Y a) with hx
    have zero : ∀ (e : ℕ) (z : Fin m → ℤ), e ≤ 1 → (e = 1 → ∃ i, z i = β) → (∀ i, z i ≠ β) →
        e = 0 := by
      intro e z h1 h2 h3
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h
      · exact h
      · obtain ⟨i, hi⟩ := h2 h
        exact absurd hi (h3 i)
    cases hs : g a.val
    · have ex : x = O.bins false (Y a) := by rw [hx, hs]
      have ey : y = O.bins true c' := by rw [hyd, hs]; rfl
      simp only [hs, Bool.false_eq_true, if_false] at il
      rw [← ex, ← ey] at il
      rcases interlace_count y x (fun i => (il i).1) (fun i j hij => (il i).2 j hij) β with
        ⟨c1, c2⟩ | ⟨c1, c2⟩
      · have := zero ε x ε1 εm c2
        simp only [Bool.false_eq_true, if_false]
        omega
      · have := zero ε' y ε1' εm'' c2
        simp only [Bool.false_eq_true, if_false]
        omega
    · have ex : x = O.bins true (Y a) := by rw [hx, hs]
      have ey : y = O.bins false c' := by rw [hyd, hs]; rfl
      simp only [hs, if_true] at il
      rw [← ex, ← ey] at il
      rcases interlace_count x y (fun i => (il i).1) (fun i j hij => (il i).2 j hij) β with
        ⟨c1, c2⟩ | ⟨c1, c2⟩
      · have := zero ε' y ε1' εm'' c2
        simp only [if_true]
        omega
      · have := zero ε x ε1 εm c2
        simp only [if_true]
        omega
  · obtain ⟨k, rfl⟩ := rank j hj
    obtain ⟨k', rfl⟩ := rank j' hj'
    rw [fp, fp]
    exact q.strictMono (p.lt_iff_lt.1 hlt)

end RibbonTilings
