module

public import Mathlib

@[expose] public section

/-!
# The local lemma for replacements

`exists_good`. Configurations are functions `V → C` in a finite set `Ω`; an action replaces the local state
`bef` on its support by `aft`. No tree and no count of plane forms is used: the witness of a step is the
heap of the retained actions, `(depth, action)` pairs, and the sum over heaps is bounded layer by layer.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Landmarks

open Finset

noncomputable section

variable {V C A : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype A]
  [DecidableEq A]

/-- The data of the lemma. -/
structure Sys (V C A : Type*) where
  Om : Finset (V → C)
  supp : A → Finset V
  idx : A → V
  bef : A → V → C
  aft : A → V → C

variable (S : Sys V C A)

def app (a : A) (w : V → C) : Prop := ∀ v ∈ S.supp a, w v = S.bef a v

def act (a : A) (w : V → C) : V → C := fun v => if v ∈ S.supp a then S.aft a v else w v

def undo (a : A) (z : V → C) : V → C := fun v => if v ∈ S.supp a then S.bef a v else z v

/-- `z` is the result of `a` on some configuration of `Ω`. -/
def Img (a : A) (z : V → C) : Prop := (∀ v ∈ S.supp a, z v = S.aft a v) ∧ undo S a z ∈ S.Om

def Meets (a b : A) : Prop := ¬ Disjoint (S.supp a) (S.supp b)

lemma undo_act {a : A} {w : V → C} (h : app S a w) : undo S a (act S a w) = w := by
  funext v
  unfold undo act
  by_cases hv : v ∈ S.supp a
  · rw [if_pos hv, h v hv]
  · rw [if_neg hv, if_neg hv]

/-! ## Heaps and their realizations -/

/-- A heap: actions with a depth. -/
abbrev Heap (A : Type*) := Finset (ℕ × A)

/-- `x` may be applied first: no element of the heap of larger depth meets it. -/
def First (H : Heap A) (x : ℕ × A) : Prop := x ∈ H ∧ ∀ y ∈ H, Meets S y.2 x.2 → y.1 ≤ x.1

/-- Elements of the same depth have disjoint supports. -/
def Flat (H : Heap A) : Prop := ∀ x ∈ H, ∀ y ∈ H, x.1 = y.1 → x ≠ y → ¬ Meets S x.2 y.2

/-- The heap, applied to `w`, gives `z`. -/
inductive Real : Heap A → (V → C) → (V → C) → Prop
  | nil (w) : Real ∅ w w
  | cons {H w z} (x : ℕ × A) (hx : First S H x) (ha : app S x.2 w) (hw : act S x.2 w ∈ S.Om)
      (h : Real (H.erase x) (act S x.2 w) z) : Real H w z

variable {S}

lemma Flat.mono {H K : Heap A} (h : Flat S H) (hk : K ⊆ H) : Flat S K :=
  fun x hx y hy => h x (hk hx) y (hk hy)

lemma not_meets_iff {a b : A} : ¬ Meets S a b ↔ Disjoint (S.supp a) (S.supp b) := not_not

lemma Meets.symm {a b : A} (h : Meets S a b) : Meets S b a := fun c => h c.symm

/-- An action disjoint from the whole heap commutes with it. -/
lemma Real.transfer {R : Heap A} {w w' z : V → C} {a : A} (h : Real S R w' z)
    (hd : ∀ y ∈ R, Disjoint (S.supp y.2) (S.supp a)) (e : w' = act S a w) (ha : app S a w)
    (hw : w ∈ S.Om) (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om) :
    Real S R w (undo S a z) ∧ ∀ v ∈ S.supp a, z v = S.aft a v := by
  induction h generalizing w with
  | nil u =>
    subst e
    rw [undo_act S ha]
    exact ⟨Real.nil _, fun v hv => by unfold act; rw [if_pos hv]⟩
  | cons x hx hax hwx h ih =>
    subst e
    have hdx := hd x hx.1
    have happ : app S x.2 w := fun v hv => by
      have := hax v hv
      unfold act at this
      rwa [if_neg (disjoint_left.1 hdx hv)] at this
    have comm : act S x.2 (act S a w) = act S a (act S x.2 w) := by
      funext v
      unfold act
      by_cases h1 : v ∈ S.supp x.2
      · rw [if_pos h1, if_neg (disjoint_left.1 hdx h1), if_pos h1]
      · by_cases h2 : v ∈ S.supp a
        · rw [if_neg h1, if_pos h2, if_pos h2]
        · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
    have ha' : app S a (act S x.2 w) := fun v hv => by
      unfold act
      rw [if_neg (disjoint_right.1 hdx hv)]
      exact ha v hv
    have hw' := hclos x.2 w hw happ
    obtain ⟨h1, h2⟩ := ih (fun y hy => hd y (mem_of_mem_erase hy)) comm ha' hw'
    exact ⟨Real.cons x hx happ hw' h1, h2⟩

lemma Real.eq_of_empty {a b : V → C} (h : Real S ∅ a b) : a = b := by
  generalize he : (∅ : Heap A) = E at h
  cases h with
  | nil => rfl
  | cons x hx => subst he; exact absurd hx.1 (notMem_empty _)

lemma Real.mem_Om {H : Heap A} {w z : V → C} (h : Real S H w z) (hw : w ∈ S.Om) : z ∈ S.Om := by
  induction h with
  | nil => exact hw
  | cons x _ _ hwx _ ih => exact ih hwx

/-- The configuration obtained by undoing a set of disjoint actions. -/
def undoL (S : Sys V C A) (L : Finset A) (z : V → C) : V → C := fun v =>
  if h : ∃ a ∈ L, v ∈ S.supp a then S.bef h.choose v else z v

def Disj (S : Sys V C A) (L : Finset A) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (S.supp a) (S.supp b)

lemma undoL_of_mem {L : Finset A} (hL : Disj S L) {a : A} (ha : a ∈ L) {v : V} (hv : v ∈ S.supp a)
    (z : V → C) : undoL S L z v = S.bef a v := by
  have h : ∃ a ∈ L, v ∈ S.supp a := ⟨a, ha, hv⟩
  unfold undoL
  rw [dif_pos h]
  obtain ⟨hb, hvb⟩ := h.choose_spec
  by_cases e : h.choose = a
  · rw [e]
  · exact absurd hv (disjoint_left.1 (hL _ hb a ha e) hvb)

lemma undoL_of_not {L : Finset A} {v : V} (h : ¬ ∃ a ∈ L, v ∈ S.supp a) (z : V → C) :
    undoL S L z v = z v := dif_neg h

lemma undoL_empty (z : V → C) : undoL S ∅ z = z := by
  funext v; exact undoL_of_not (by simp) z

lemma undoL_insert {L : Finset A} {a : A} (hL : Disj S (insert a L)) (ha : a ∉ L) (z : V → C) :
    undoL S (insert a L) z = undoL S L (undo S a z) := by
  have hL' : Disj S L := fun x hx y hy => hL x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
  funext v
  by_cases h : ∃ b ∈ L, v ∈ S.supp b
  · obtain ⟨b, hb, hv⟩ := h
    rw [undoL_of_mem hL (mem_insert_of_mem hb) hv, undoL_of_mem hL' hb hv]
  · rw [undoL_of_not h]
    unfold undo
    by_cases h2 : v ∈ S.supp a
    · rw [if_pos h2, undoL_of_mem hL (mem_insert_self _ _) h2]
    · rw [if_neg h2, undoL_of_not]
      rintro ⟨b, hb, hv⟩
      rcases mem_insert.1 hb with rfl | hb
      exacts [h2 hv, h ⟨b, hb, hv⟩]

/-- The elements of depth `m`. -/
def layer (H : Heap A) (m : ℕ) : Finset A := (H.filter fun x => x.1 = m).image Prod.snd

lemma mem_layer {H : Heap A} {m : ℕ} {a : A} : a ∈ layer H m ↔ (m, a) ∈ H := by
  unfold layer
  rw [mem_image]
  constructor
  · rintro ⟨⟨k, b⟩, h, rfl⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    change k = m at h2
    exact h2 ▸ h1
  · intro h
    exact ⟨(m, a), mem_filter.2 ⟨h, rfl⟩, rfl⟩

lemma Flat.disj {H : Heap A} (h : Flat S H) (m : ℕ) : Disj S (layer H m) := by
  intro a ha b hb hab
  rw [mem_layer] at ha hb
  exact not_meets_iff.1 (h _ ha _ hb rfl fun e => hab (Prod.mk.inj e).2)

/-- An element of smallest depth can be applied last. -/
lemma Real.peel (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om) {H : Heap A}
    {w z : V → C} (h : Real S H w z) (hw : w ∈ S.Om) (hf : Flat S H) {x : ℕ × A} (hxH : x ∈ H)
    (hm : ∀ y ∈ H, x.1 ≤ y.1) :
    (∀ v ∈ S.supp x.2, z v = S.aft x.2 v) ∧ Real S (H.erase x) w (undo S x.2 z) := by
  induction h with
  | nil u => exact absurd hxH (notMem_empty _)
  | @cons H w z y hy ha hwy h ih =>
    by_cases e : y = x
    · subst e
      have dis : ∀ t ∈ H.erase y, Disjoint (S.supp t.2) (S.supp y.2) := by
        intro t ht
        obtain ⟨hne, ht⟩ := mem_erase.1 ht
        by_contra c
        have h1 := hy.2 t ht c
        have h2 := hm t ht
        exact hf t ht y hy.1 (by omega) hne c
      obtain ⟨t1, t2⟩ := h.transfer dis rfl ha hw hclos
      exact ⟨t2, t1⟩
    · have hx' : x ∈ H.erase y := mem_erase.2 ⟨fun c => e c.symm, hxH⟩
      obtain ⟨i1, i2⟩ := ih hwy (hf.mono (erase_subset _ _)) hx'
        fun t ht => hm t (mem_of_mem_erase ht)
      refine ⟨i1, Real.cons y ⟨mem_erase.2 ⟨e, hy.1⟩,
        fun t ht hmt => hy.2 t (mem_of_mem_erase ht) hmt⟩ ha hwy ?_⟩
      rw [erase_right_comm]; exact i2

/-- `L` can be undone from `z`, in any order. -/
structure Good (S : Sys V C A) (L : Finset A) (z : V → C) : Prop where
  disj : Disj S L
  mem : ∀ K ⊆ L, undoL S K z ∈ S.Om
  aft : ∀ a ∈ L, ∀ v ∈ S.supp a, z v = S.aft a v

lemma Disj.mono {L K : Finset A} (h : Disj S L) (hk : K ⊆ L) : Disj S K :=
  fun a ha b hb => h a (hk ha) b (hk hb)

/-- The lowest layer of a realized heap is good, and what remains is realized. -/
lemma Real.layer_good (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om) {w : V → C}
    (hw : w ∈ S.Om) (m : ℕ) :
    ∀ (K : Finset A) (H : Heap A) (z : V → C), Real S H w z → Flat S H → (∀ x ∈ H, m ≤ x.1) →
      (∀ a ∈ K, (m, a) ∈ H) → Disj S K →
      (∀ a ∈ K, ∀ v ∈ S.supp a, z v = S.aft a v) ∧
        Real S (H \ K.image (Prod.mk m)) w (undoL S K z) := by
  intro K
  induction K using Finset.induction with
  | empty =>
    intro H z h _ _ _ _
    refine ⟨by simp, ?_⟩
    rw [image_empty, sdiff_empty, undoL_empty]; exact h
  | insert a K ha ih =>
    intro H z h hf hm hK hd
    have haH := hK a (mem_insert_self _ _)
    obtain ⟨p1, p2⟩ := h.peel hclos hw hf haH fun y hy => hm y hy
    have dK : Disj S K := hd.mono (subset_insert _ _)
    obtain ⟨i1, i2⟩ := ih (H.erase (m, a)) (undo S a z) p2 (hf.mono (erase_subset _ _))
      (fun x hx => hm x (mem_of_mem_erase hx))
      (fun b hb => mem_erase.2 ⟨fun c => ha ((Prod.mk.inj c).2 ▸ hb),
        hK b (mem_insert_of_mem hb)⟩) dK
    refine ⟨fun b hb v hv => ?_, ?_⟩
    · rcases mem_insert.1 hb with rfl | hb
      · exact p1 v hv
      · have := i1 b hb v hv
        have nv : v ∉ S.supp a := disjoint_left.1
          (hd b (mem_insert_of_mem hb) a (mem_insert_self _ _) fun c => ha (c ▸ hb)) hv
        unfold undo at this
        rwa [if_neg nv] at this
    · rw [undoL_insert hd ha]
      have e : H \ (insert a K).image (Prod.mk m) = (H.erase (m, a)) \ K.image (Prod.mk m) := by
        rw [image_insert, sdiff_insert, erase_sdiff_comm]
      rw [e]; exact i2

/-! ## The heap of a word -/

/-- The elements of `H` that meet `a`. -/
def touching (S : Sys V C A) (a : A) (H : Heap A) : Heap A :=
  open Classical in H.filter fun y => Meets S y.2 a

lemma mem_touching {a : A} {H : Heap A} {y : ℕ × A} : y ∈ touching S a H ↔ y ∈ H ∧ Meets S y.2 a := by
  classical
  unfold touching
  rw [mem_filter]

/-- The heap of the retained actions of a word; its root is the last letter. -/
def heap (S : Sys V C A) : List A → Heap A
  | [] => ∅
  | [a] => {(0, a)}
  | a :: b :: u =>
    if (touching S a (heap S (b :: u))).Nonempty then
      insert ((touching S a (heap S (b :: u))).sup Prod.fst + 1, a) (heap S (b :: u))
    else heap S (b :: u)

lemma heap_cons (a : A) {u : List A} (hu : u ≠ []) :
    heap S (a :: u) = if (touching S a (heap S u)).Nonempty then
      insert ((touching S a (heap S u)).sup Prod.fst + 1, a) (heap S u) else heap S u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons b u => rfl

variable (hidx : ∀ a, S.idx a ∈ S.supp a)

include hidx in
lemma self_meets (a : A) : Meets S a a := fun c => disjoint_left.1 c (hidx a) (hidx a)

/-- The new element of a heap is above everything it meets. -/
lemma lt_new {a : A} {H : Heap A} {y : ℕ × A} (hy : y ∈ H) (h : Meets S y.2 a) :
    y.1 < (touching S a H).sup Prod.fst + 1 :=
  Nat.lt_succ_of_le (le_sup (f := Prod.fst) (mem_touching.2 ⟨hy, h⟩))

/-- Shape of a heap with root `r`. -/
structure Shape (S : Sys V C A) (r : A) (n : ℕ) (H : Heap A) : Prop where
  root : (0, r) ∈ H
  only : ∀ a, (0, a) ∈ H → a = r
  flat : Flat S H
  below : ∀ k a, (k + 1, a) ∈ H → ∃ b, (k, b) ∈ H ∧ Meets S b a
  depth : ∀ x ∈ H, x.1 < n

include hidx in
lemma heap_shape (r : A) (u : List A) : Shape S r (u.length + 1) (heap S (u ++ [r])) := by
  induction u with
  | nil =>
    change Shape S r 1 {(0, r)}
    refine ⟨mem_singleton_self _, fun a h => (Prod.mk.inj (mem_singleton.1 h)).2,
      fun x hx y hy _ hne => ?_, fun k a h => ?_, fun x hx => ?_⟩
    · exact absurd ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm) hne
    · exact absurd (Prod.mk.inj (mem_singleton.1 h)).1 (Nat.succ_ne_zero k)
    · rw [mem_singleton.1 hx]; exact Nat.one_pos
  | cons a u ih =>
    rw [List.cons_append, heap_cons a (by simp), List.length_cons]
    set H := heap S (u ++ [r]) with hH
    split_ifs with ht
    swap
    · exact ⟨ih.root, ih.only, ih.flat, ih.below, fun x hx => (ih.depth x hx).trans (by omega)⟩
    set d := (touching S a H).sup Prod.fst with hd
    obtain ⟨y, hy, hyd⟩ := exists_mem_eq_sup _ ht Prod.fst
    obtain ⟨yH, ym⟩ := mem_touching.1 hy
    have dy : d = y.1 := hyd
    refine ⟨mem_insert_of_mem ih.root, fun b hb => ?_, ?_, fun k b hb => ?_, fun x hx => ?_⟩
    · rcases mem_insert.1 hb with h | h
      · exact absurd (Prod.mk.inj h).1.symm (Nat.succ_ne_zero _)
      · exact ih.only b h
    · intro x hx z hz hxz hne hmeet
      rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hz with rfl | hz
      · exact hne rfl
      · have := lt_new (a := a) hz hmeet.symm
        change d + 1 = z.1 at hxz
        omega
      · have := lt_new (a := a) hx hmeet
        change x.1 = d + 1 at hxz
        omega
      · exact ih.flat x hx z hz hxz hne hmeet
    · rcases mem_insert.1 hb with h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        refine ⟨y.2, mem_insert_of_mem ?_, h2 ▸ ym⟩
        have : k = y.1 := by omega
        rw [this]; exact yH
      · obtain ⟨c, hc, hm⟩ := ih.below k b h
        exact ⟨c, mem_insert_of_mem hc, hm⟩
    · rcases mem_insert.1 hx with rfl | hx
      · have := ih.depth y yH
        change d + 1 < u.length + 1 + 1
        omega
      · exact (ih.depth x hx).trans (by omega)

include hidx in
/-- All the letters with the index of the root are retained. -/
lemma heap_count (r : A) (u : List A) :
    ((heap S (u ++ [r])).filter fun x => S.idx x.2 = S.idx r).card
      = (u ++ [r]).countP fun a => S.idx a = S.idx r := by
  induction u with
  | nil =>
    change ((({(0, r)} : Heap A)).filter fun x => S.idx x.2 = S.idx r).card = _
    rw [filter_singleton, if_pos rfl]
    simp
  | cons a u ih =>
    have sh := heap_shape hidx r u
    rw [List.cons_append, heap_cons a (by simp), List.countP_cons]
    set H := heap S (u ++ [r]) with hH
    by_cases h : S.idx a = S.idx r
    · have ht : (touching S a H).Nonempty := by
        refine ⟨(0, r), mem_touching.2 ⟨sh.root, fun c => ?_⟩⟩
        exact disjoint_left.1 c (hidx r) (h ▸ hidx a)
      rw [if_pos ht, filter_insert, if_pos (show S.idx a = S.idx r from h),
        card_insert_of_notMem, ih]
      · simp [h]
      · intro c
        obtain ⟨c, _⟩ := mem_filter.1 c
        exact lt_irrefl _ (lt_new (a := a) c (self_meets hidx a))
    · have : ((if (touching S a H).Nonempty then
          insert ((touching S a H).sup Prod.fst + 1, a) H else H).filter
            fun x => S.idx x.2 = S.idx r) = H.filter fun x => S.idx x.2 = S.idx r := by
        split_ifs
        · rw [filter_insert, if_neg (show ¬ S.idx a = S.idx r from h)]
        · rfl
      rw [this, ih]
      simp [h]

/-! ## Legal runs -/

/-- `u` is applicable letter after letter from `w`. -/
def Legal (S : Sys V C A) : (V → C) → List A → Prop
  | _, [] => True
  | w, a :: u => app S a w ∧ Legal S (act S a w) u

include hidx in
/-- The heap of a legal run is realized from its initial configuration. -/
lemma legal_real (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om) (r : A) (u : List A) :
    ∀ w ∈ S.Om, Legal S w (u ++ [r]) → ∃ z, Real S (heap S (u ++ [r])) w z := by
  induction u with
  | nil =>
    intro w hw h
    refine ⟨act S r w, Real.cons (0, r) ?_ h.1 (hclos r w hw h.1) ?_⟩
    · exact ⟨mem_singleton_self _, fun y hy _ => by
        change y ∈ ({(0, r)} : Heap A) at hy
        rw [mem_singleton.1 hy]⟩
    · change Real S (({(0, r)} : Heap A).erase (0, r)) (act S r w) (act S r w)
      rw [erase_singleton]
      exact Real.nil _
  | cons a u ih =>
    intro w hw h
    have hw' := hclos a w hw h.1
    obtain ⟨z, hz⟩ := ih (act S a w) hw' h.2
    rw [List.cons_append, heap_cons a (by simp)]
    set H := heap S (u ++ [r]) with hH
    split_ifs with ht
    · refine ⟨z, Real.cons ((touching S a H).sup Prod.fst + 1, a) ⟨mem_insert_self _ _,
        fun y hy hm => ?_⟩ h.1 hw' ?_⟩
      · rcases mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · exact (lt_new (a := a) hy hm).le
      · rw [erase_insert]
        · exact hz
        · exact fun c => lt_irrefl _ (lt_new (a := a) c (self_meets hidx a))
    · refine ⟨undo S a z, (hz.transfer (fun y hy => ?_) rfl h.1 hw hclos).1⟩
      exact not_meets_iff.1 fun c => ht ⟨y, mem_touching.2 ⟨hy, c⟩⟩

/-- The word consumes the prescriptions of `R`: an index present in `R` must be served by the deepest
element containing it. -/
def Cons (S : Sys V C A) : Heap A → List A → Prop
  | R, [] => R = ∅
  | R, a :: u => R = ∅ ∨
      ((∃ k, (k, a) ∈ R ∧ (∀ y ∈ R, S.idx a ∈ S.supp y.2 → y.1 ≤ k) ∧ Cons S (R.erase (k, a)) u) ∨
        ((∀ y ∈ R, S.idx a ∉ S.supp y.2) ∧ Cons S R u))

include hidx in
lemma cons_heap (r : A) (u : List A) : ∀ v, Cons S (heap S (u ++ [r])) (u ++ [r] ++ v) := by
  induction u with
  | nil =>
    intro v
    change Cons S {(0, r)} (r :: v)
    refine Or.inr (Or.inl ⟨0, mem_singleton_self _, fun y hy _ => by rw [mem_singleton.1 hy], ?_⟩)
    rw [erase_singleton]
    cases v <;> simp [Cons]
  | cons a u ih =>
    intro v
    rw [List.cons_append, List.cons_append, heap_cons a (by simp)]
    set H := heap S (u ++ [r]) with hH
    refine Or.inr ?_
    split_ifs with ht
    · refine Or.inl ⟨_, mem_insert_self _ _, fun y hy hv => ?_, ?_⟩
      · rcases mem_insert.1 hy with rfl | hy
        · exact le_rfl
        · exact (lt_new (a := a) hy fun c => disjoint_left.1 c hv (hidx a)).le
      · rw [erase_insert]
        · exact ih v
        · exact fun c => lt_irrefl _ (lt_new (a := a) c (self_meets hidx a))
    · exact Or.inr ⟨fun y hy hv => ht ⟨y, mem_touching.2 ⟨hy,
        fun c => disjoint_left.1 c hv (hidx a)⟩⟩, ih v⟩

/-! ## The random run -/

/-- Expectation of `f` over `T` steps from `w`. -/
def Ex (S : Sys V C A) (kap : (V → C) → A → ℝ) : ℕ → (V → C) → (List A → ℝ) → ℝ
  | 0, _, f => f []
  | T + 1, w, f => ∑ a, kap w a * Ex S kap T (act S a w) fun u => f (a :: u)

/-- **The replacement lemma**. `G` plays the role of `Γ`. -/
theorem exists_good (mu : (V → C) → ℝ) (p : A → ℝ) (kap : (V → C) → A → ℝ) (ind : (V → C) → V)
    (good : (V → C) → Prop) (s : ℕ) (G : ℝ) (hne : S.Om.Nonempty) (mupos : ∀ w ∈ S.Om, 0 < mu w)
    (hidx : ∀ a, S.idx a ∈ S.supp a) (hcard : ∀ a, (S.supp a).card ≤ s) (p0 : ∀ a, 0 ≤ p a)
    (hclos : ∀ b u, u ∈ S.Om → app S b u → act S b u ∈ S.Om)
    (kap0 : ∀ w ∈ S.Om, ¬ good w → ∀ a, 0 ≤ kap w a)
    (kap1 : ∀ w ∈ S.Om, ¬ good w → ∑ a, kap w a = 1)
    (kapS : ∀ w ∈ S.Om, ¬ good w → ∀ a, kap w a ≠ 0 → app S a w ∧ S.idx a = ind w)
    (kapp : ∀ w ∈ S.Om, ¬ good w → ∀ a, kap w a ≤ p a)
    (G0 : 0 ≤ G)
    (hG : ∀ v, ∀ z ∈ S.Om, ∀ F : Finset A, (∀ a ∈ F, v ∈ S.supp a ∧ Img S a z) →
      ∑ a ∈ F, p a * mu (undo S a z) ≤ G * mu z)
    (small : 4 * (s : ℝ) * G < 1) : ∃ w ∈ S.Om, good w := by
  classical
  by_contra hno
  push Not at hno
  -- properties of the expectation
  have mono : ∀ T w, w ∈ S.Om → ∀ f g : List A → ℝ,
      (∀ u, u.length = T → Legal S w u → f u ≤ g u) → Ex S kap T w f ≤ Ex S kap T w g := by
    intro T
    induction T with
    | zero => intro w _ f g h; exact h [] rfl trivial
    | succ T ih =>
      intro w hw f g h
      refine sum_le_sum fun a _ => ?_
      by_cases hk : kap w a = 0
      · simp [hk]
      have ha := (kapS w hw (hno w hw) a hk).1
      refine mul_le_mul_of_nonneg_left (ih _ (hclos a w hw ha) _ _ fun u hu hl => ?_)
        (kap0 w hw (hno w hw) a)
      exact h (a :: u) (by simp [hu]) ⟨ha, hl⟩
  have const : ∀ T w, w ∈ S.Om → ∀ c : ℝ, Ex S kap T w (fun _ => c) = c := by
    intro T
    induction T with
    | zero => intros; rfl
    | succ T ih =>
      intro w hw c
      have : ∀ a, kap w a * Ex S kap T (act S a w) (fun _ => c) = kap w a * c := by
        intro a
        by_cases hk : kap w a = 0
        · simp [hk]
        rw [ih _ (hclos a w hw (kapS w hw (hno w hw) a hk).1)]
      change ∑ a, kap w a * Ex S kap T (act S a w) (fun _ => c) = c
      rw [sum_congr rfl fun a _ => this a, ← sum_mul, kap1 w hw (hno w hw), one_mul]
  have add : ∀ (I : Finset (Heap A)) (T : ℕ) (w : V → C) (f : Heap A → List A → ℝ),
      Ex S kap T w (fun u => ∑ i ∈ I, f i u) = ∑ i ∈ I, Ex S kap T w (f i) := by
    intro I T
    induction T with
    | zero => intros; rfl
    | succ T ih =>
      intro w f
      change ∑ a, kap w a * Ex S kap T (act S a w) (fun u => ∑ i ∈ I, f i (a :: u)) =
        ∑ i ∈ I, ∑ a, kap w a * Ex S kap T (act S a w) (fun u => f i (a :: u))
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [ih (act S a w) (fun i u => f i (a :: u)), mul_sum]
  -- the bound on the consumption of a heap
  have consume : ∀ T w, w ∈ S.Om → ∀ R : Heap A, Flat S R →
      Ex S kap T w (fun u => if Cons S R u then 1 else 0) ≤ ∏ x ∈ R, p x.2 := by
    intro T
    induction T with
    | zero =>
      intro w _ R _
      change (if Cons S R [] then (1 : ℝ) else 0) ≤ _
      split_ifs with h
      · rw [show R = ∅ from h]; simp
      · exact prod_nonneg fun _ _ => p0 _
    | succ T ih =>
      intro w hw R hR
      by_cases hRe : R = ∅
      · have : (fun u : List A => if Cons S R u then (1 : ℝ) else 0) = fun _ => 1 := by
          funext u
          rw [if_pos]
          cases u <;> simp [Cons, hRe]
        rw [this, const _ _ hw, hRe]; simp
      have bad := hno w hw
      by_cases hv : ∃ y ∈ R, ind w ∈ S.supp y.2
      swap
      · push Not at hv
        have step : ∀ a, kap w a * Ex S kap T (act S a w)
            (fun u => if Cons S R (a :: u) then (1 : ℝ) else 0) ≤ kap w a * ∏ x ∈ R, p x.2 := by
          intro a
          by_cases hk : kap w a = 0
          · simp [hk]
          obtain ⟨ha, hi⟩ := kapS w hw bad a hk
          have e : (fun u => if Cons S R (a :: u) then (1 : ℝ) else 0)
              = fun u => if Cons S R u then 1 else 0 := by
            funext u
            refine if_congr ?_ rfl rfl
            constructor
            · rintro (h | ⟨k, hk', _⟩ | ⟨_, h⟩)
              · exact absurd h hRe
              · exact absurd (hi ▸ hidx a) (hv _ hk')
              · exact h
            · exact fun h => Or.inr (Or.inr ⟨fun y hy => hi ▸ hv y hy, h⟩)
          rw [e]
          exact mul_le_mul_of_nonneg_left (ih _ (hclos a w hw ha) R hR) (kap0 w hw bad a)
        refine (sum_le_sum fun a _ => step a).trans (le_of_eq ?_)
        rw [← sum_mul, kap1 w hw bad, one_mul]
      · -- only the deepest element containing the index can be chosen
        obtain ⟨y0, hy0, hmax⟩ := exists_max_image (R.filter fun y => ind w ∈ S.supp y.2) Prod.fst
          (by obtain ⟨y, hy, h⟩ := hv; exact ⟨y, mem_filter.2 ⟨hy, h⟩⟩)
        obtain ⟨y0R, y0v⟩ := mem_filter.1 hy0
        have only : ∀ a, a ≠ y0.2 → kap w a * Ex S kap T (act S a w)
            (fun u => if Cons S R (a :: u) then (1 : ℝ) else 0) = 0 := by
          intro a hne'
          by_cases hk : kap w a = 0
          · simp [hk]
          obtain ⟨ha, hi⟩ := kapS w hw bad a hk
          have e : (fun u => if Cons S R (a :: u) then (1 : ℝ) else 0) = fun _ => 0 := by
            funext u
            rw [if_neg]
            rintro (h | ⟨k, hk', hm, _⟩ | ⟨h, _⟩)
            · exact hRe h
            · have h1 : y0.1 ≤ k := hm y0 y0R (hi ▸ y0v)
              have h2 : k ≤ y0.1 := hmax (k, a) (mem_filter.2 ⟨hk', hi ▸ hidx a⟩)
              have e1 : k = y0.1 := le_antisymm h2 h1
              refine hR (k, a) hk' y0 y0R e1 (fun c => hne' (by rw [← c])) ?_
              exact fun c => disjoint_left.1 c (hidx a) (hi ▸ y0v)
            · exact h y0 y0R (hi ▸ y0v)
          rw [e, const _ _ (hclos a w hw ha), mul_zero]
        change ∑ a, kap w a * Ex S kap T (act S a w)
          (fun u => if Cons S R (a :: u) then (1 : ℝ) else 0) ≤ _
        rw [sum_eq_single y0.2 (fun a _ h => only a h) (fun h => absurd (mem_univ _) h)]
        by_cases hk : kap w y0.2 = 0
        · rw [hk, zero_mul]; exact prod_nonneg fun _ _ => p0 _
        obtain ⟨ha, hi⟩ := kapS w hw bad y0.2 hk
        have hle : Ex S kap T (act S y0.2 w)
            (fun u => if Cons S R (y0.2 :: u) then (1 : ℝ) else 0)
            ≤ ∏ x ∈ R.erase y0, p x.2 := by
          refine le_trans (mono T _ (hclos _ w hw ha) _ _ fun u _ _ => ?_)
            (ih _ (hclos _ w hw ha) (R.erase y0) (hR.mono (erase_subset _ _)))
          by_cases h : Cons S R (y0.2 :: u)
          swap
          · rw [if_neg h]; split_ifs <;> norm_num
          rw [if_pos h, if_pos]
          rcases h with h | ⟨k, hk', hm, h⟩ | ⟨h, _⟩
          · exact absurd h hRe
          · have h1 : y0.1 ≤ k := hm y0 y0R (hi ▸ y0v)
            have h2 : k ≤ y0.1 := hmax (k, y0.2) (mem_filter.2 ⟨hk', hi ▸ hidx y0.2⟩)
            have e1 : (k, y0.2) = y0 := Prod.ext (le_antisymm h2 h1) rfl
            rwa [e1] at h
          · exact absurd (hi ▸ y0v) (h y0 y0R)
        have E0 : 0 ≤ Ex S kap T (act S y0.2 w)
            (fun u => if Cons S R (y0.2 :: u) then (1 : ℝ) else 0) := by
          refine le_trans (le_of_eq (const T _ (hclos _ w hw ha) 0).symm)
            (mono T _ (hclos _ w hw ha) _ _ fun u _ _ => ?_)
          split_ifs <;> norm_num
        refine (mul_le_mul (kapp w hw bad y0.2) hle E0 (p0 _)).trans (le_of_eq ?_)
        exact mul_prod_erase R (fun x => p x.2) y0R
  -- the sum over the layers
  have G2 : (1 + 2 * G) ^ s ≤ 2 := by
    have h1 : (1 + 2 * G) ^ s ≤ Real.exp (2 * G) ^ s := by
      refine pow_le_pow_left₀ (by linarith) ?_ s
      linarith [Real.add_one_le_exp (2 * G)]
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans ?_
    have h2 : (s : ℝ) * (2 * G) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      nlinarith
    have := Real.exp_le_exp.2 h2
    rwa [Real.exp_log two_pos] at this
  have goodOm : ∀ L z, Good S L z → undoL S L z ∈ S.Om := fun L z h => h.mem L Subset.rfl
  -- `F(z, U)`: good sets of actions meeting `U`
  have F : ∀ (U : Finset V) (z : V → C), z ∈ S.Om → ∀ I : Finset (Finset A),
      (∀ L ∈ I, Good S L z ∧ ∀ a ∈ L, ¬ Disjoint (S.supp a) U) →
      ∑ L ∈ I, (∏ a ∈ L, 2 * p a) * mu (undoL S L z) ≤ mu z * (1 + 2 * G) ^ U.card := by
    intro U
    induction U using Finset.induction with
    | empty =>
      intro z hz I hI
      have : I ⊆ {∅} := fun L hL => by
        rw [mem_singleton, eq_empty_iff_forall_notMem]
        exact fun a ha => (hI L hL).2 a ha (disjoint_empty_right _)
      refine (sum_le_sum_of_subset_of_nonneg this fun L hL _ => ?_).trans (le_of_eq ?_)
      · rw [mem_singleton.1 hL, prod_empty, one_mul, undoL_empty]; exact (mupos z hz).le
      · rw [sum_singleton, prod_empty, one_mul, undoL_empty, card_empty, pow_zero, mul_one]
    | insert v U hv ih =>
      intro z hz I hI
      rw [card_insert_of_notMem hv]
      set I0 := I.filter fun L => ¬ ∃ a ∈ L, v ∈ S.supp a with hI0
      set I1 := I.filter fun L => ∃ a ∈ L, v ∈ S.supp a with hI1
      have nn : ∀ L ∈ I, 0 ≤ (∏ a ∈ L, 2 * p a) * mu (undoL S L z) := fun L hL =>
        mul_nonneg (prod_nonneg fun a _ => by linarith [p0 a])
          (mupos _ (goodOm L z (hI L hL).1)).le
      have h0 : ∑ L ∈ I0, (∏ a ∈ L, 2 * p a) * mu (undoL S L z) ≤ mu z * (1 + 2 * G) ^ U.card := by
        refine ih z hz I0 fun L hL => ?_
        obtain ⟨hL, hn⟩ := mem_filter.1 hL
        obtain ⟨g, m⟩ := hI L hL
        refine ⟨g, fun a ha c => m a ha ?_⟩
        rw [disjoint_insert_right]
        exact ⟨fun h => hn ⟨a, ha, h⟩, c⟩
      -- those that contain `v`
      set Fv := univ.filter fun a => v ∈ S.supp a ∧ Img S a z with hFv
      have one : ∀ a ∈ Fv, ∑ L ∈ I1.filter (fun L => a ∈ L),
          (∏ b ∈ L, 2 * p b) * mu (undoL S L z)
          ≤ 2 * p a * (mu (undo S a z) * (1 + 2 * G) ^ U.card) := by
        intro a ha
        obtain ⟨_, av, aim⟩ := mem_filter.1 ha
        set J := I1.filter fun L => a ∈ L with hJ
        have memJ : ∀ L ∈ J, L ∈ I ∧ a ∈ L := fun L hL => by
          obtain ⟨h1, h2⟩ := mem_filter.1 hL
          exact ⟨(mem_filter.1 h1).1, h2⟩
        have val : ∀ L ∈ J, (∏ b ∈ L, 2 * p b) * mu (undoL S L z)
            = 2 * p a * ((∏ b ∈ L.erase a, 2 * p b) * mu (undoL S (L.erase a) (undo S a z))) := by
          intro L hL
          obtain ⟨hLI, haL⟩ := memJ L hL
          have d := (hI L hLI).1.disj
          have e : undoL S L z = undoL S (L.erase a) (undo S a z) := by
            conv_lhs => rw [← insert_erase haL]
            exact undoL_insert (by rwa [insert_erase haL]) (notMem_erase _ _) z
          rw [e, ← mul_prod_erase L (fun b => 2 * p b) haL]
          ring
        rw [sum_congr rfl val, ← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [p0 a])
        have inj : Set.InjOn (fun L : Finset A => L.erase a) J := by
          intro L hL K hK h
          have h1 := (memJ L hL).2
          have h2 := (memJ K hK).2
          rw [← insert_erase h1, ← insert_erase h2]
          exact congrArg (insert a) h
        rw [← sum_image (f := fun L => (∏ b ∈ L, 2 * p b) * mu (undoL S L (undo S a z))) inj]
        refine ih (undo S a z) aim.2 _ fun K hK => ?_
        obtain ⟨L, hL, rfl⟩ := mem_image.1 hK
        obtain ⟨hLI, haL⟩ := memJ L hL
        obtain ⟨g, m⟩ := hI L hLI
        have dis : ∀ b ∈ L.erase a, Disjoint (S.supp b) (S.supp a) := fun b hb =>
          g.disj b (mem_of_mem_erase hb) a haL (ne_of_mem_erase hb)
        refine ⟨⟨g.disj.mono (erase_subset _ _), fun K hK => ?_, fun b hb u hu => ?_⟩,
          fun b hb c => m b (mem_of_mem_erase hb) ?_⟩
        · have haK : a ∉ K := fun c => notMem_erase a L (hK c)
          have sub : insert a K ⊆ L := insert_subset haL (hK.trans (erase_subset _ _))
          rw [← undoL_insert (g.disj.mono sub) haK]
          exact g.mem _ sub
        · unfold undo
          rw [if_neg (disjoint_left.1 (dis b hb) hu)]
          exact g.aft b (mem_of_mem_erase hb) u hu
        · rw [disjoint_insert_right]
          exact ⟨fun h => disjoint_left.1 (dis b hb) h av, c⟩
      have h1 : ∑ L ∈ I1, (∏ a ∈ L, 2 * p a) * mu (undoL S L z)
          ≤ ∑ a ∈ Fv, 2 * p a * (mu (undo S a z) * (1 + 2 * G) ^ U.card) := by
        refine le_trans ?_ (sum_le_sum one)
        simp only [sum_filter (fun L => _ ∈ L)]
        rw [sum_comm]
        refine sum_le_sum fun L hL => ?_
        obtain ⟨hLI, a, haL, hav⟩ := mem_filter.1 hL
        have g := (hI L hLI).1
        have aim : Img S a z := by
          refine ⟨g.aft a haL, ?_⟩
          have e : undoL S {a} z = undo S a z := by
            rw [← insert_empty_eq, undoL_insert (g.disj.mono (by simpa using haL))
              (notMem_empty _), undoL_empty]
          rw [← e]
          exact g.mem _ (by simpa using haL)
        refine le_trans (le_of_eq (if_pos haL).symm)
          (single_le_sum (f := fun a => if a ∈ L then _ else (0 : ℝ)) (fun b _ => ?_)
            (mem_filter.2 ⟨mem_univ a, hav, aim⟩))
        split_ifs
        exacts [nn L hLI, le_rfl]
      have h2 : ∑ a ∈ Fv, p a * mu (undo S a z) ≤ G * mu z :=
        hG v z hz Fv fun a ha => (mem_filter.1 ha).2
      have h3 : ∑ a ∈ Fv, 2 * p a * (mu (undo S a z) * (1 + 2 * G) ^ U.card)
          = 2 * (1 + 2 * G) ^ U.card * ∑ a ∈ Fv, p a * mu (undo S a z) := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring
      have X0 : 0 ≤ (1 + 2 * G) ^ U.card := pow_nonneg (by linarith) _
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (1 + 2 * G) ^ U.card by linarith)
      have split : ∑ L ∈ I, (∏ a ∈ L, 2 * p a) * mu (undoL S L z)
          = ∑ L ∈ I0, (∏ a ∈ L, 2 * p a) * mu (undoL S L z)
            + ∑ L ∈ I1, (∏ a ∈ L, 2 * p a) * mu (undoL S L z) := by
        rw [hI0, hI1, add_comm, sum_filter_add_sum_filter_not]
      rw [split, pow_succ]
      linear_combination h0 + h1 + h3.le + h4
  -- layered heaps below the layer `L`
  set Below : ℕ → Finset A → Heap A → Prop := fun d L H =>
    Flat S H ∧ (∀ x ∈ H, x.1 < d) ∧ (∀ a, (0, a) ∈ H → ∃ b ∈ L, Meets S b a) ∧
      ∀ k a, (k + 1, a) ∈ H → ∃ b, (k, b) ∈ H ∧ Meets S b a with hBelow
  set back : Heap A → (V → C) → Prop := fun H z => ∃ w ∈ S.Om, Real S H w z with hback
  have G1 : ∀ d (z : V → C), z ∈ S.Om → ∀ (L : Finset A) (w : Heap A → V → C)
      (I : Finset (Heap A)), (∀ H ∈ I, Below d L H ∧ w H ∈ S.Om ∧ Real S H (w H) z) →
      (∀ H ∈ I, ∀ H' ∈ I, H = H' → w H = w H') →
      ∑ H ∈ I, (∏ x ∈ H, p x.2) * mu (w H) ≤ mu z * 2 ^ L.card := by
    intro d
    induction d with
    | zero =>
      intro z hz L w I hI _
      have : I ⊆ {∅} := fun H hH => by
        rw [mem_singleton, eq_empty_iff_forall_notMem]
        exact fun x hx => Nat.not_lt_zero _ ((hI H hH).1.2.1 x hx)
      have val : ∀ H ∈ I, (∏ x ∈ H, p x.2) * mu (w H) = mu z := by
        intro H hH
        have e := mem_singleton.1 (this hH)
        have r := (hI H hH).2.2
        rw [e] at r
        have : w ∅ = z := r.eq_of_empty
        rw [e, this, prod_empty, one_mul]
      rw [sum_congr rfl val, sum_const, nsmul_eq_mul]
      have c1 : (I.card : ℝ) ≤ 1 := by
        have := card_le_card this
        rw [card_singleton] at this
        exact_mod_cast this
      have m0 := (mupos z hz).le
      refine (mul_le_of_le_one_left m0 c1).trans (le_mul_of_one_le_right m0 ?_)
      exact one_le_pow₀ one_le_two
    | succ d ih =>
      intro z hz L w I hI _
      -- group by the lowest layer
      set U := L.biUnion S.supp with hU
      have Ucard : U.card ≤ s * L.card := by
        refine card_biUnion_le.trans ?_
        rw [mul_comm]
        exact (sum_le_sum fun a _ => hcard a).trans (by simp)
      set J := I.image fun H => layer H 0 with hJ
      set up : Heap A → Heap A := fun H =>
        (H.filter fun x => x.1 ≠ 0).image fun x => (x.1 - 1, x.2) with hup
      have low : ∀ H ∈ I, Good S (layer H 0) z ∧
          Real S (H.filter fun x => x.1 ≠ 0) (w H) (undoL S (layer H 0) z) := by
        intro H hH
        obtain ⟨b, hw, r⟩ := hI H hH
        have dis := b.1.disj 0
        have gen : ∀ K ⊆ layer H 0, _ := fun K hK =>
          r.layer_good hclos hw 0 K H z b.1 (fun _ _ => Nat.zero_le _)
            (fun a ha => mem_layer.1 (hK ha)) (dis.mono hK)
        refine ⟨⟨dis, fun K hK => (gen K hK).2.mem_Om hw, (gen _ Subset.rfl).1⟩, ?_⟩
        have e : H \ (layer H 0).image (Prod.mk 0) = H.filter fun x => x.1 ≠ 0 := by
          ext ⟨k, a⟩
          rw [mem_sdiff, mem_filter, mem_image]
          refine and_congr_right fun h => ⟨fun c e => ?_, fun c => ?_⟩
          · change k = 0 at e
            exact c ⟨a, mem_layer.2 (e ▸ h), by rw [e]⟩
          · rintro ⟨b', _, e⟩
            exact c (Prod.mk.inj e).1.symm
        rw [← e]
        exact (gen _ Subset.rfl).2
      -- shifting the depths
      have shift : ∀ (R : Heap A) (w' z' : V → C), Real S R w' z' → (∀ x ∈ R, x.1 ≠ 0) →
          Real S (R.image fun x => (x.1 - 1, x.2)) w' z' := by
        intro R w' z' h
        induction h with
        | nil => intro _; exact Real.nil _
        | @cons R w' z' x hx ha hw'' _ ih' =>
          intro h0
          have inj : ∀ y ∈ R, (y.1 - 1, y.2) = (x.1 - 1, x.2) → y = x := by
            intro y hy e
            obtain ⟨e1, e2⟩ := Prod.mk.inj e
            have := h0 y hy
            have := h0 x hx.1
            exact Prod.ext (by omega) e2
          refine Real.cons (x.1 - 1, x.2) ⟨mem_image_of_mem _ hx.1, fun y hy hm => ?_⟩ ha hw'' ?_
          · obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
            have := hx.2 y' hy' hm
            change y'.1 - 1 ≤ x.1 - 1
            omega
          · have e : (R.image fun y => (y.1 - 1, y.2)).erase (x.1 - 1, x.2)
                = (R.erase x).image fun y => (y.1 - 1, y.2) := by
              ext t
              simp only [mem_erase, mem_image]
              constructor
              · rintro ⟨hne', y, hy, rfl⟩
                exact ⟨y, ⟨fun c => hne' (by rw [c]), hy⟩, rfl⟩
              · rintro ⟨y, ⟨hne', hy⟩, rfl⟩
                exact ⟨fun c => hne' (inj y hy c), y, hy, rfl⟩
            rw [e]
            exact ih' fun y hy => h0 y (mem_of_mem_erase hy)
      have mem_up : ∀ H k a, (k, a) ∈ up H ↔ (k + 1, a) ∈ H := by
        intro H k a
        simp only [hup, mem_image, mem_filter]
        constructor
        · rintro ⟨⟨j, b⟩, ⟨h1, h2⟩, e⟩
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          change j ≠ 0 at h2
          change j - 1 = k at e1
          change b = a at e2
          have : j = k + 1 := by omega
          rw [← this, ← e2]; exact h1
        · exact fun h => ⟨(k + 1, a), ⟨h, Nat.succ_ne_zero k⟩, rfl⟩
      have upBelow : ∀ H ∈ I, Below d (layer H 0) (up H) := by
        intro H hH
        obtain ⟨⟨f, depth, _, below⟩, _, _⟩ := hI H hH
        refine ⟨fun x hx y hy e ne' => ?_, fun x hx => ?_, fun a ha => ?_, fun k a ha => ?_⟩
        · obtain ⟨j, a⟩ := x
          obtain ⟨j', b⟩ := y
          change j = j' at e
          exact f (j + 1, a) ((mem_up _ _ _).1 hx) (j' + 1, b) ((mem_up _ _ _).1 hy)
            (by change j + 1 = j' + 1; omega) fun c => ne' (Prod.ext e (Prod.mk.inj c).2)
        · obtain ⟨j, a⟩ := x
          have := depth _ ((mem_up _ _ _).1 hx)
          change j < d
          change j + 1 < d + 1 at this
          omega
        · obtain ⟨b, hb, hm⟩ := below 0 a ((mem_up _ _ _).1 ha)
          exact ⟨b, mem_layer.2 hb, hm⟩
        · obtain ⟨b, hb, hm⟩ := below (k + 1) a ((mem_up _ _ _).1 ha)
          exact ⟨b, (mem_up _ _ _).2 hb, hm⟩
      have prodsplit : ∀ H : Heap A, ∏ x ∈ H, p x.2
          = (∏ a ∈ layer H 0, p a) * ∏ x ∈ up H, p x.2 := by
        intro H
        have e1 : ∏ a ∈ layer H 0, p a = ∏ x ∈ H.filter (fun x => x.1 = 0), p x.2 := by
          unfold layer
          refine prod_image fun x hx y hy e => ?_
          exact Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) e
        have e2 : ∏ x ∈ up H, p x.2 = ∏ x ∈ H.filter (fun x => x.1 ≠ 0), p x.2 := by
          rw [hup]
          refine prod_image fun x hx y hy e => ?_
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          have a := (mem_filter.1 hx).2
          have b := (mem_filter.1 hy).2
          exact Prod.ext (by omega) e2
        rw [e1, e2, prod_filter_mul_prod_filter_not]
      have inner : ∀ K ∈ J, ∑ H ∈ I.filter (fun H => layer H 0 = K), (∏ x ∈ H, p x.2) * mu (w H)
          ≤ (∏ a ∈ K, 2 * p a) * mu (undoL S K z) := by
        intro K hK
        set IK := I.filter fun H => layer H 0 = K with hIK
        obtain ⟨H0, hH0, e0⟩ := mem_image.1 hK
        have gK : Good S K z := e0 ▸ (low H0 hH0).1
        have inj : Set.InjOn up IK := by
          intro H hH H' hH' e
          have h1 := (mem_filter.1 hH).2
          have h2 := (mem_filter.1 hH').2
          ext ⟨k, a⟩
          cases k with
          | zero => rw [← mem_layer, ← mem_layer, h1, h2]
          | succ k => rw [← mem_up, ← mem_up, e]
        have ex : ∀ R ∈ IK.image up, ∃ H ∈ IK, up H = R := fun R hR => mem_image.1 hR
        choose! pre hpre hpre' using ex
        have key := ih (undoL S K z) (goodOm K z gK) K (fun R => w (pre R)) (IK.image up)
          (fun R hR => by
            obtain ⟨hI', hl⟩ := mem_filter.1 (hpre R hR)
            have ub := upBelow _ hI'
            rw [hl, hpre' R hR] at ub
            refine ⟨ub, (hI _ hI').2.1, ?_⟩
            have r := shift _ _ _ (low _ hI').2 fun x hx => (mem_filter.1 hx).2
            rw [hl] at r
            rw [show (((pre R).filter fun x => x.1 ≠ 0).image fun x => (x.1 - 1, x.2)) = R from
              hpre' R hR] at r
            exact r)
          (fun R _ R' _ e => by rw [e])
        have val : ∀ H ∈ IK, (∏ x ∈ H, p x.2) * mu (w H)
            = (∏ a ∈ K, p a) * ((∏ x ∈ up H, p x.2) * mu (w (pre (up H)))) := by
          intro H hH
          have hR : up H ∈ IK.image up := mem_image_of_mem _ hH
          have : pre (up H) = H := inj (hpre _ hR) hH (hpre' _ hR)
          rw [this, prodsplit H, (mem_filter.1 hH).2]
          ring
        rw [sum_congr rfl val, ← mul_sum,
          ← sum_image (f := fun R => (∏ x ∈ R, p x.2) * mu (w (pre R))) inj]
        refine (mul_le_mul_of_nonneg_left key (prod_nonneg fun _ _ => p0 _)).trans (le_of_eq ?_)
        rw [prod_mul_distrib, prod_const]
        ring
      rw [← sum_fiberwise_of_maps_to (s := I) (t := J) (g := fun H => layer H 0)
        fun H hH => mem_image_of_mem _ hH]
      refine (sum_le_sum inner).trans ?_
      refine (F U z hz J fun K hK => ?_).trans ?_
      · obtain ⟨H, hH, rfl⟩ := mem_image.1 hK
        refine ⟨(low H hH).1, fun a ha c => ?_⟩
        obtain ⟨b, hb, hm⟩ := (hI H hH).1.2.2.1 a (mem_layer.1 ha)
        refine hm (Disjoint.mono_left ?_ c.symm)
        exact subset_biUnion_of_mem S.supp hb
      · refine mul_le_mul_of_nonneg_left ?_ (mupos z hz).le
        refine (pow_le_pow_right₀ (by linarith) Ucard).trans ?_
        rw [pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) G2 _
  -- conclusion
  obtain ⟨w0, hw0⟩ := hne
  have Vne : Nonempty V := ⟨ind w0⟩
  have mass0 : 0 < ∑ w ∈ S.Om, mu w := sum_pos mupos ⟨w0, hw0⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * Fintype.card V * G)
  have T0 : 0 < T := by
    have : (0 : ℝ) < T := lt_of_le_of_lt (by positivity) hT
    exact_mod_cast this
  -- the heaps of all the words of length at most `T`
  set Words : Finset (List A) := (Finset.range T).biUnion fun t =>
    (univ : Finset (Fin (t + 1) → A)).image List.ofFn with hWords
  set HH : Finset (Heap A) := Words.image (heap S) with hHH
  have memWords : ∀ u : List A, u ≠ [] → u.length ≤ T → u ∈ Words := by
    intro u hu hl
    have h0 : 0 < u.length := List.length_pos_iff.2 hu
    refine mem_biUnion.2 ⟨u.length - 1, mem_range.2 (by omega), mem_image.2 ?_⟩
    have e : u.length - 1 + 1 = u.length := by omega
    refine ⟨fun i => u[(i : ℕ)]'(by have := i.2; omega), mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [e]
    · intro i h1 h2; exact List.getElem_ofFn h1
  have wordsForm : ∀ H ∈ HH, ∃ (r : A) (u : List A), u.length < T ∧ H = heap S (u ++ [r]) := by
    intro H hH
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hH
    obtain ⟨t, ht, hu⟩ := mem_biUnion.1 hu
    obtain ⟨f, _, rfl⟩ := mem_image.1 hu
    have ne' : List.ofFn f ≠ [] := by simp
    refine ⟨(List.ofFn f).getLast ne', (List.ofFn f).dropLast, ?_,
      by rw [List.dropLast_append_getLast]⟩
    rw [List.length_dropLast, List.length_ofFn]
    have := mem_range.1 ht
    omega
  have run : ∀ w ∈ S.Om, (T : ℝ) ≤ ∑ H ∈ HH,
      (if back' : ∃ z, Real S H w z then ∏ x ∈ H, p x.2 else 0) := by
    intro w hw
    have h1 : ∀ u : List A, u.length = T → Legal S w u →
        (T : ℝ) ≤ ∑ H ∈ HH, if (∃ t < T, heap S (u.take (t + 1)) = H) then 1 else 0 := by
      intro u hu _
      rw [sum_boole]
      have inj : Set.InjOn (fun t => heap S (u.take (t + 1))) (Finset.range T) := by
        have key : ∀ t t', t < t' → t' < T →
            heap S (u.take (t + 1)) ≠ heap S (u.take (t' + 1)) := by
          intro t t' htt ht' e
          have form : ∀ t < T, ∃ r, u.take (t + 1) = u.take t ++ [r] ∧ u[t]? = some r := by
            intro t ht
            have h : t < u.length := by omega
            exact ⟨u[t], (List.take_concat_get' u t h).symm, List.getElem?_eq_getElem h⟩
          obtain ⟨r, e1, g1⟩ := form t (by omega)
          obtain ⟨r', e2, g2⟩ := form t' ht'
          rw [e1, e2] at e
          have s1 := heap_shape hidx r (u.take t)
          have s2 := heap_shape hidx r' (u.take t')
          have rr : r = r' := s2.only r (e ▸ s1.root)
          subst rr
          have c1 := heap_count hidx r (u.take t)
          have c2 := heap_count hidx r (u.take t')
          rw [e, c2, ← e1, ← e2] at c1
          have split : u.take (t' + 1) = u.take (t + 1) ++ (u.take (t' + 1)).drop (t + 1) := by
            conv_lhs => rw [← List.take_append_drop (t + 1) (u.take (t' + 1))]
            rw [List.take_take, min_eq_left (by omega)]
          rw [split, List.countP_append] at c1
          have mem : r ∈ (u.take (t' + 1)).drop (t + 1) := by
            have h : t' < u.length := by omega
            have e3 : (u.take (t' + 1))[t']? = some r := by
              rw [List.getElem?_take_of_lt (by omega), g2]
            refine List.mem_of_getElem? (i := t' - (t + 1)) ?_
            rw [List.getElem?_drop]
            rw [show t + 1 + (t' - (t + 1)) = t' by omega]
            exact e3
          have pos : 0 < ((u.take (t' + 1)).drop (t + 1)).countP
              (fun a => decide (S.idx a = S.idx r)) :=
            List.countP_pos_iff.2 ⟨r, mem, by simp⟩
          omega
        intro a ha b hb e
        simp only [coe_range, Set.mem_Iio] at ha hb
        rcases lt_trichotomy a b with h | h | h
        · exact absurd e (key a b h hb)
        · exact h
        · exact absurd e.symm (key b a h ha)
      have sub : (Finset.range T).image (fun t => heap S (u.take (t + 1)))
          ⊆ HH.filter fun H => ∃ t < T, heap S (u.take (t + 1)) = H := by
        intro H hH
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hH
        have ht' := mem_range.1 ht
        refine mem_filter.2 ⟨mem_image_of_mem _ (memWords _ ?_ ?_), t, ht', rfl⟩
        · rw [Ne, List.take_eq_nil_iff]
          rintro (c | c)
          · omega
          · rw [c] at hu; simp at hu; omega
        · rw [List.length_take]; omega
      have := card_le_card sub
      rw [card_image_of_injOn inj, card_range] at this
      exact_mod_cast this
    refine (le_of_eq (const T w hw (T : ℝ)).symm).trans ((mono T w hw _ _ h1).trans ?_)
    rw [add HH T w fun H u => if (∃ t < T, heap S (u.take (t + 1)) = H) then (1 : ℝ) else 0]
    refine sum_le_sum fun H hH => ?_
    obtain ⟨r, u0, _, eH⟩ := wordsForm H hH
    have flat : Flat S H := eH ▸ (heap_shape hidx r u0).flat
    -- the heap appears in the run only if it is realized and consumed
    have imp : ∀ u : List A, Legal S w u → (∃ t < T, heap S (u.take (t + 1)) = H) →
        u.length = T → (∃ z, Real S H w z) ∧ Cons S H u := by
      rintro u hl ⟨t, ht, e⟩ hu
      have h : t < u.length := by omega
      have e1 : u.take (t + 1) = u.take t ++ [u[t]] := (List.take_concat_get' u t h).symm
      have pre : ∀ (v v' : List A) w, Legal S w (v ++ v') → Legal S w v := by
        intro v
        induction v with
        | nil => intros; trivial
        | cons a v ihv => exact fun v' w h => ⟨h.1, ihv v' _ h.2⟩
      have hl' : Legal S w (u.take t ++ [u[t]]) := by
        rw [← e1]
        exact pre _ (u.drop (t + 1)) w (by rw [List.take_append_drop]; exact hl)
      refine ⟨e ▸ e1 ▸ legal_real hidx hclos _ _ w hw hl', ?_⟩
      have c := cons_heap hidx (u[t]) (u.take t) (u.drop (t + 1))
      rw [← e1, List.take_append_drop, e] at c
      exact c
    by_cases hr : ∃ z, Real S H w z
    · rw [dif_pos hr]
      refine le_trans (mono T w hw _ _ fun u hu hl => ?_) (consume T w hw H flat)
      by_cases c : ∃ t < T, heap S (u.take (t + 1)) = H
      · rw [if_pos c, if_pos (imp u hl c hu).2]
      · rw [if_neg c]; split_ifs <;> norm_num
    · rw [dif_neg hr]
      refine le_trans (mono T w hw _ (fun _ => 0) fun u hu hl => ?_) (const T w hw 0).le
      rw [if_neg fun c => hr (imp u hl c hu).1]
  -- weigh by `mu` and undo from the final configurations
  have total : (T : ℝ) * ∑ w ∈ S.Om, mu w
      ≤ 2 * Fintype.card V * G * ∑ w ∈ S.Om, mu w := by
    have h1 : (T : ℝ) * ∑ w ∈ S.Om, mu w ≤ ∑ H ∈ HH, ∑ w ∈ S.Om,
        (if _h : ∃ z, Real S H w z then (∏ x ∈ H, p x.2) * mu w else 0) := by
      rw [mul_sum, sum_comm]
      refine sum_le_sum fun w hw => ?_
      refine (mul_le_mul_of_nonneg_right (run w hw) (mupos w hw).le).trans (le_of_eq ?_)
      rw [sum_mul]
      exact sum_congr rfl fun H _ => by split_ifs <;> simp
    -- the final configuration determines the initial one
    have uniq : ∀ (H : Heap A) (w w' z : V → C), Real S H w z → Real S H w' z → Flat S H →
        w ∈ S.Om → w' ∈ S.Om → w = w' := by
      intro H
      induction H using Finset.strongInduction with
      | _ H ihH =>
        intro w w' z r r' f hw hw'
        rcases H.eq_empty_or_nonempty with rfl | hne'
        · have triv : ∀ a b : V → C, Real S ∅ a b → a = b := by
            intro a b h
            generalize he : (∅ : Heap A) = E at h
            cases h with
            | nil => rfl
            | cons x hx => subst he; exact absurd hx.1 (notMem_empty _)
          exact (triv _ _ r).trans (triv _ _ r').symm
        · obtain ⟨x, hx, hmin⟩ := exists_min_image H Prod.fst hne'
          exact ihH (H.erase x) (erase_ssubset hx) w w' _ (r.peel hclos hw f hx hmin).2
            (r'.peel hclos hw' f hx hmin).2 (f.mono (erase_subset _ _)) hw hw'
    set Pairs : Finset (Heap A × (V → C)) := (HH ×ˢ S.Om).filter fun q => ∃ z, Real S q.1 q.2 z
      with hPairs
    have ex : ∀ q : Heap A × (V → C), ∃ z, q ∈ Pairs → Real S q.1 q.2 z := by
      intro q
      by_cases h : q ∈ Pairs
      · obtain ⟨z, hz⟩ := (mem_filter.1 h).2
        exact ⟨z, fun _ => hz⟩
      · exact ⟨q.2, fun c => absurd c h⟩
    choose fin hfin using ex
    have memP : ∀ q ∈ Pairs, q.1 ∈ HH ∧ q.2 ∈ S.Om := fun q hq =>
      mem_product.1 (mem_filter.1 hq).1
    have h2 : ∑ H ∈ HH, ∑ w ∈ S.Om,
        (if _h : ∃ z, Real S H w z then (∏ x ∈ H, p x.2) * mu w else 0)
        = ∑ q ∈ Pairs, (∏ x ∈ q.1, p x.2) * mu q.2 := by
      rw [hPairs, sum_filter, sum_product]
      exact sum_congr rfl fun H _ => sum_congr rfl fun w _ => by split_ifs <;> rfl
    have fiber : ∀ (z : V → C), z ∈ S.Om → ∀ r : A,
        ∑ q ∈ Pairs.filter (fun q => fin q = z ∧ (0, r) ∈ q.1), (∏ x ∈ q.1, p x.2) * mu q.2
        ≤ if Img S r z then 2 * (p r * mu (undo S r z)) else 0 := by
      intro z hz r
      set Q := Pairs.filter (fun q => fin q = z ∧ (0, r) ∈ q.1) with hQ
      have data : ∀ q ∈ Q, Real S q.1 q.2 z ∧ q.2 ∈ S.Om ∧ (0, r) ∈ q.1 ∧
          ∃ n, Shape S r n q.1 ∧ n ≤ T := by
        intro q hq
        obtain ⟨hP, e, hr⟩ := mem_filter.1 hq
        have r1 := hfin q hP
        rw [e] at r1
        obtain ⟨hH, hw⟩ := memP q hP
        obtain ⟨r', u, hu, eH⟩ := wordsForm q.1 hH
        have sh := heap_shape hidx r' u
        rw [← eH] at sh
        have : r = r' := sh.only r hr
        subst this
        exact ⟨r1, hw, hr, _, sh, by omega⟩
      rcases Q.eq_empty_or_nonempty with hQe | ⟨q0, hq0⟩
      · rw [hQe, sum_empty]
        split_ifs with h
        · have := (mupos _ h.2).le
          have := p0 r
          positivity
        · exact le_rfl
      have peel0 : ∀ q ∈ Q, (∀ v ∈ S.supp r, z v = S.aft r v) ∧
          Real S (q.1.erase (0, r)) q.2 (undo S r z) := by
        intro q hq
        obtain ⟨r1, hw, hr, n, sh, _⟩ := data q hq
        exact r1.peel hclos hw sh.flat hr fun _ _ => Nat.zero_le _
      have im : Img S r z := by
        obtain ⟨a, b⟩ := peel0 q0 hq0
        exact ⟨a, b.mem_Om (data q0 hq0).2.1⟩
      rw [if_pos im]
      -- shift the depths above the root
      set up : Heap A → Heap A := fun H =>
        (H.filter fun x => x.1 ≠ 0).image fun x => (x.1 - 1, x.2) with hup
      have only0 : ∀ q ∈ Q, q.1.erase (0, r) = q.1.filter fun x => x.1 ≠ 0 := by
        intro q hq
        obtain ⟨_, _, hr, n, sh, _⟩ := data q hq
        ext ⟨k, a⟩
        rw [mem_erase, mem_filter]
        constructor
        · rintro ⟨hne', h⟩
          refine ⟨h, fun c => hne' ?_⟩
          change k = 0 at c
          subst c
          rw [sh.only a h]
        · rintro ⟨h, hk⟩
          exact ⟨fun c => hk (Prod.mk.inj c).1, h⟩
      have mem_up : ∀ H k a, (k, a) ∈ up H ↔ (k + 1, a) ∈ H := by
        intro H k a
        simp only [hup, mem_image, mem_filter]
        constructor
        · rintro ⟨⟨j, b⟩, ⟨h1, h2⟩, e⟩
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          change j ≠ 0 at h2
          change j - 1 = k at e1
          change b = a at e2
          have : j = k + 1 := by omega
          rw [← this, ← e2]; exact h1
        · exact fun h => ⟨(k + 1, a), ⟨h, Nat.succ_ne_zero k⟩, rfl⟩
      have shift : ∀ (R : Heap A) (w' z' : V → C), Real S R w' z' → (∀ x ∈ R, x.1 ≠ 0) →
          Real S (R.image fun x => (x.1 - 1, x.2)) w' z' := by
        intro R w' z' h
        induction h with
        | nil => intro _; exact Real.nil _
        | @cons R w' z' x hx ha hw'' _ ih' =>
          intro h0
          have inj : ∀ y ∈ R, (y.1 - 1, y.2) = (x.1 - 1, x.2) → y = x := by
            intro y hy e
            obtain ⟨e1, e2⟩ := Prod.mk.inj e
            have := h0 y hy
            have := h0 x hx.1
            exact Prod.ext (by omega) e2
          refine Real.cons (x.1 - 1, x.2) ⟨mem_image_of_mem _ hx.1, fun y hy hm => ?_⟩ ha hw'' ?_
          · obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
            have := hx.2 y' hy' hm
            change y'.1 - 1 ≤ x.1 - 1
            omega
          · have e : (R.image fun y => (y.1 - 1, y.2)).erase (x.1 - 1, x.2)
                = (R.erase x).image fun y => (y.1 - 1, y.2) := by
              ext t
              simp only [mem_erase, mem_image]
              constructor
              · rintro ⟨hne', y, hy, rfl⟩
                exact ⟨y, ⟨fun c => hne' (by rw [c]), hy⟩, rfl⟩
              · rintro ⟨y, ⟨hne', hy⟩, rfl⟩
                exact ⟨fun c => hne' (inj y hy c), y, hy, rfl⟩
            rw [e]
            exact ih' fun y hy => h0 y (mem_of_mem_erase hy)
      have inj : Set.InjOn (fun q : Heap A × (V → C) => up q.1) Q := by
        intro q hq q' hq' e
        have eH : q.1 = q'.1 := by
          obtain ⟨_, _, hr, n, sh, _⟩ := data q hq
          obtain ⟨_, _, hr', n', sh', _⟩ := data q' hq'
          ext ⟨k, a⟩
          cases k with
          | zero =>
            constructor
            · intro h; rw [sh.only a h]; exact hr'
            · intro h; rw [sh'.only a h]; exact hr
          | succ k => rw [← mem_up, ← mem_up]; exact iff_of_eq (congrArg (fun R => (k, a) ∈ R) e)
        refine Prod.ext eH ?_
        obtain ⟨r1, hw, _, n, sh, _⟩ := data q hq
        obtain ⟨r2, hw', _⟩ := data q' hq'
        exact uniq _ _ _ _ r1 (eH ▸ r2) sh.flat hw hw'
      have ex : ∀ R ∈ Q.image (fun q => up q.1), ∃ q ∈ Q, up q.1 = R := fun R hR => mem_image.1 hR
      have : Nonempty (Heap A × (V → C)) := ⟨(∅, q0.2)⟩
      choose! pre hpre hpre' using ex
      have key := G1 T (undo S r z) im.2 {r} (fun R => (pre R).2) (Q.image fun q => up q.1)
        (fun R hR => by
          have hq := hpre R hR
          obtain ⟨_, hw, hr, n, sh, hn⟩ := data _ hq
          have up_eq : up (pre R).1 = R := hpre' R hR
          have r' := shift _ _ _ (only0 _ hq ▸ (peel0 _ hq).2) fun x hx => (mem_filter.1 hx).2
          change Real S (up (pre R).1) (pre R).2 (undo S r z) at r'
          rw [up_eq] at r'
          refine ⟨?_, hw, r'⟩
          rw [← up_eq]
          refine ⟨fun x hx y hy e ne' => ?_, fun x hx => ?_, fun a ha => ?_, fun k a ha => ?_⟩
          · obtain ⟨j, a⟩ := x
            obtain ⟨j', b⟩ := y
            change j = j' at e
            exact sh.flat (j + 1, a) ((mem_up _ _ _).1 hx) (j' + 1, b) ((mem_up _ _ _).1 hy)
              (by change j + 1 = j' + 1; omega) fun c => ne' (Prod.ext e (Prod.mk.inj c).2)
          · obtain ⟨j, a⟩ := x
            have := sh.depth _ ((mem_up _ _ _).1 hx)
            change j < T
            change j + 1 < n at this
            omega
          · obtain ⟨b, hb, hm⟩ := sh.below 0 a ((mem_up _ _ _).1 ha)
            exact ⟨r, mem_singleton_self _, sh.only b hb ▸ hm⟩
          · obtain ⟨b, hb, hm⟩ := sh.below (k + 1) a ((mem_up _ _ _).1 ha)
            exact ⟨b, (mem_up _ _ _).2 hb, hm⟩)
        (fun R _ R' _ e => by rw [e])
      have val : ∀ q ∈ Q, (∏ x ∈ q.1, p x.2) * mu q.2
          = p r * ((∏ x ∈ up q.1, p x.2) * mu (pre (up q.1)).2) := by
        intro q hq
        have hR : up q.1 ∈ Q.image (fun q => up q.1) := mem_image_of_mem _ hq
        have : pre (up q.1) = q := inj (hpre _ hR) hq (hpre' _ hR)
        rw [this]
        have hr := (data q hq).2.2.1
        have e2 : ∏ x ∈ up q.1, p x.2 = ∏ x ∈ q.1.erase (0, r), p x.2 := by
          rw [only0 q hq, hup]
          refine prod_image fun x hx y hy e => ?_
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          have a := (mem_filter.1 hx).2
          have b := (mem_filter.1 hy).2
          exact Prod.ext (by omega) e2
        rw [e2, ← mul_prod_erase q.1 (fun x => p x.2) hr]
        ring
      rw [sum_congr rfl val, ← mul_sum,
        ← sum_image (f := fun R => (∏ x ∈ R, p x.2) * mu (pre R).2) inj]
      refine (mul_le_mul_of_nonneg_left key (p0 r)).trans (le_of_eq ?_)
      rw [card_singleton]; ring
    have h3 : ∑ q ∈ Pairs, (∏ x ∈ q.1, p x.2) * mu q.2
        ≤ ∑ z ∈ S.Om, ∑ r : A, if Img S r z then 2 * (p r * mu (undo S r z)) else 0 := by
      have maps : ∀ q ∈ Pairs, fin q ∈ S.Om := fun q hq => (hfin q hq).mem_Om (memP q hq).2
      rw [← sum_fiberwise_of_maps_to maps]
      refine sum_le_sum fun z hz => ?_
      have nn : ∀ q ∈ Pairs, 0 ≤ (∏ x ∈ q.1, p x.2) * mu q.2 := fun q hq =>
        mul_nonneg (prod_nonneg fun _ _ => p0 _) (mupos _ (memP q hq).2).le
      refine le_trans ?_ (sum_le_sum fun r _ => fiber z hz r)
      simp only [← filter_filter, sum_filter (fun q : Heap A × (V → C) => (0, _) ∈ q.1)]
      rw [sum_comm]
      refine sum_le_sum fun q hq => ?_
      have hP := (mem_filter.1 hq).1
      obtain ⟨r, u, _, eH⟩ := wordsForm q.1 (memP q hP).1
      have hr : (0, r) ∈ q.1 := eH ▸ (heap_shape hidx r u).root
      refine le_trans (le_of_eq (if_pos hr).symm)
        (single_le_sum (f := fun r => if (0, r) ∈ q.1 then _ else (0 : ℝ)) (fun b _ => ?_)
          (mem_univ r))
      split_ifs
      exacts [nn q hP, le_rfl]
    have h4 : ∀ z ∈ S.Om, (∑ r : A, if Img S r z then 2 * (p r * mu (undo S r z)) else 0)
        ≤ 2 * Fintype.card V * G * mu z := by
      intro z hz
      have cover : (∑ r : A, if Img S r z then 2 * (p r * mu (undo S r z)) else 0)
          ≤ ∑ v : V, ∑ r ∈ univ.filter (fun r => v ∈ S.supp r ∧ Img S r z),
            2 * (p r * mu (undo S r z)) := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun r _ => ?_
        split_ifs with h
        swap
        · exact sum_nonneg fun v _ => by
            rw [if_neg fun c => h c.2]
        have nn : 0 ≤ 2 * (p r * mu (undo S r z)) := by
          have := (mupos _ h.2).le
          have := p0 r
          positivity
        refine le_trans (le_of_eq (if_pos ⟨hidx r, h⟩).symm)
          (single_le_sum (f := fun v => if v ∈ S.supp r ∧ Img S r z then _ else (0 : ℝ))
            (fun v _ => ?_) (mem_univ (S.idx r)))
        split_ifs
        exacts [nn, le_rfl]
      refine cover.trans ?_
      have : ∀ v : V, ∑ r ∈ univ.filter (fun r => v ∈ S.supp r ∧ Img S r z),
          2 * (p r * mu (undo S r z)) ≤ 2 * (G * mu z) := by
        intro v
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hG v z hz _ fun a ha => (mem_filter.1 ha).2)
          (by norm_num)
      refine (sum_le_sum fun v _ => this v).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]; ring
    refine h1.trans (h2.le.trans (h3.trans ((sum_le_sum h4).trans (le_of_eq ?_))))
    rw [← mul_sum]
  exact absurd (le_of_mul_le_mul_right total mass0) (not_le.2 hT)

end

end Combined.Landmarks
