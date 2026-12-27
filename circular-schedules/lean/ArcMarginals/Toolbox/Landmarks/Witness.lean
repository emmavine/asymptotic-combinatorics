module

public import Mathlib

@[expose] public section

/-!
# The local lemma for replacements

Configurations are functions in a finite set; an action replaces the local state on its support. The witness of a step
is the heap of the retained actions, and the sum over heaps is bounded layer by layer.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Toolbox.Landmarks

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

/-! ## Legal runs -/

/-- `u` is applicable letter after letter from `w`. -/
def Legal (S : Sys V C A) : (V → C) → List A → Prop
  | _, [] => True
  | w, a :: u => app S a w ∧ Legal S (act S a w) u

/-- The word consumes the prescriptions of `R`: an index present in `R` must be served by the deepest
element containing it. -/
def Cons (S : Sys V C A) : Heap A → List A → Prop
  | R, [] => R = ∅
  | R, a :: u => R = ∅ ∨
      ((∃ k, (k, a) ∈ R ∧ (∀ y ∈ R, S.idx a ∈ S.supp y.2 → y.1 ≤ k) ∧ Cons S (R.erase (k, a)) u) ∨
        ((∀ y ∈ R, S.idx a ∉ S.supp y.2) ∧ Cons S R u))

/-! ## The random run -/

/-- Expectation of `f` over `T` steps from `w`. -/
def Ex (S : Sys V C A) (kap : (V → C) → A → ℝ) : ℕ → (V → C) → (List A → ℝ) → ℝ
  | 0, _, f => f []
  | T + 1, w, f => ∑ a, kap w a * Ex S kap T (act S a w) fun u => f (a :: u)

end

end Toolbox.Landmarks
