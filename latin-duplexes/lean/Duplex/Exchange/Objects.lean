module

public import Duplex.Exchange.Data
public import Duplex.Patch.Collections

@[expose] public section

/-!
# Marks, candidates, exceptional cells and collections

Nothing here depends on a centre. The collection `ent (some (y, r)) i` is fixed by one central letter `y`, the type `r` of the
marks and the layer `i`; its entries determine the other central letter.
-/

namespace Duplex.Exchange
open Finset Scales Patch
open scoped Classical

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ}

namespace Table
variable (B : Table V Cell n)

theorem lab_mem (e : Cell) (t : Fin 3) : B.lab e t ∈ B.A e := B.mem_A.mpr (by rw [B.ty_lab])

theorem eq_lab {v : V} {e : Cell} (h : v ∈ B.A e) : v = B.lab e (B.ty v) := (B.mem_A.mp h).symm

theorem eq_of_ty {v w : V} {e : Cell} (hv : v ∈ B.A e) (hw : w ∈ B.A e) (h : B.ty v = B.ty w) : v = w := by
  rw [B.eq_lab hv, B.eq_lab hw, h]

theorem ty_ne {v w : V} {e : Cell} (hv : v ∈ B.A e) (hw : w ∈ B.A e) (h : v ≠ w) : B.ty v ≠ B.ty w :=
  fun h' => h (B.eq_of_ty hv hw h')

theorem three (e : Cell) : #(B.A e) = 3 := by
  have h : B.A e = univ.image (B.lab e) := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun h => ⟨_, (B.eq_lab h).symm⟩, by rintro ⟨t, rfl⟩; exact B.lab_mem e t⟩
  rw [h, card_image_of_injective _ fun t t' h' => by rw [← B.ty_lab e t, ← B.ty_lab e t', h'], card_univ, Fintype.card_fin]

theorem eq_join {v w : V} {e : Cell} (hv : v ∈ B.A e) (hw : w ∈ B.A e) (h : B.ty v ≠ B.ty w) : e = B.join v w :=
  B.linear _ _ v w (fun h' => h (h' ▸ rfl)) hv hw (B.join_left v w h) (B.join_right v w h)

end Table

noncomputable section

variable {B : Table V Cell n} {E : Exps} (S : Selection B E)

namespace Selection

def gone (i : ℕ) (e : Cell) : Prop := e ∈ S.R i ∨ ¬ Disjoint (B.A e) (S.X i)

/-- The cells which disappear at the layer `i`, and were present at the end of the previous one. -/
def cand (i : ℕ) : Finset Cell := {e | S.gone i e ∧ (∀ j < i, ¬ S.gone j e) ∧ ∀ j, i = j + 1 → e ∈ S.dom j}

/-- The layer at which a cell disappears. -/
def lev (e : Cell) : ℕ := if h : ∃ i, S.gone i e then Nat.find h else 0

/-- The removed letters, and the letters on many cells removed one by one. -/
def marks : Finset V := S.Xs ∪
  univ.filter fun v => ∃ i ≤ S.m, n ^ᵣ (0.50 + E.s i + 2 * E.b) ≤ #{e ∈ S.R i | v ∈ B.A e}

/-- The candidates at the mark `v`. -/
def role (v : V) (i : ℕ) : Finset Cell := {e ∈ S.cand i | B.A e ∩ S.marks = {v}}

/-- The candidates without mark. -/
def free (i : ℕ) : Finset Cell := {e ∈ S.cand i | Disjoint (B.A e) S.marks}

/-- The place at the mark `v` given by the central letter `y`. -/
def plc (v y : V) : Option Cell :=
  if v ∈ S.marks ∧ v ∉ S.X 0 ∧ B.join v y ∉ S.dom S.m then some (B.join v y) else none

variable {S}

theorem lev_eq {i : ℕ} {e : Cell} (h : e ∈ S.cand i) : S.lev e = i := by
  obtain ⟨-, h1, h2, -⟩ := mem_filter.mp h
  have h3 : ∃ i, S.gone i e := ⟨i, h1⟩
  rw [lev, dif_pos h3]
  exact (Nat.find_eq_iff h3).mpr ⟨h1, h2⟩

/-- **Presence.** A cell off the last domain which touches a last centre is a candidate of its layer. -/
theorem demand {f e : Cell} (hf : f ∈ S.F) (ht : ¬ Disjoint (B.A e) (B.A f)) (he : e ∉ S.dom S.m) :
    S.lev e ≤ S.m ∧ e ∈ S.cand (S.lev e) := by
  have h1 : ∃ i ≤ S.m, S.gone i e := by
    by_contra! h
    exact he (S.seen S.m le_rfl f hf e ht fun j hj => by simpa [gone] using h j hj)
  obtain ⟨i, hi, hg⟩ := h1
  have h3 : ∃ i, S.gone i e := ⟨i, hg⟩
  have h4 : S.lev e = Nat.find h3 := dif_pos h3
  have h5 : Nat.find h3 ≤ i := Nat.find_min' h3 hg
  rw [h4]
  refine ⟨h5.trans hi, mem_filter.mpr ⟨mem_univ _, Nat.find_spec h3, fun j hj => Nat.find_min h3 hj, fun j hj => ?_⟩⟩
  exact S.seen j (by omega) f hf e ht fun k hk => by simpa [gone] using Nat.find_min h3 (by omega : k < Nat.find h3)

theorem X_sub {i : ℕ} (hi : i ≤ S.m) : S.X i ⊆ S.Xs := subset_biUnion_of_mem S.X (mem_range.mpr (by omega))

theorem Xs_sub : S.Xs ⊆ S.marks := subset_union_left

theorem cand_off {i : ℕ} (hi : i ≤ S.m) {e : Cell} (h : e ∈ S.cand i) : e ∉ S.dom S.m := fun hd => by
  obtain ⟨-, h1, -⟩ := mem_filter.mp h
  have h2 := S.off i hi e hd
  exact h1.elim h2.1 fun h3 => h3 h2.2

theorem dom_off {e : Cell} (h : e ∈ S.dom S.m) : Disjoint (B.A e) S.Xs := by
  rw [Xs, disjoint_biUnion_right]
  exact fun i hi => (S.off i (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hi)) e h).2

/-- A candidate without letter of `X` was removed alone. -/
theorem cand_R {i : ℕ} {e : Cell} (h : e ∈ S.cand i) (hX : Disjoint (B.A e) (S.X i)) : e ∈ S.R i := by
  obtain ⟨-, h1, -⟩ := mem_filter.mp h
  exact h1.resolve_right (not_not.mpr hX)

theorem mem_role {v : V} {i : ℕ} {e : Cell} : e ∈ S.role v i ↔ e ∈ S.cand i ∧ B.A e ∩ S.marks = {v} := mem_filter

theorem mem_free {i : ℕ} {e : Cell} : e ∈ S.free i ↔ e ∈ S.cand i ∧ Disjoint (B.A e) S.marks := mem_filter

theorem role_mem {v : V} {i : ℕ} {e : Cell} (h : e ∈ S.role v i) : v ∈ B.A e ∧ v ∈ S.marks :=
  mem_inter.mp ((mem_role.mp h).2 ▸ mem_singleton_self v)

theorem role_sub {v : V} {i : ℕ} {e : Cell} (h : e ∈ S.role v i) {T : Finset V} (hT : T ⊆ S.marks) : B.A e ∩ T ⊆ {v} :=
  (mem_role.mp h).2 ▸ inter_subset_inter_left hT

theorem role_X₀ {v : V} {i : ℕ} {e : Cell} (h : e ∈ S.role v i) (hv : v ∉ S.X 0) : Disjoint (B.A e) (S.X 0) := by
  rw [disjoint_left]
  intro w hw hw'
  have h1 := role_sub h ((X_sub (Nat.zero_le _)).trans Xs_sub) (mem_inter.mpr ⟨hw, hw'⟩)
  exact hv (mem_singleton.mp h1 ▸ hw')

theorem plc_some {v y : V} {e : Cell} (h : S.plc v y = some e) :
    v ∈ S.marks ∧ v ∉ S.X 0 ∧ e ∉ S.dom S.m ∧ e = B.join v y := by
  unfold plc at h
  split_ifs at h with h1
  obtain rfl := Option.some.inj h
  exact ⟨h1.1, h1.2.1, h1.2.2, rfl⟩

theorem plc_none {v y : V} (hv : v ∈ S.marks) (hv' : v ∉ S.X 0) (h : S.plc v y = none) : B.join v y ∈ S.dom S.m := by
  unfold plc at h
  split_ifs at h with h1
  by_contra h2
  exact h1 ⟨hv, hv', h2⟩

end Selection

/-- Number of cells required in a box. -/
def size (E : Exps) (n i : ℕ) : ℕ := ⌈room E n i⌉₊

theorem size_pos {E : Exps} {n : ℕ} {η Q : ℝ} (h : Large η Q n) (i : ℕ) : 0 < size E n i := Nat.ceil_pos.mpr (h.pos _)

variable {S} {G : Type} [AddCommGroup G] (g : Grid S G)

namespace Grid

def site : Site V Cell G where
  A := B.A
  C := S.dom S.m
  marks := S.marks
  X := S.Xs
  X₀ := S.X 0
  a := g.a
  c := g.c
  gauge := g.gauge

/-- The candidates of a role whose box has few candidates. -/
def exc (v : V) (i : ℕ) : Finset Cell :=
  {e ∈ S.role v i | #{e' ∈ S.role v i | g.box i (g.site.sig e') = g.box i (g.site.sig e)} < size E n i}

/-- Index of a collection: the cells without mark, or a central letter and the type of the marks. -/
abbrev Index (V : Type) := Option (V × Fin 3)

/-- **The collections.** The support of an entry of a role is empty, or normal and of a later layer. -/
def ent : Index V → ℕ → Finset Cell
  | none, i => S.free i
  | some (y, r), i => {e | ∃ v, v ∉ S.X 0 ∧ B.ty v = r ∧ r ≠ B.ty y ∧ e ∈ g.exc v i ∧
      ∀ e', S.plc v y = some e' → ∃ i' ≤ S.m, i < i' ∧ e' ∈ S.role v i' ∧ e' ∉ g.exc v i'}

/-- Value of an entry: its signature minus the one of its support. -/
def val : Index V → Cell → G
  | none, e => g.site.sig e
  | some (y, _), e => g.site.sig e - ∑ v ∈ B.A e ∩ S.marks, g.site.osig (S.plc v y)

def key (κ : Index V) (i : ℕ) (e : Cell) : Fin (g.M i) := g.box i (g.val κ e)

abbrev Rare (κ : Index V) (i : ℕ) (e : Cell) : Prop := Scarce B.A (g.ent κ i) (g.key κ i) (size E n i) e

def piv (κ : Index V) (i : ℕ) (e : Cell) : Option V := pick B.A (g.ent κ i) (g.key κ i) (size E n i) e

/-- The value of the entry is close to sums of values, off any list of letters. -/
def Summable (κ : Index V) (e : Cell) : Prop := ∀ W : Finset V, (#W : ℝ) ≤ n ^ᵣ (54 * E.s₀) →
  ∃ J ⊆ g.ent κ 0, (#J : ℝ) ≤ n ^ᵣ (36 * E.s₀) ∧ (∀ e ∈ J, Disjoint (B.A e) W) ∧
    (J : Set Cell).PairwiseDisjoint B.A ∧ ∑ e' ∈ J, g.val κ e' - g.val κ e ∈ g.gauge.ball (err E n 0)

/-- The entries which no demand may use. This set is fixed with the collection. -/
def defect (κ : Index V) (i : ℕ) : Finset Cell := {e ∈ g.ent κ i | g.Rare κ i e ∧ ¬ (i = 0 ∧ g.Summable κ e)}

variable {g}

theorem exc_sub {v : V} {i : ℕ} : g.exc v i ⊆ S.role v i := filter_subset _ _

theorem ent_cand {κ : Index V} {i : ℕ} {e : Cell} (h : e ∈ g.ent κ i) : e ∈ S.cand i := by
  rcases κ with _ | ⟨y, r⟩
  · exact (Selection.mem_free.mp h).1
  · obtain ⟨-, v, -, -, -, h1, -⟩ := mem_filter.mp h
    exact (Selection.mem_role.mp (exc_sub h1)).1

theorem ent_X₀ {κ : Index V} {i : ℕ} {e : Cell} (h : e ∈ g.ent κ i) : Disjoint (B.A e) (S.X 0) := by
  rcases κ with _ | ⟨y, r⟩
  · exact (Selection.mem_free.mp h).2.mono_right ((Selection.X_sub (Nat.zero_le _)).trans Selection.Xs_sub)
  · obtain ⟨-, v, h0, -, -, h1, -⟩ := mem_filter.mp h
    exact Selection.role_X₀ (exc_sub h1) h0

/-- At the entries of one mark, the value is the signature minus a fixed element. -/
theorem val_role {y v : V} {r : Fin 3} {i : ℕ} {e : Cell} (h : e ∈ S.role v i) :
    g.val (some (y, r)) e = g.site.sig e - g.site.osig (S.plc v y) := by
  rw [val, (Selection.mem_role.mp h).2, sum_singleton]

end Grid

end

end Duplex.Exchange
