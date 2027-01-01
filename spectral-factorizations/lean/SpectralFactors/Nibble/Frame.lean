module

public import SpectralFactors.Nibble.Skeleton

@[expose] public section

/-! Regular linear triple systems and their uncovered points. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

/-- Size of a union with a uniform bound on the sizes of its members. -/
lemma union_size {X Y : Type} [DecidableEq Y] (s : Finset X) (F : X → Finset Y) (k : ℕ)
    (h : ∀ i ∈ s, (F i).card ≤ k) : (s.biUnion F).card ≤ s.card * k := by
  refine card_biUnion_le.trans ?_
  exact (sum_le_sum h).trans_eq (by simp)

/-- Double count the incidences inside a fixed set of points. -/
lemma incidence {X Y : Type} (s : Finset X) (t : Finset Y) (F : X → Finset Y) :
    ∑ i ∈ s, (t ∩ F i).card = ∑ j ∈ t, (s.filter fun i => j ∈ F i).card := by
  simp_rw [← Finset.filter_mem_eq_inter, card_filter]
  rw [sum_comm]

/-- Every point has the same number of incident sets. -/
lemma coverage {X Y : Type} [Fintype X] (t : Finset Y) (F : X → Finset Y) {k : ℕ}
    (h : ∀ y, (univ.filter fun i => y ∈ F i).card = k) :
    ∑ i, (t ∩ F i).card = t.card * k := by
  rw [incidence]
  simp [h]

/-- A regular linear triple system with a balanced family of tests. -/
structure Frame (C B L : Type) [Fintype C] [Fintype B] [Fintype L] (d D : ℕ) where
  cells : B → Finset C
  triple : ∀ b, (cells b).card = 3
  regular : ∀ c, (univ.filter fun b => c ∈ cells b).card = D
  linear : ∀ {b b' c c'}, c ∈ cells b → c ∈ cells b' →
    c' ∈ cells b → c' ∈ cells b' → c ≠ c' → b = b'
  line : L → Finset C
  lower : ∀ l, d ≤ 2 * (line l).card
  upper : ∀ l, (line l).card ≤ d
  frequency : ∀ c, (univ.filter fun l => c ∈ line l).card = 2 * d

variable {C B L : Type} [Fintype C] [Fintype B] [Fintype L] {d D : ℕ}

namespace Frame

variable (A : Frame C B L d D)

/-- The capacity, expressed as a real number for use with weights. -/
def m (_ : Frame C B L d D) : ℝ := (Fintype.card C : ℝ) / 3

def star (c : C) : Finset B := univ.filter fun b => c ∈ A.cells b

def touch (s : Finset C) : Finset B := s.biUnion A.star

def Matching (P : Finset B) : Prop :=
  (P : Set B).PairwiseDisjoint A.cells

def vacant (P : Finset B) : Finset C := univ \ P.biUnion A.cells

def live (V : Finset C) : Finset B := univ.filter fun b => A.cells b ⊆ V

def activeStar (V : Finset C) (c : C) : Finset B := A.star c ∩ A.live V

def lose (V : Finset C) (S : Finset B) : Finset C := V \ S.biUnion A.cells

def U (P : Finset B) : ℝ := A.m - P.card

@[simp] lemma mem_star {c : C} {b : B} : b ∈ A.star c ↔ c ∈ A.cells b := by simp [star]

@[simp] lemma card_star (c : C) : (A.star c).card = D := A.regular c

@[simp] lemma mem_touch {s : Finset C} {b : B} :
    b ∈ A.touch s ↔ ∃ c ∈ s, c ∈ A.cells b := by simp [touch]

@[simp] lemma mem_live {V : Finset C} {b : B} :
    b ∈ A.live V ↔ A.cells b ⊆ V := by simp [live]

@[simp] lemma mem_vacant {P : Finset B} {c : C} :
    c ∈ A.vacant P ↔ ∀ b ∈ P, c ∉ A.cells b := by simp [vacant]

@[simp] lemma vacant_empty : A.vacant ∅ = univ := by simp [vacant]

lemma vacant_union (P S : Finset B) :
    A.vacant (P ∪ S) = A.lose (A.vacant P) S := by
  ext c
  simp [lose, or_imp, forall_and]

lemma touch_size (s : Finset C) :
    (A.touch s).card ≤ s.card * D :=
  union_size _ _ _ (by simp)

lemma mem_of_lose {V s : Finset C} {S : Finset B} :
    s ⊆ A.lose V S ↔ s ⊆ V ∧ Disjoint S (A.touch s) := by
  rw [disjoint_left]
  constructor
  · intro h
    refine ⟨fun c hc => (mem_sdiff.mp (h hc)).1, ?_⟩
    intro b hb hbs
    obtain ⟨c, hc, hcb⟩ := A.mem_touch.mp hbs
    exact (mem_sdiff.mp (h hc)).2 (mem_biUnion.mpr ⟨b, hb, hcb⟩)
  · rintro ⟨h, hd⟩ c hc
    refine mem_sdiff.mpr ⟨h hc, ?_⟩
    intro hc'
    obtain ⟨b, hb, hcb⟩ := mem_biUnion.mp hc'
    exact hd hb (A.mem_touch.mpr ⟨c, hc, hcb⟩)

lemma card_blocks : (Fintype.card B : ℝ) = A.m * D := by
  have h := coverage univ A.cells A.regular
  simp [A.triple] at h
  have h' : (Fintype.card B : ℝ) * 3 = Fintype.card C * (D : ℝ) := by exact_mod_cast h
  unfold m
  linarith

lemma m_nonneg : 0 ≤ A.m := by unfold m; positivity

lemma size_vacant {P : Finset B} (h : A.Matching P) :
    ((A.vacant P).card : ℝ) = 3 * A.U P := by
  have hs : P.biUnion A.cells ⊆ univ := subset_univ _
  rw [vacant, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs),
    card_biUnion h, card_univ]
  simp [A.triple, U, m]
  ring

lemma U_nonneg {P : Finset B} (h : A.Matching P) : 0 ≤ A.U P := by
  linarith [A.size_vacant h, Nat.cast_nonneg (α := ℝ) (A.vacant P).card]

lemma extend {P S : Finset B} (hP : A.Matching P) (hS : A.Matching S)
    (hL : S ⊆ A.live (A.vacant P)) : Disjoint P S ∧ A.Matching (P ∪ S) := by
  have hd {b b' : B} (hb : b ∈ P) (hb' : b' ∈ S) : Disjoint (A.cells b) (A.cells b') := by
    refine disjoint_left.mpr fun c hc hc' => ?_
    exact A.mem_vacant.mp (A.mem_live.mp (hL hb') hc') b hb hc
  constructor
  · refine disjoint_left.mpr fun b hb hb' => ?_
    have hempty := disjoint_self.mp (hd hb hb')
    have := A.triple b
    simp [hempty] at this
  · intro b hb b' hb' hne
    rcases mem_union.mp hb with hb | hb <;> rcases mem_union.mp hb' with hb' | hb'
    · exact hP hb hb' hne
    · exact hd hb hb'
    · exact (hd hb' hb).symm
    · exact hS hb hb' hne

lemma sum_active (V : Finset C) :
    ∑ c ∈ V, (A.activeStar V c).card = (A.live V).card * 3 := by
  have h (c : C) : A.activeStar V c = (A.live V).filter fun b => c ∈ A.cells b := by
    ext b
    simp [activeStar, and_comm]
  simp_rw [h]
  rw [← incidence]
  have h' (b : B) (hb : b ∈ A.live V) : (V ∩ A.cells b).card = 3 := by
    rw [inter_eq_right.mpr (A.mem_live.mp hb), A.triple]
  rw [sum_congr rfl h']
  simp

end Frame

end

end SpectralFactors.Nibble
