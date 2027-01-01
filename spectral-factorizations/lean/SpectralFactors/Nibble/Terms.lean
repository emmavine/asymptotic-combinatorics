module

public import SpectralFactors.Nibble.Frame
public import SpectralFactors.Nibble.Scale

@[expose] public section

/-! The two families of test sums and their supports. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

variable {C B L : Type} [Fintype C] [Fintype B] [Fintype L] {d D : ℕ} {a z : ℝ}

namespace Frame

variable (A : Frame C B L d D)

/-- Singleton tests and two-point tests are treated as the same object. -/
def terms : C ⊕ L → Finset (Finset C)
  | .inl c => (A.star c).image fun b => (A.cells b).erase c
  | .inr l => (A.line l).image fun c => {c}

def points (j : C ⊕ L) : Finset C := (A.terms j).biUnion id

def support (j : C ⊕ L) : Finset B := A.touch (A.points j)

def termsLeft (V : Finset C) (j : C ⊕ L) : Finset (Finset C) :=
  (A.terms j).filter (· ⊆ V)

def power (j : C ⊕ L) : ℕ := Sum.elim (fun _ => 2) (fun _ => 1) j

lemma power_cases (j : C ⊕ L) : power j = 1 ∨ power j = 2 := by
  cases j
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma term_card {j : C ⊕ L} {s : Finset C} (hs : s ∈ A.terms j) :
    s.card = power j := by
  cases j with
  | inl c =>
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    rw [card_erase_of_mem (A.mem_star.mp hb), A.triple]
    rfl
  | inr l =>
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    exact card_singleton _

lemma term_disjoint (j : C ⊕ L) : (A.terms j : Set (Finset C)).PairwiseDisjoint id := by
  intro s hs s' hs' hne
  cases j with
  | inl c =>
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hs'
    apply disjoint_left.mpr
    intro x hx hx'
    have h := mem_erase.mp hx
    have h' := mem_erase.mp hx'
    have hbb := A.linear h.2 h'.2 (A.mem_star.mp hb) (A.mem_star.mp hb') h.1
    exact hne (by rw [hbb])
  | inr l =>
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hs
    obtain ⟨c',hc',rfl⟩ := mem_image.mp hs'
    exact disjoint_singleton.mpr (fun h => hne (by rw [h]))

lemma erase_inj (c : C) :
    Set.InjOn (fun b => (A.cells b).erase c) ↑(A.star c) := by
  intro b hb b' hb' he
  have hn : ((A.cells b).erase c).Nonempty := by
    rw [← card_pos, card_erase_of_mem (A.mem_star.mp hb), A.triple]
    decide
  obtain ⟨x,hx⟩ := hn
  change (A.cells b).erase c = (A.cells b').erase c at he
  have hx' : x ∈ (A.cells b').erase c := he ▸ hx
  exact A.linear (mem_erase.mp hx).2 (mem_erase.mp hx').2 (A.mem_star.mp hb)
    (A.mem_star.mp hb') (mem_erase.mp hx).1

@[simp] lemma pair_size (c : C) : (A.terms (.inl c)).card = D := by
  rw [terms, card_image_of_injOn (A.erase_inj c), A.card_star]

@[simp] lemma line_size (l : L) : (A.terms (.inr l)).card = (A.line l).card := by
  rw [terms, card_image_of_injective _ (fun x y h => singleton_injective h)]

lemma term_sizes (q : Scale d D a) (j : C ⊕ L) :
    d ≤ 2 * (A.terms j).card ∧ (A.terms j).card ≤ d := by
  cases j with
  | inl c => rw [A.pair_size]; exact ⟨q.large, q.sub⟩
  | inr l => rw [A.line_size]; exact ⟨A.lower l, A.upper l⟩

lemma pair_count (V : Finset C) {c : C} (hc : c ∈ V) :
    (A.termsLeft V (.inl c)).card = (A.activeStar V c).card := by
  have h : A.termsLeft V (.inl c) =
      (A.activeStar V c).image (fun b => (A.cells b).erase c) := by
    ext s
    simp only [termsLeft, terms, mem_filter, mem_image, activeStar, mem_inter, mem_live]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,hs⟩
      refine ⟨b, ⟨hb, ?_⟩, rfl⟩
      intro x hx
      by_cases hxc : x = c
      · exact hxc.symm ▸ hc
      · exact hs (mem_erase.mpr ⟨hxc, hx⟩)
    · rintro ⟨b,⟨hb,hbs⟩,rfl⟩
      exact ⟨⟨b,hb,rfl⟩,(erase_subset _ _).trans hbs⟩
  rw [h, card_image_of_injOn]
  exact (A.erase_inj c).mono (by exact_mod_cast inter_subset_left)

lemma line_count (V : Finset C) (l : L) :
    (A.termsLeft V (.inr l)).card = (V ∩ A.line l).card := by
  have h : A.termsLeft V (.inr l) = (V ∩ A.line l).image (fun c => {c}) := by
    ext s
    simp only [termsLeft, terms, mem_filter, mem_image, mem_inter]
    constructor
    · rintro ⟨⟨c,hc,rfl⟩,hs⟩
      exact ⟨c,⟨singleton_subset_iff.mp hs,hc⟩,rfl⟩
    · rintro ⟨c,⟨hcv,hc⟩,rfl⟩
      exact ⟨⟨c,hc,rfl⟩,singleton_subset_iff.mpr hcv⟩
  rw [h, card_image_of_injective _ (fun x y h => singleton_injective h)]

@[simp] lemma mem_points {j : C ⊕ L} {c : C} :
    c ∈ A.points j ↔ ∃ s ∈ A.terms j, c ∈ s := by simp [points]

lemma support_size (q : Scale d D a) (j : C ⊕ L) :
    (A.support j).card ≤ 2 * d ^ 2 := by
  have hh : (A.points j).card ≤ (A.terms j).card * 2 := by
    apply union_size
    intro s hs
    change s.card ≤ 2
    rw [A.term_card hs]
    rcases power_cases j with h | h <;> omega
  calc
    _ ≤ (A.points j).card * D := A.touch_size _
    _ ≤ (d * 2) * d := Nat.mul_le_mul (hh.trans
      (Nat.mul_le_mul_right _ (A.term_sizes q j).2)) q.sub
    _ = _ := by ring

lemma support_nonempty (q : Scale d D a) (j : C ⊕ L) :
    (A.support j).Nonempty := by
  have hd := q.d_nat
  have hs := (A.term_sizes q j).1
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (A.terms j).card by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < s.card by
    rw [A.term_card hs]
    rcases power_cases j with h | h <;> omega)
  obtain ⟨b,hb⟩ := card_pos.mp ((A.card_star c).symm ▸ q.D_nat : 0 < (A.star c).card)
  exact ⟨b, A.mem_touch.mpr ⟨c, A.mem_points.mpr ⟨s,hs,hc⟩, A.mem_star.mp hb⟩⟩

lemma tests_at_point (q : Scale d D a) (c : C) :
    (univ.filter fun j => c ∈ A.points j).card ≤ 5 * d := by
  let X := (A.star c).biUnion A.cells
  let Y := univ.filter fun l => c ∈ A.line l
  have hx : X.card ≤ D * 3 := by
    rw [← A.card_star c]
    exact union_size _ _ _ (by simp [A.triple])
  have hy : Y.card = 2 * d := A.frequency c
  have hs : (univ.filter fun j => c ∈ A.points j) ⊆
      X.image Sum.inl ∪ Y.image Sum.inr := by
    intro j hj
    obtain ⟨s,hs,hc⟩ := A.mem_points.mp (mem_filter.mp hj).2
    cases j with
    | inl x =>
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
      exact mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_biUnion.mpr
        ⟨b, A.mem_star.mpr (mem_erase.mp hc).2, A.mem_star.mp hb⟩)))
    | inr l =>
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      have hcx : c = x := mem_singleton.mp hc
      exact mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_filter.mpr
        ⟨mem_univ _, hcx.symm ▸ hx⟩)))
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  exact (Nat.add_le_add card_image_le card_image_le).trans (by have := q.sub; omega)

lemma tests_at_block (q : Scale d D a) (b : B) :
    (univ.filter fun j => b ∈ A.support j).card ≤ 15 * d := by
  let F (c : C) := univ.filter fun j => c ∈ A.points j
  have hs : (univ.filter fun j => b ∈ A.support j) ⊆ (A.cells b).biUnion F := by
    intro j hj
    obtain ⟨c,hc,hb⟩ := A.mem_touch.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨c,hb,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  refine (card_le_card hs).trans ((union_size _ _ _ (fun c _ => A.tests_at_point q c)).trans ?_)
  rw [A.triple]
  omega

end Frame

end

end SpectralFactors.Nibble
