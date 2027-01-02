module

public import Duplex.Gains.Free

@[expose] public section

/-!
# Extraction of the isolated pairs

A word with `2 l` rows in isolated pairs of equal rows is obtained from a word with `2 l - 2` such rows by adding a pair.
Counting the words with a distinguished ordered pair gives the factor `1 / (2 ^ l l !)` without any count of matchings.
-/

namespace Duplex.Gains
open Finset NearTransversals NearTransversals.Reveal PerfectCovers PerfectCovers.Full
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-- The rows of the isolated pairs. -/
def twins (f : I → Box n) : Finset I := {i | Twin (tri f) i}

theorem short_tri (f : I → Box n) : Short (tri f) := fun i => by rw [tri, tagged_card]; simp

/-- Two equal rows which share no letter with the other rows. -/
def Bound (f : I → Box n) (x : I × I) : Prop := x.1 ≠ x.2 ∧ f x.1 = f x.2 ∧ Twin (tri f) x.1

theorem twin_bound {f : I → Box n} {i : I} (h : Twin (tri f) i) : ∃ j, Bound f (i, j) := by
  obtain ⟨j, hj, ht⟩ := h.partner
  have h1 : j ∈ touch (tri f) i := by rw [ht]; simp
  exact ⟨j, hj.symm, (tagged_injective (h.same (short_tri f) h1)).symm, h⟩

theorem twins_le (f : I → Box n) : #(twins f) ≤ #{x : I × I | Bound f x} := by
  have h : twins f ⊆ ({x : I × I | Bound f x} : Finset (I × I)).image Prod.fst := by
    intro i hi
    obtain ⟨j, hj⟩ := twin_bound (mem_filter.mp hi).2
    exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
  exact (card_le_card h).trans card_image_le

/-- The other rows. -/
abbrev Rest (x : I × I) : Type := {z : I // z ≠ x.1 ∧ z ≠ x.2}

def cut (x : I × I) (f : I → Box n) : Rest x → Box n := fun z => f z.1

theorem card_rest {x : I × I} (h : x.1 ≠ x.2) : Fintype.card (Rest x) + 2 = Fintype.card I := by
  rw [Fintype.card_subtype, show ({z : I | z ≠ x.1 ∧ z ≠ x.2} : Finset I) = univ \ {x.1, x.2} by
    ext z; simp, card_sdiff_of_subset (subset_univ _), card_pair h, card_univ]
  have := card_le_card (subset_univ ({x.1, x.2} : Finset I))
  rw [card_pair h, card_univ] at this
  omega

section Cut
variable {f : I → Box n} {x : I × I} (h : Bound f x)
include h

theorem Bound.touch : touch (tri f) x.1 = {x.1, x.2} := by
  symm
  refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [h.2.2.two, card_pair h.1])
  have h1 := self_touch h.2.2.pos
  rw [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact h1
  · obtain ⟨v, hv⟩ := h.2.2.pos
    exact mem_touch.mpr ⟨v, hv, by rw [tri, ← h.2.1]; exact hv⟩

/-- The other rows have no letter of the pair. -/
theorem Bound.apart (z : Rest x) {v : Coord n} (hv : v ∈ tri f z.1) : v ∉ tri f x.1 ∧ v ∉ tri f x.2 := by
  have h1 : v ∉ tri f x.1 := fun h1 => by
    have h2 : z.1 ∈ Reveal.touch (tri f) x.1 := mem_touch.mpr ⟨v, h1, hv⟩
    rw [h.touch, mem_insert, mem_singleton] at h2
    exact h2.elim z.2.1 z.2.2
  refine ⟨h1, ?_⟩
  rw [tri, ← h.2.1]
  exact h1

theorem Bound.owners (z : Rest x) {v : Coord n} (hv : v ∈ tri f z.1) :
    owners (tri f) v = (owners (tri (cut x f)) v).map (Function.Embedding.subtype _) := by
  ext y
  simp only [mem_owners, mem_map, Function.Embedding.coe_subtype]
  constructor
  · intro hy
    obtain ⟨h1, h2⟩ := h.apart z hv
    exact ⟨⟨y, fun e => h1 (e ▸ hy), fun e => h2 (e ▸ hy)⟩, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem Bound.lone (z : Rest x) : lone (tri f) z.1 = lone (tri (cut x f)) z := by
  ext v
  rw [mem_lone, mem_lone]
  change v ∈ tri f z.1 ∧ _ ↔ v ∈ tri f z.1 ∧ _
  refine and_congr_right fun hv => ?_
  rw [h.owners z hv, card_map]

theorem Bound.touch_rest (z : Rest x) :
    Reveal.touch (tri f) z.1 = (Reveal.touch (tri (cut x f)) z).map (Function.Embedding.subtype _) := by
  ext y
  simp only [mem_touch, mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨v, hv, hy⟩
    obtain ⟨h1, h2⟩ := h.apart z hv
    exact ⟨⟨y, fun e => h1 (e ▸ hy), fun e => h2 (e ▸ hy)⟩, ⟨v, hv, hy⟩, rfl⟩
  · rintro ⟨y, ⟨v, hv, hy⟩, rfl⟩
    exact ⟨v, hv, hy⟩

theorem Bound.twin_rest (z : Rest x) : Twin (tri f) z.1 ↔ Twin (tri (cut x f)) z := by
  rw [Twin, Twin, h.lone, h.touch_rest, card_map]
  rfl

theorem Bound.second : Twin (tri f) x.2 := h.2.2.other (short_tri f) (by rw [h.touch]; simp)

theorem Bound.twins_card : #(twins f) = #(twins (cut x f)) + 2 := by
  have e : twins f = (twins (cut x f)).map (Function.Embedding.subtype _) ∪ {x.1, x.2} := by
    ext z
    simp only [twins, mem_union, mem_map, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      Function.Embedding.coe_subtype]
    constructor
    · intro hz
      by_cases h1 : z = x.1
      · exact Or.inr (Or.inl h1)
      by_cases h2 : z = x.2
      · exact Or.inr (Or.inr h2)
      exact Or.inl ⟨⟨z, h1, h2⟩, (h.twin_rest ⟨z, h1, h2⟩).mp hz, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | rfl | rfl)
      · exact (h.twin_rest z).mpr hz
      · exact h.2.2
      · exact h.second
  rw [e, card_union_of_disjoint, card_map, card_pair h.1]
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨y, -, rfl⟩ := mem_map.mp hz
  rw [mem_insert, mem_singleton] at hz'
  exact hz'.elim y.2.1 y.2.2

omit h in
theorem prod_rest {A : Type*} [CommMonoid A] (h : x.1 ≠ x.2) (F : I → A) : ∏ z, F z = F x.1 * F x.2 * ∏ z : Rest x, F z.1 := by
  rw [← prod_sdiff (subset_univ ({x.1, x.2} : Finset I)), prod_pair h, mul_comm]
  congr 1
  exact (prod_subtype _ (fun z => by simp) F)

theorem Bound.charge (c : Coord n → ℝ) : Gains.charge c f = Gains.charge c (cut x f) := by
  rw [Gains.charge, prod_rest h.1, card_eq_zero.mp h.2.2.2.1, card_eq_zero.mp h.second.2.1]
  simp only [prod_empty, one_mul, h.lone]
  rfl

end Cut

/-- The sum of the words with `2 l` rows in isolated pairs. -/
def layer (p : Box n → ℝ) (c : Coord n → ℝ) (I : Type) [Fintype I] [DecidableEq I] (l : ℕ) : ℝ :=
  ∑ f : I → Box n, if #(twins f) = 2 * l then (∏ i, p (f i)) * charge c f else 0

variable {p : Box n → ℝ} {c : Coord n → ℝ}

/-- The words with a given isolated pair. -/
theorem pair_sum (hp : ∀ v, 0 ≤ p v) (hc : ∀ v, 0 ≤ c v) (l : ℕ) {x : I × I} (hx : x.1 ≠ x.2) :
    ∑ f : I → Box n, (if Bound f x ∧ #(twins f) = 2 * (l + 1) then (∏ i, p (f i)) * charge c f else 0) ≤
      (∑ v, p v ^ 2) * layer p c (Rest x) l := by
  rw [← sum_filter, layer, sum_mul_sum, ← Fintype.sum_prod_type']
  set G : Box n × (Rest x → Box n) → ℝ := fun y =>
    p y.1 ^ 2 * if #(twins y.2) = 2 * l then (∏ i, p (y.2 i)) * charge c y.2 else 0
  have hG : ∀ y, 0 ≤ G y := fun y => mul_nonneg (sq_nonneg _) (by
    split_ifs
    · exact mul_nonneg (prod_nonneg fun _ _ => hp _) (charge_nonneg hc _)
    · exact le_rfl)
  set S : Finset (I → Box n) := {f | Bound f x ∧ #(twins f) = 2 * (l + 1)}
  have inj : Set.InjOn (fun f : I → Box n => (f x.1, cut x f)) S := by
    intro f hf g hg e
    have hf := (mem_filter.mp (mem_coe.mp hf)).2.1
    have hg := (mem_filter.mp (mem_coe.mp hg)).2.1
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
    funext z
    by_cases h1 : z = x.1
    · rw [h1]; exact e1
    by_cases h2 : z = x.2
    · rw [h2, ← hf.2.1, ← hg.2.1]; exact e1
    exact congrFun e2 ⟨z, h1, h2⟩
  calc ∑ f ∈ S, (∏ i, p (f i)) * charge c f = ∑ f ∈ S, G (f x.1, cut x f) := by
        refine sum_congr rfl fun f hf => ?_
        obtain ⟨h, h2⟩ := (mem_filter.mp hf).2
        have h3 : #(twins (cut x f)) = 2 * l := by have := h.twins_card; omega
        simp only [G]
        rw [if_pos h3, h.charge, prod_rest hx, ← h.2.1]
        simp only [cut]; ring
    _ = ∑ y ∈ S.image fun f => (f x.1, cut x f), G y := (sum_image inj).symm
    _ ≤ ∑ y, G y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hG y

/-- **One pair less.** -/
theorem layer_step (hp : ∀ v, 0 ≤ p v) (hc : ∀ v, 0 ≤ c v) (l : ℕ) :
    (2 * (l + 1) : ℕ) * layer p c I (l + 1) ≤
      ∑ x : I × I with x.1 ≠ x.2, (∑ v, p v ^ 2) * layer p c (Rest x) l := by
  have h1 : ∀ f : I → Box n, (2 * (l + 1) : ℕ) * (if #(twins f) = 2 * (l + 1) then (∏ i, p (f i)) * charge c f else 0) ≤
      ∑ x : I × I with x.1 ≠ x.2,
        (if Bound f x ∧ #(twins f) = 2 * (l + 1) then (∏ i, p (f i)) * charge c f else 0) := by
    intro f
    have h0 : 0 ≤ (∏ i, p (f i)) * charge c f := mul_nonneg (prod_nonneg fun _ _ => hp _) (charge_nonneg hc f)
    split_ifs with h
    · have h2 : (2 * (l + 1) : ℕ) ≤ #{x : I × I | Bound f x} := h ▸ twins_le f
      have h3 : ({x : I × I | x.1 ≠ x.2} : Finset (I × I)).filter (Bound f) =
          ({x : I × I | Bound f x} : Finset (I × I)) := by
        ext x; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]; exact fun h => h.1
      simp only [h, and_true]
      rw [← sum_filter, h3, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) h0
    · rw [mul_zero]
      exact sum_nonneg fun x _ => by split_ifs <;> simp [*]
  rw [layer, mul_sum]
  refine (sum_le_sum fun f _ => h1 f).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun x hx => pair_sum hp hc l (mem_filter.mp hx).2

/-- **All isolated pairs are extracted.** `B` bounds the words of `b` rows without an isolated pair. -/
theorem layer_bound (hp : ∀ v, 0 ≤ p v) (hc : ∀ v, 0 ≤ c v) {b : ℕ} {B : ℝ}
    (hB : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = b → layer p c I 0 ≤ B) (l : ℕ) :
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 2 * l + b →
      layer p c I l ≤ ((2 * l + b).factorial / (b.factorial * (2 ^ l * l.factorial)) : ℝ) * (∑ v, p v ^ 2) ^ l * B := by
  have s0 : 0 ≤ ∑ v, p v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have b0 : (b.factorial : ℝ) ≠ 0 := by positivity
  induction l with
  | zero =>
    intro I _ _ h
    have := hB I (by omega)
    simpa [b0] using this
  | succ l ih =>
    intro I _ _ h
    have h1 := layer_step (I := I) hp hc l
    have h2 : ∑ x : I × I with x.1 ≠ x.2, (∑ v, p v ^ 2) * layer p c (Rest x) l ≤
        ∑ x : I × I with x.1 ≠ x.2, (∑ v, p v ^ 2) *
          (((2 * l + b).factorial / (b.factorial * (2 ^ l * l.factorial)) : ℝ) * (∑ v, p v ^ 2) ^ l * B) := by
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (ih (Rest x) ?_) s0
      have := card_rest (mem_filter.mp hx).2
      omega
    have h3 : #({x : I × I | x.1 ≠ x.2} : Finset (I × I)) = (2 * l + b + 2) * (2 * l + b + 1) := by
      have : ({x : I × I | x.1 ≠ x.2} : Finset (I × I)) = univ.offDiag := by ext x; simp
      rw [this, offDiag_card, card_univ, h, show 2 * (l + 1) + b = 2 * l + b + 2 by ring, ← Nat.mul_sub_one]
      rfl
    have h4 := h1.trans h2
    rw [sum_const, h3, nsmul_eq_mul] at h4
    have f1 : ((2 * (l + 1) + b).factorial : ℝ) = (2 * l + b + 2) * (2 * l + b + 1) * (2 * l + b).factorial := by
      rw [show 2 * (l + 1) + b = (2 * l + b) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have l0 : (0 : ℝ) < (2 * (l + 1) : ℕ) := by positivity
    refine le_of_mul_le_mul_left (h4.trans_eq ?_) l0
    rw [f1, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem layer_zero (I : Type) [Fintype I] [DecidableEq I] :
    layer p c I 0 = ∑ f : I → Box n, if Free f then (∏ i, p (f i)) * charge c f else 0 := by
  refine sum_congr rfl fun f _ => if_congr ?_ rfl rfl
  rw [mul_zero, card_eq_zero, twins, filter_eq_empty_iff]
  simp [Free]

end

end Duplex.Gains
