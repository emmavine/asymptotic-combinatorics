module

public import GrayFine.Cycles.Collections

/-!
# The six positions

A triple of directions is a function `t : Fin 3 → Fin d`. Each of the six vertices (2.5) is obtained from an end of the edge by flipping the
coordinates `t a`, for `a` in a set of indices; the six sets are different.
-/

@[expose] public section

open Finset
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Rm

variable {d : ℕ}

lemma flip_swap (i j : Fin d) (v : V d) : bitFlip i (bitFlip j v) = bitFlip j (bitFlip i v) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  funext k
  by_cases hi : k = i
  · subst hi
    rw [RuskeySavage.flip_apply_self, RuskeySavage.flip_apply_ne h, RuskeySavage.flip_apply_ne h,
      RuskeySavage.flip_apply_self]
  · by_cases hj : k = j
    · subst hj
      rw [RuskeySavage.flip_apply_self, RuskeySavage.flip_apply_ne hi, RuskeySavage.flip_apply_ne hi,
        RuskeySavage.flip_apply_self]
    · rw [RuskeySavage.flip_apply_ne hi, RuskeySavage.flip_apply_ne hj, RuskeySavage.flip_apply_ne hj,
        RuskeySavage.flip_apply_ne hi]

abbrev Tri (d : ℕ) := Fin 3 → Fin d

/-- A conditional flip. -/
def cf (b : Bool) (j : Fin d) (v : V d) : V d := if b then bitFlip j v else v

lemma cf_swap (b b' : Bool) (i j : Fin d) (v : V d) : cf b i (cf b' j v) = cf b' j (cf b i v) := by
  unfold cf
  split <;> split <;> first | rfl | exact flip_swap _ _ _

lemma cf_cf (b : Bool) (j : Fin d) (v : V d) : cf b j (cf b j v) = v := by
  unfold cf
  split
  · exact RuskeySavage.flip_flip _ _
  · rfl

/-- The flips with index in `I`. -/
def mvs (I : Fin 3 → Bool) (t : Tri d) (v : V d) : V d := cf (I 0) (t 0) (cf (I 1) (t 1) (cf (I 2) (t 2) v))

lemma mvs_mvs (I : Fin 3 → Bool) (t : Tri d) (v : V d) : mvs I t (mvs I t v) = v := by
  unfold mvs
  rw [cf_swap (I 2) (I 0), cf_swap (I 1) (I 0), cf_cf, cf_swap (I 2) (I 1), cf_cf, cf_cf]

/-- One flip can be done last; the others do not depend on it. -/
lemma mvs_split (I : Fin 3 → Bool) (a : Fin 3) (ha : I a = true) (t : Tri d) (v : V d) :
    ∃ w, ∀ x, mvs I (Function.update t a x) v = bitFlip x w := by
  fin_cases a
  · refine ⟨cf (I 1) (t 1) (cf (I 2) (t 2) v), fun x => ?_⟩
    have h : I 0 = true := ha
    simp [mvs, cf, h]
  · refine ⟨cf (I 0) (t 0) (cf (I 2) (t 2) v), fun x => ?_⟩
    have h : I 1 = true := ha
    have h1 : ∀ y : V d, bitFlip x y = cf (I 1) x y := fun y => by simp [cf, h]
    rw [h1]
    simp only [mvs]
    rw [cf_swap (I 1) (I 0)]
    simp
  · refine ⟨cf (I 0) (t 0) (cf (I 1) (t 1) v), fun x => ?_⟩
    have h : I 2 = true := ha
    have h1 : ∀ y : V d, bitFlip x y = cf (I 2) x y := fun y => by simp [cf, h]
    rw [h1]
    simp only [mvs]
    rw [cf_swap (I 2) (I 0), cf_swap (I 2) (I 1)]
    simp

lemma mvs_const (I : Fin 3 → Bool) (a : Fin 3) (ha : I a = false) (t : Tri d) (v : V d) (x : Fin d) :
    mvs I (Function.update t a x) v = mvs I t v := by
  fin_cases a
  · have h : I 0 = false := ha
    simp [mvs, cf, h]
  · have h : I 1 = false := ha
    simp [mvs, cf, h]
  · have h : I 2 = false := ha
    simp [mvs, cf, h]

/-- Counting triples one index at a time. -/
lemma count_index (a : Fin 3) (p : Tri d → Prop) [DecidablePred p] (n : ℕ)
    (h : ∀ t, (univ.filter fun x => p (Function.update t a x)).card ≤ n) : (univ.filter p).card ≤ n * d ^ 2 := by
  let e := Equiv.funSplitAt a (Fin d)
  have h1 : (univ.filter p).card = ∑ r : {j // j ≠ a} → Fin d, (univ.filter fun x => p (e.symm (x, r))).card := by
    rw [card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    simp_rw [card_filter]
  have h2 (r : {j // j ≠ a} → Fin d) : (univ.filter fun x => p (e.symm (x, r))).card ≤ n := by
    by_cases hd : Nonempty (Fin d)
    · obtain ⟨x₀⟩ := hd
      refine le_trans (le_of_eq ?_) (h (e.symm (x₀, r)))
      congr 1
      ext x
      have : e.symm (x, r) = Function.update (e.symm (x₀, r)) a x := by
        funext j
        by_cases hj : j = a
        · subst hj; simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
        · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
      simp only [mem_filter, this]
    · haveI := not_nonempty_iff.mp hd
      simp
  rw [h1]
  refine (sum_le_card_nsmul _ _ n fun r _ => h2 r).trans (le_of_eq ?_)
  have h3 : Fintype.card {j : Fin 3 // j ≠ a} = 2 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [card_univ, Fintype.card_fun, h3, Fintype.card_fin, smul_eq_mul, mul_comm]

/-! ### The six positions -/

/-- The sets of indices. -/
def iset : Fin 6 → Fin 3 → Bool
  | 0 => ![true, false, false]
  | 1 => ![true, true, false]
  | 2 => ![true, true, true]
  | 3 => ![false, true, true]
  | 4 => ![false, true, false]
  | 5 => ![false, false, true]

lemma iset_nonempty : ∀ p, ∃ a, iset p a = true := by decide

lemma iset_ne : ∀ p q, p ≠ q → ∃ a, iset p a ≠ iset q a := by decide

/-- The base vertex of a position. -/
def base (v : V d) (i : Fin d) (p : Fin 6) : V d := if p.val < 3 then v else bitFlip i v

/-- The six positions. -/
def posn (v : V d) (i : Fin d) (p : Fin 6) (t : Tri d) : V d := mvs (iset p) t (base v i p)

lemma six_sub (v : V d) (i : Fin d) (t : Tri d) : ∀ u ∈ six v i (t 0) (t 1) (t 2), ∃ p, posn v i p t = u := by
  intro u hu
  simp only [six, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [posn, mvs, cf, iset, base]⟩
  · exact ⟨1, by simp [posn, mvs, cf, iset, base, flip_swap (t 0) (t 1)]⟩
  · refine ⟨2, ?_⟩
    have : posn v i 2 t = bitFlip (t 0) (bitFlip (t 1) (bitFlip (t 2) v)) := by simp [posn, mvs, cf, iset, base]
    rw [this, flip_swap (t 1) (t 2), flip_swap (t 0) (t 2), flip_swap (t 0) (t 1)]
  · exact ⟨3, by simp [posn, mvs, cf, iset, base, flip_swap (t 1) (t 2)]⟩
  · exact ⟨4, by simp [posn, mvs, cf, iset, base]⟩
  · exact ⟨5, by simp [posn, mvs, cf, iset, base]⟩

/-- Triples with a position in a set. -/
lemma count_in (v : V d) (i : Fin d) (p : Fin 6) (Z : Finset (V d)) {n : ℕ} (hZ : ∀ w, (nbrs Z w).card ≤ n) :
    (univ.filter fun t => posn v i p t ∈ Z).card ≤ n * d ^ 2 := by
  obtain ⟨a, ha⟩ := iset_nonempty p
  refine count_index a _ n fun t => ?_
  obtain ⟨w, hw⟩ := mvs_split (iset p) a ha t (base v i p)
  refine le_trans (le_of_eq ?_) (hZ w)
  unfold posn
  simp_rw [hw]
  rfl

/-- Triples with a position at a given vertex. -/
lemma count_at (v : V d) (i : Fin d) (p : Fin 6) (u : V d) : (univ.filter fun t => posn v i p t = u).card ≤ d ^ 2 := by
  have h := count_in v i p {u} (n := 1) fun w => by
    refine card_le_one.mpr fun x hx y hy => ?_
    have h1 := mem_singleton.mp (mem_filter.mp hx).2
    have h2 := mem_singleton.mp (mem_filter.mp hy).2
    exact RuskeySavage.flip_inj_left (h1.trans h2.symm)
  simpa using h

/-- Triples with two related positions. -/
lemma count_related (v : V d) (i : Fin d) {p q : Fin 6} (hpq : p ≠ q) (r : V d → V d → Prop) (hr : ∀ u w, r u w → r w u) {n : ℕ}
    (hn : ∀ w, (univ.filter fun u => r u w).card ≤ n) :
    (univ.filter fun t => r (posn v i p t) (posn v i q t)).card ≤ n * d ^ 2 := by
  have key : ∀ p q : Fin 6, (∃ a, iset p a = true ∧ iset q a = false) →
      (univ.filter fun t => r (posn v i p t) (posn v i q t)).card ≤ n * d ^ 2 := by
    rintro p q ⟨a, ha, hb⟩
    refine count_index a _ n fun t => ?_
    obtain ⟨w, hw⟩ := mvs_split (iset p) a ha t (base v i p)
    refine le_trans ?_ (hn (posn v i q t))
    refine card_le_card_of_injOn (fun x => bitFlip x w) (fun x hx => ?_) fun x _ y _ h => RuskeySavage.flip_inj_left h
    have h1 := (mem_filter.mp hx).2
    unfold posn at h1 ⊢
    rw [hw, mvs_const _ _ hb] at h1
    exact mem_filter.mpr ⟨mem_univ _, h1⟩
  obtain ⟨a, ha⟩ := iset_ne p q hpq
  cases hp : iset p a with
  | true =>
    cases hq : iset q a with
    | true => exact absurd (hp.trans hq.symm) ha
    | false => exact key p q ⟨a, hp, hq⟩
  | false =>
    cases hq : iset q a with
    | false => exact absurd (hp.trans hq.symm) ha
    | true =>
      refine le_trans (card_le_card fun t ht => ?_) (key q p ⟨a, hq, hp⟩)
      exact mem_filter.mpr ⟨mem_univ _, hr _ _ (mem_filter.mp ht).2⟩

/-- Triples that are not made of distinct directions different from `i`. -/
lemma count_degenerate (i : Fin d) :
    (univ.filter fun t : Tri d => (t 0, t 1, t 2) ∉ triples i).card ≤ 6 * d ^ 2 := by
  have h1 (a : Fin 3) (f : Tri d → Fin d) (hf : ∀ t x, f (Function.update t a x) = f t) :
      (univ.filter fun t : Tri d => t a = f t).card ≤ 1 * d ^ 2 := by
    refine count_index a _ 1 fun t => card_le_one.mpr fun x hx y hy => ?_
    have h2 := (mem_filter.mp hx).2
    have h3 := (mem_filter.mp hy).2
    rw [Function.update_self, hf] at h2 h3
    exact h2.trans h3.symm
  have hsub : (univ.filter fun t : Tri d => (t 0, t 1, t 2) ∉ triples i) ⊆
      (univ.filter fun t : Tri d => t 0 = i) ∪ ((univ.filter fun t : Tri d => t 1 = i) ∪ ((univ.filter fun t : Tri d => t 2 = i) ∪
        ((univ.filter fun t : Tri d => t 0 = t 1) ∪ ((univ.filter fun t : Tri d => t 0 = t 2) ∪
          (univ.filter fun t : Tri d => t 1 = t 2))))) := by
    intro t ht
    have h := (mem_filter.mp ht).2
    simp only [triples, mem_filter, mem_univ, true_and] at h
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have e1 := h1 0 (fun _ => i) fun _ _ => rfl
  have e2 := h1 1 (fun _ => i) fun _ _ => rfl
  have e3 := h1 2 (fun _ => i) fun _ _ => rfl
  have e4 := h1 0 (fun t => t 1) fun t x => Function.update_of_ne (by decide) _ _
  have e5 := h1 0 (fun t => t 2) fun t x => Function.update_of_ne (by decide) _ _
  have e6 := h1 1 (fun t => t 2) fun t x => Function.update_of_ne (by decide) _ _
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_left (card_union_le _ _) _).trans ?_
  refine (Nat.add_le_add_left (Nat.add_le_add_left (card_union_le _ _) _) _).trans ?_
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (card_union_le _ _) _) _) _).trans ?_
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (card_union_le _ _) _) _) _) _).trans ?_
  omega

end GrayFine.Rm
