module

public import RuskeySavage.Tools.Rounding

@[expose] public section

/-!
# Orientation and levels of the remaining pieces (the group of all the remainders)

`R` is a finite set of pieces; `u p`, `v p` are the types of the two places of `p`. If the number of places of each
type is a multiple of `2 k`, the pieces can be oriented and distributed into `k` levels so that every type occurs
equally often as an exit and as an entry of each level (`design`).

* `euler`: orientation with as many exits as entries of each type. Induction: two pieces that share a type are
  replaced by one piece;
* `peel`, `colour`: levels, by the rounding of a fractional weight.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset RuskeySavage Combined
open Classical

variable {β T : Type} [Fintype T]

/-- The place on the side `o`: `false` is the first one, `true` the second one. -/
def sd (u v : β → T) (o : Bool) (p : β) : T := if o then v p else u p

lemma sum_erase_two {R : Finset β} {p q : β} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ≠ q) (F : β → ℕ) :
    ∑ x ∈ R, F x = F p + F q + ∑ x ∈ (R.erase q).erase p, F x := by
  rw [← add_sum_erase R F hq, ← add_sum_erase (R.erase q) F (mem_erase.2 ⟨hpq, hp⟩)]; ring

/-- **Eulerian orientation.** -/
theorem euler (R : Finset β) : ∀ (u v : β → T),
    (∀ t, Even (∑ p ∈ R, ((if u p = t then 1 else 0) + if v p = t then 1 else 0))) →
    ∃ f : β → Bool, ∀ t, ∑ p ∈ R, (if sd u v (f p) p = t then 1 else 0) =
      ∑ p ∈ R, if sd u v (!f p) p = t then 1 else 0 := by
  induction hm : R.card using Nat.strong_induction_on generalizing R with
  | _ m ih =>
    intro u v heven
    by_cases hR : R = ∅
    · subst hR; exact ⟨fun _ => false, fun t => by simp⟩
    obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hR
    by_cases huv : u p = v p
    · -- a loop: any orientation
      obtain ⟨f, hf⟩ := ih (R.erase p).card (by rw [← hm]; exact card_erase_lt_of_mem hp) (R.erase p) rfl u v
        fun t => by
          have h := heven t
          rw [← add_sum_erase R _ hp, huv, ← two_mul] at h
          exact (Nat.even_add.1 h).1 (even_two_mul _)
      refine ⟨f, fun t => ?_⟩
      rw [← add_sum_erase R _ hp, ← add_sum_erase R (fun p => if sd u v (!f p) p = t then 1 else 0) hp, hf t]
      congr 1
      cases f p <;> simp [sd, huv]
    · -- another piece `q` has a place of type `v p`
      obtain ⟨q, hq, hqp, hqt⟩ : ∃ q ∈ R, q ≠ p ∧ (u q = v p ∨ v q = v p) := by
        by_contra hno
        push Not at hno
        have h := heven (v p)
        rw [← add_sum_erase R _ hp, if_neg huv, if_pos rfl, sum_eq_zero fun x hx => by
          obtain ⟨h1, h2⟩ := mem_erase.1 hx
          obtain ⟨h3, h4⟩ := hno x h2 h1
          simp [h3, h4]] at h
        exact absurd h (by decide)
      -- the other place of `q`
      obtain ⟨g, w, hg1, hg2⟩ : ∃ (g : Bool) (w : T), sd u v g q = v p ∧ sd u v (!g) q = w := by
        rcases hqt with h | h
        · exact ⟨false, v q, h, rfl⟩
        · exact ⟨true, u q, h, rfl⟩
      have hpq : p ≠ q := hqp.symm
      have hboth : ∀ t, ((if u q = t then 1 else 0) + if v q = t then 1 else 0) =
          (if v p = t then 1 else 0) + if w = t then 1 else 0 := by
        intro t
        cases g
        · rw [← hg1, ← hg2]; rfl
        · rw [← hg1, ← hg2, add_comm]; rfl
      let v' : β → T := Function.update v p w
      have hv'p : v' p = w := Function.update_self _ _ _
      have hv' : ∀ x, x ≠ p → v' x = v x := fun x hx => Function.update_of_ne hx _ _
      have hpR : p ∈ R.erase q := mem_erase.2 ⟨hpq, hp⟩
      obtain ⟨f, hf⟩ := ih (R.erase q).card (by rw [← hm]; exact card_erase_lt_of_mem hq) (R.erase q) rfl u v'
        fun t => by
          have h := heven t
          rw [sum_erase_two hp hq hpq, hboth t] at h
          rw [← add_sum_erase _ _ hpR, hv'p, sum_congr rfl fun x hx => by rw [hv' x (mem_erase.1 hx).1]]
          have e : (if u p = t then 1 else 0) + (if v p = t then 1 else 0) +
              ((if v p = t then 1 else 0) + if w = t then 1 else 0) +
              ∑ x ∈ (R.erase q).erase p, ((if u x = t then 1 else 0) + if v x = t then 1 else 0) =
              2 * (if v p = t then 1 else 0) + ((if u p = t then 1 else 0) + (if w = t then 1 else 0) +
              ∑ x ∈ (R.erase q).erase p, ((if u x = t then 1 else 0) + if v x = t then 1 else 0)) := by ring
          rw [e] at h
          exact (Nat.even_add.1 h).1 (even_two_mul _)
      -- `p` keeps its orientation, `q` continues it
      let f' : β → Bool := fun x => if x = q then (if f p then !g else g) else f x
      have hf'q : f' q = if f p then !g else g := if_pos rfl
      have hf' : ∀ x, x ≠ q → f' x = f x := fun x hx => if_neg hx
      refine ⟨f', fun t => ?_⟩
      have h := hf t
      rw [← add_sum_erase _ _ hpR, ← add_sum_erase _ (fun x => if sd u v' (!f x) x = t then 1 else 0) hpR] at h
      rw [sum_erase_two hp hq hpq, sum_erase_two hp hq hpq (fun x => if sd u v (!f' x) x = t then 1 else 0)]
      have e1 : ∀ x ∈ (R.erase q).erase p, sd u v (f' x) x = sd u v' (f x) x ∧
          sd u v (!f' x) x = sd u v' (!f x) x := by
        intro x hx
        obtain ⟨h1, h2⟩ := mem_erase.1 hx
        rw [hf' x (mem_erase.1 h2).1]
        unfold sd; rw [hv' x h1]; exact ⟨rfl, rfl⟩
      have s1 : ∑ x ∈ (R.erase q).erase p, (if sd u v (f' x) x = t then 1 else 0) =
          ∑ x ∈ (R.erase q).erase p, if sd u v' (f x) x = t then 1 else 0 :=
        sum_congr rfl fun x hx => by rw [(e1 x hx).1]
      have s2 : ∑ x ∈ (R.erase q).erase p, (if sd u v (!f' x) x = t then 1 else 0) =
          ∑ x ∈ (R.erase q).erase p, if sd u v' (!f x) x = t then 1 else 0 :=
        sum_congr rfl fun x hx => by rw [(e1 x hx).2]
      rw [s1, s2]
      rw [hf'q, hf' p hpq]
      -- the two orientations of `p`
      cases hfp : f p
      · rw [hfp] at h
        have a1 : sd u v' false p = u p := rfl
        have a2 : sd u v' (!false) p = w := hv'p
        rw [a1, a2] at h
        have b1 : sd u v false p = u p := rfl
        have b2 : sd u v (!false) p = v p := rfl
        rw [b1, b2]
        simp only [Bool.false_eq_true, if_false]
        rw [hg1, hg2]; omega
      · rw [hfp] at h
        have a1 : sd u v' true p = w := hv'p
        have a2 : sd u v' (!true) p = u p := rfl
        rw [a1, a2] at h
        have b1 : sd u v true p = v p := rfl
        have b2 : sd u v (!true) p = u p := rfl
        rw [b1, b2]
        simp only [if_true, Bool.not_not]
        rw [hg1, hg2]; omega

/-! ## Levels -/

/-- Weight between the exit types and the entry types. -/
def cellW (c : T → T → ℝ) : Sym2 (T ⊕ T) → ℝ :=
  Sym2.lift ⟨fun a b => match a, b with
    | Sum.inl t, Sum.inr t' => c t t'
    | Sum.inr t', Sum.inl t => c t t'
    | _, _ => 0, fun a b => by cases a <;> cases b <;> rfl⟩

/-- **One level**: a subset that contains one `k`-th of the exits and of the entries of each type. -/
theorem peel (R : Finset β) (x y : β → T) (e : T → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hx : ∀ t, (R.filter fun p => x p = t).card = k * e t)
    (hy : ∀ t, (R.filter fun p => y p = t).card = k * e t) :
    ∃ R₁ ⊆ R, (∀ t, (R₁.filter fun p => x p = t).card = e t) ∧ ∀ t, (R₁.filter fun p => y p = t).card = e t := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  let cell : T → T → Finset β := fun t t' => R.filter fun p => x p = t ∧ y p = t'
  let Y : Sym2 (T ⊕ T) → ℝ := cellW fun t t' => ((cell t t').card : ℝ) / k
  let E : Finset (Sym2 (T ⊕ T)) := univ.filter fun e => ∃ t t', e = s(Sum.inl t, Sum.inr t')
  have hYoff : ∀ Z : Sym2 (T ⊕ T) → ℝ, IsWeight E Z → ∀ t t' : T, Z s(Sum.inl t, Sum.inl t') = 0 ∧
      Z s(Sum.inr t, Sum.inr t') = 0 := by
    intro Z hZ t t'
    refine ⟨hZ.off _ fun h => ?_, hZ.off _ fun h => ?_⟩
    · obtain ⟨-, a, b, h⟩ := mem_filter.1 h
      rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩ <;> cases h
    · obtain ⟨-, a, b, h⟩ := mem_filter.1 h
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩ <;> cases h
  have hdegl : ∀ Z : Sym2 (T ⊕ T) → ℝ, IsWeight E Z → ∀ t, wdeg Z (Sum.inl t) =
      ∑ t', Z s(Sum.inl t, Sum.inr t') := by
    intro Z hZ t
    unfold wdeg
    rw [Fintype.sum_sum_type, sum_eq_zero fun t' _ => (hYoff Z hZ t t').1, zero_add]
  have hdegr : ∀ Z : Sym2 (T ⊕ T) → ℝ, IsWeight E Z → ∀ t', wdeg Z (Sum.inr t') =
      ∑ t, Z s(Sum.inl t, Sum.inr t') := by
    intro Z hZ t'
    unfold wdeg
    rw [Fintype.sum_sum_type, sum_eq_zero (s := univ) (f := fun t => Z s(Sum.inr t', Sum.inr t))
      fun t _ => (hYoff Z hZ t' t).2, add_zero]
    exact sum_congr rfl fun t _ => by rw [Sym2.eq_swap]
  have hYw : IsWeight E Y := by
    constructor
    · intro e
      induction e using Sym2.ind with
      | h a b =>
        cases a <;> cases b
        · exact le_rfl
        · exact div_nonneg (Nat.cast_nonneg _) hk0.le
        · exact div_nonneg (Nat.cast_nonneg _) hk0.le
        · exact le_rfl
    · intro e he
      induction e using Sym2.ind with
      | h a b =>
        cases a with
        | inl t => cases b with
          | inl t' => rfl
          | inr t' => exact absurd (mem_filter.2 ⟨mem_univ _, t, t', rfl⟩) he
        | inr t => cases b with
          | inl t' => exact absurd (mem_filter.2 ⟨mem_univ _, t', t, Sym2.eq_swap⟩) he
          | inr t' => rfl
  have hcellx : ∀ t, ∑ t', ((cell t t').card : ℝ) = k * e t := by
    intro t
    rw [← Nat.cast_mul, ← hx t, card_eq_sum_card_fiberwise (f := y) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    push_cast
    refine sum_congr rfl fun t' _ => ?_
    congr 2
    ext p; simp only [cell, mem_filter]; tauto
  have hcelly : ∀ t', ∑ t, ((cell t t').card : ℝ) = k * e t' := by
    intro t'
    rw [← Nat.cast_mul, ← hy t', card_eq_sum_card_fiberwise (f := x) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    push_cast
    refine sum_congr rfl fun t _ => ?_
    congr 2
    ext p; simp only [cell, mem_filter]; tauto
  have hYl : ∀ t, wdeg Y (Sum.inl t) = e t := by
    intro t
    rw [hdegl Y hYw]
    show ∑ t', ((cell t t').card : ℝ) / k = e t
    rw [← sum_div, hcellx]; field_simp
  have hYr : ∀ t, wdeg Y (Sum.inr t) = e t := by
    intro t
    rw [hdegr Y hYw]
    show ∑ t', ((cell t' t).card : ℝ) / k = e t
    rw [← sum_div, hcelly]; field_simp
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := Flow.toolRounding (T ⊕ T) inferInstance inferInstance E (fun a => a.isLeft) Y 1
    (fun a b h => by
      obtain ⟨-, t, t', h⟩ := mem_filter.1 h
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) hYw one_pos
  have hZn : ∀ t t', ∃ z : ℕ, Z s(Sum.inl t, Sum.inr t') = z ∧ z ≤ (cell t t').card := by
    intro t t'
    obtain ⟨⟨j, hj⟩, h2, h3⟩ := hZ1 s(Sum.inl t, Sum.inr t')
    rw [mul_one] at hj
    have h4 := hZ.nonneg s(Sum.inl t, Sum.inr t')
    rw [hj] at h4
    obtain ⟨z, rfl⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast h4 : 0 ≤ j)
    refine ⟨z, by rw [hj]; norm_num, ?_⟩
    have hYv : Y s(Sum.inl t, Sum.inr t') = ((cell t t').card : ℝ) / k := rfl
    by_cases h0 : (cell t t').card = 0
    · rw [h3 ⟨0, by rw [hYv, h0]; simp⟩, hYv, h0] at hj
      have : (z : ℝ) = 0 := by simpa using hj.symm
      have : z = 0 := by exact_mod_cast this
      omega
    · rw [hj, hYv] at h2
      have h5 := (abs_lt.1 h2).2
      have h6 : ((cell t t').card : ℝ) / k ≤ (cell t t').card :=
        div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hk)
      have h7 : (z : ℝ) < (cell t t').card + 1 := by push_cast at h5; linarith
      have h8 : z < (cell t t').card + 1 := by exact_mod_cast h7
      omega
  choose z hz1 hz2 using hZn
  choose Rc hRc1 hRc2 using fun t t' => exists_subset_card_eq (hz2 t t')
  have hdegZ : ∀ v, wdeg Z v = wdeg Y v := by
    intro v
    refine (hZ2 v).2 ?_
    cases v with
    | inl t => exact ⟨e t, by rw [hYl]; simp⟩
    | inr t => exact ⟨e t, by rw [hYr]; simp⟩
  have hmem : ∀ p t t', p ∈ Rc t t' → p ∈ R ∧ x p = t ∧ y p = t' := fun p t t' h => mem_filter.1 (hRc1 t t' h)
  refine ⟨R.filter fun p => p ∈ Rc (x p) (y p), filter_subset _ _, fun t => ?_, fun t' => ?_⟩
  · have h1 : ((R.filter fun p => p ∈ Rc (x p) (y p)).filter fun p => x p = t).card = ∑ t', z t t' := by
      rw [card_eq_sum_card_fiberwise (f := y) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      refine sum_congr rfl fun t' _ => ?_
      rw [← hRc2 t t']
      congr 1; ext p
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨⟨-, h1⟩, rfl⟩, rfl⟩; exact h1
      · intro h
        obtain ⟨h1, rfl, rfl⟩ := hmem p t t' h
        exact ⟨⟨⟨h1, h⟩, rfl⟩, rfl⟩
    have h2 : ((∑ t', z t t' : ℕ) : ℝ) = e t := by
      rw [← hYl t, ← hdegZ, hdegl Z hZ]; push_cast
      exact sum_congr rfl fun t' _ => (hz1 t t').symm
    rw [h1]; exact_mod_cast h2
  · have h1 : ((R.filter fun p => p ∈ Rc (x p) (y p)).filter fun p => y p = t').card = ∑ t, z t t' := by
      rw [card_eq_sum_card_fiberwise (f := x) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      refine sum_congr rfl fun t _ => ?_
      rw [← hRc2 t t']
      congr 1; ext p
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨⟨-, h1⟩, rfl⟩, rfl⟩; exact h1
      · intro h
        obtain ⟨h1, rfl, rfl⟩ := hmem p t t' h
        exact ⟨⟨⟨h1, h⟩, rfl⟩, rfl⟩
    have h2 : ((∑ t, z t t' : ℕ) : ℝ) = e t' := by
      rw [← hYr t', ← hdegZ, hdegr Z hZ]; push_cast
      exact sum_congr rfl fun t _ => (hz1 t t').symm
    rw [h1]; exact_mod_cast h2

/-- **All the levels.** -/
theorem colour (x y : β → T) (e : T → ℕ) (k : ℕ) : ∀ R : Finset β,
    (∀ t, (R.filter fun p => x p = t).card = k * e t) → (∀ t, (R.filter fun p => y p = t).card = k * e t) →
    ∃ c : β → ℕ, (∀ p ∈ R, c p < k) ∧ ∀ j < k, ∀ t, (R.filter fun p => c p = j ∧ x p = t).card = e t ∧
      (R.filter fun p => c p = j ∧ y p = t).card = e t := by
  induction k with
  | zero =>
    intro R hx _
    refine ⟨fun _ => 0, fun p hp => ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    have h : (R.filter fun p' => x p' = x p) = ∅ := card_eq_zero.1 ((hx (x p)).trans (Nat.zero_mul _))
    have h' : p ∈ R.filter fun p' => x p' = x p := mem_filter.2 ⟨hp, rfl⟩
    rw [h] at h'; exact absurd h' (notMem_empty _)
  | succ k ih =>
    intro R hx hy
    obtain ⟨R₁, hR₁, h1, h2⟩ := peel R x y e (Nat.succ_pos k) hx hy
    have hsd : ∀ (g : β → T) t, (R.filter fun p => g p = t).card = (k + 1) * e t →
        (R₁.filter fun p => g p = t).card = e t → ((R \ R₁).filter fun p => g p = t).card = k * e t := by
      intro g t h3 h4
      have h5 : (R \ R₁).filter (fun p => g p = t) = (R.filter fun p => g p = t) \ R₁.filter fun p => g p = t := by
        ext p; simp only [mem_filter, mem_sdiff]; tauto
      rw [h5, card_sdiff_of_subset (filter_subset_filter _ hR₁), h3, h4]
      rw [Nat.succ_mul]; omega
    obtain ⟨c, hc1, hc2⟩ := ih (R \ R₁) (fun t => hsd x t (hx t) (h1 t)) (fun t => hsd y t (hy t) (h2 t))
    refine ⟨fun p => if p ∈ R₁ then k else c p, fun p hp => ?_, fun j hj t => ?_⟩
    · show (if p ∈ R₁ then k else c p) < k + 1
      split_ifs with h
      · omega
      · have := hc1 p (mem_sdiff.2 ⟨hp, h⟩); omega
    · have key : ∀ g : β → T, (∀ t, (R₁.filter fun p => g p = t).card = e t) →
          (∀ j < k, ((R \ R₁).filter fun p => c p = j ∧ g p = t).card = e t) →
          (R.filter fun p => (if p ∈ R₁ then k else c p) = j ∧ g p = t).card = e t := by
        intro g hg1 hg2
        by_cases hjk : j = k
        · rw [← hg1 t]
          congr 1; ext p
          simp only [mem_filter]
          constructor
          · rintro ⟨h3, h4, h5⟩
            by_cases h : p ∈ R₁
            · exact ⟨h, h5⟩
            · rw [if_neg h] at h4
              have := hc1 p (mem_sdiff.2 ⟨h3, h⟩); omega
          · rintro ⟨h3, h4⟩; exact ⟨hR₁ h3, by rw [if_pos h3, hjk], h4⟩
        · rw [← hg2 j (by omega)]
          congr 1; ext p
          simp only [mem_filter, mem_sdiff]
          constructor
          · rintro ⟨h3, h4, h5⟩
            by_cases h : p ∈ R₁
            · rw [if_pos h] at h4; exact absurd h4.symm hjk
            · rw [if_neg h] at h4; exact ⟨⟨h3, h⟩, h4, h5⟩
          · rintro ⟨⟨h3, h⟩, h4, h5⟩; exact ⟨h3, by rw [if_neg h]; exact h4, h5⟩
      exact ⟨key x h1 fun j hj => (hc2 j hj t).1, key y h2 fun j hj => (hc2 j hj t).2⟩

/-- **Design of the remaining pieces.** -/
theorem design (R : Finset β) (u v : β → T) (e : T → ℕ) (k : ℕ)
    (h : ∀ t, (R.filter fun p => u p = t).card + (R.filter fun p => v p = t).card = 2 * k * e t) :
    ∃ (f : β → Bool) (c : β → ℕ), (∀ p ∈ R, c p < k) ∧ ∀ j < k, ∀ t,
      (R.filter fun p => c p = j ∧ sd u v (f p) p = t).card = e t ∧
        (R.filter fun p => c p = j ∧ sd u v (!f p) p = t).card = e t := by
  obtain ⟨f, hf⟩ := euler R u v fun t => by
    rw [sum_add_distrib, ← card_filter, ← card_filter, h t, mul_assoc]; exact even_two_mul _
  have h1 : ∀ t, (R.filter fun p => sd u v (f p) p = t).card = k * e t ∧
      (R.filter fun p => sd u v (!f p) p = t).card = k * e t := by
    intro t
    have h2 := hf t
    rw [← card_filter, ← card_filter] at h2
    have h3 : (R.filter fun p => sd u v (f p) p = t).card + (R.filter fun p => sd u v (!f p) p = t).card =
        (R.filter fun p => u p = t).card + (R.filter fun p => v p = t).card := by
      simp only [card_filter]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      cases f p
      · rfl
      · rw [add_comm]; rfl
    rw [h t, mul_assoc] at h3
    omega
  obtain ⟨c, hc1, hc2⟩ := colour (fun p => sd u v (f p) p) (fun p => sd u v (!f p) p) e k R
    (fun t => (h1 t).1) fun t => (h1 t).2
  exact ⟨f, c, hc1, hc2⟩

end Combined.Lev
