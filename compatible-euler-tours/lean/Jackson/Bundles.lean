module

public import Jackson.Finish

/-! # Existence of reserved edges -/

@[expose] public section

namespace Jackson
open Function Finset

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- A bundle of `lam` partial matchings between two sets of `t` points, avoiding a sparse graph. -/
lemma bundle_exists {t : ℕ} [NeZero t] (φ ψ : ZMod t → V) (hφ : Injective φ) (hψ : Injective ψ) (W : SimpleGraph V) {δ lam : ℕ}
    (hW : ∀ x, dg W x ≤ δ) (hl : 2 * lam ≤ t) :
    ∃ E : Finset (V × V), (∀ e ∈ E, (∃ a a', e = (φ a, ψ a')) ∧ ¬ W.Adj e.1 e.2) ∧ (∀ x, (E.filter fun e => e.1 = x).card ≤ lam) ∧
      (∀ x, (E.filter fun e => e.2 = x).card ≤ lam) ∧ lam * (t - 2 * δ) ≤ E.card := by
  let bad : ZMod t → Finset (ZMod t) := fun r => univ.filter fun a => W.Adj (φ a) (ψ (a + r))
  have s1 : ∑ r, (bad r).card ≤ t * δ := by
    have e1 : ∑ r, (bad r).card = ∑ a, (univ.filter fun r => W.Adj (φ a) (ψ (a + r))).card := by
      simp only [bad, card_filter]; exact sum_comm
    rw [e1]
    refine (sum_le_card_nsmul _ _ δ fun a _ => ?_).trans (by rw [card_univ, ZMod.card, smul_eq_mul])
    refine le_trans ?_ (hW (φ a))
    refine card_le_card_of_injOn (fun r => ψ (a + r)) (fun r hr => ?_) fun r _ r' _ h => add_left_cancel (hψ h)
    simpa using hr
  let R := univ.filter fun r => (bad r).card ≤ 2 * δ
  have s2 : lam ≤ R.card := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod t))) (fun r => (bad r).card ≤ 2 * δ)
    rw [card_univ, ZMod.card] at h1
    have h2 : (univ.filter fun r => ¬ (bad r).card ≤ 2 * δ).card * (2 * δ + 1) ≤ t * δ := by
      refine le_trans ?_ s1
      rw [← smul_eq_mul, ← sum_const]
      refine (sum_le_sum fun r hr => ?_).trans (sum_le_sum_of_subset (subset_univ _))
      have := (mem_filter.1 hr).2; omega
    set y := (univ.filter fun r => ¬ (bad r).card ≤ 2 * δ).card
    have h3 : 2 * y ≤ t := by
      by_contra hc
      push Not at hc
      nlinarith
    change lam ≤ (univ.filter fun r => (bad r).card ≤ 2 * δ).card
    omega
  obtain ⟨R', r1, r2⟩ := exists_subset_card_eq s2
  let g : ZMod t × ZMod t → V × V := fun p => (φ p.2, ψ (p.2 + p.1))
  have gi : Injective g := fun p p' h => by
    have h1 := hφ (Prod.ext_iff.1 h).1
    have h2 := hψ (Prod.ext_iff.1 h).2
    rw [h1] at h2
    exact Prod.ext (add_left_cancel h2) h1
  let X := (R' ×ˢ univ).filter fun p : ZMod t × ZMod t => ¬ W.Adj (φ p.2) (ψ (p.2 + p.1))
  refine ⟨X.image g, fun e he => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact ⟨⟨_, _, rfl⟩, (mem_filter.1 hp).2⟩
  · rw [← r2, filter_image, card_image_of_injective _ gi]
    refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.1 (mem_filter.1 (mem_filter.1 hp).1).1).1) fun p hp p' hp' h => ?_
    have h1 := (mem_filter.1 hp).2
    have h2 := (mem_filter.1 hp').2
    exact Prod.ext h (hφ (h1.trans h2.symm))
  · rw [← r2, filter_image, card_image_of_injective _ gi]
    refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.1 (mem_filter.1 (mem_filter.1 hp).1).1).1) fun p hp p' hp' h => ?_
    have h1 := (mem_filter.1 hp).2
    have h2 := (mem_filter.1 hp').2
    have h3 := hψ (h1.trans h2.symm)
    rw [h] at h3
    exact Prod.ext h (add_right_cancel h3)
  · rw [card_image_of_injective _ gi]
    have e1 : X.card = ∑ r ∈ R', (univ.filter fun a => ¬ W.Adj (φ a) (ψ (a + r))).card := by
      simp only [X, card_filter]; rw [sum_product]
    rw [e1, ← r2, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun r hr => ?_
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod t))) (fun a => W.Adj (φ a) (ψ (a + r)))
    rw [card_univ, ZMod.card] at h1
    have h2 : (bad r).card ≤ 2 * δ := (mem_filter.1 (r1 hr)).2
    simp only [bad] at h2; omega

open Classical in
lemma dg_le_add {A B C : SimpleGraph V} (h : ∀ x y, C.Adj x y → A.Adj x y ∨ B.Adj x y) (x : V) : dg C x ≤ dg A x + dg B x := by
  refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
  rcases h x y (mem_filter.1 hy).2 with h | h
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)

/-- The graph of all edges of a family of sets of pairs. -/
def fam {τ : Type} (E : τ → Finset (V × V)) (s : Set τ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ l ∈ s, (x, y) ∈ E l ∨ (y, x) ∈ E l
  symm := ⟨fun _ _ ⟨h, l, hl, h'⟩ => ⟨h.symm, l, hl, h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- A family of pairwise disjoint bundles. -/
theorem family_exists {τ : Type} [Fintype τ] {t : ℕ} [NeZero t] (φ ψ : τ → ZMod t → V) (hφ : ∀ l, Injective (φ l)) (hψ : ∀ l, Injective (ψ l))
    (W : SimpleGraph V) {δ lam κ : ℕ} (hW : ∀ x, dg W x ≤ δ) (hl : 2 * lam ≤ t)
    (hκ : ∀ x, ∑ l, ((if ∃ a, φ l a = x then 1 else 0) + (if ∃ a, ψ l a = x then 1 else 0)) ≤ κ) :
    ∃ E : τ → Finset (V × V), (∀ l, ∀ e ∈ E l, (∃ a a', e = (φ l a, ψ l a')) ∧ ¬ W.Adj e.1 e.2) ∧
      (∀ l x, ((E l).filter fun e => e.1 = x).card ≤ lam) ∧ (∀ l x, ((E l).filter fun e => e.2 = x).card ≤ lam) ∧
      (∀ l, lam * (t - 2 * (δ + κ * lam)) ≤ (E l).card) ∧ (∀ x, dg (fam E Set.univ) x ≤ κ * lam) ∧
      ∀ l l', l ≠ l' → ∀ x y, (x, y) ∈ E l → x ≠ y → (x, y) ∉ E l' ∧ (y, x) ∉ E l' := by
  have main : ∀ s : Finset τ, ∃ E : τ → Finset (V × V), (∀ l ∈ s, ∀ e ∈ E l, (∃ a a', e = (φ l a, ψ l a')) ∧ ¬ W.Adj e.1 e.2) ∧
      (∀ l ∈ s, ∀ x, ((E l).filter fun e => e.1 = x).card ≤ lam) ∧ (∀ l ∈ s, ∀ x, ((E l).filter fun e => e.2 = x).card ≤ lam) ∧
      (∀ l ∈ s, lam * (t - 2 * (δ + κ * lam)) ≤ (E l).card) ∧
      (∀ x, dg (fam E s) x ≤ (∑ l ∈ s, ((if ∃ a, φ l a = x then 1 else 0) + (if ∃ a, ψ l a = x then 1 else 0))) * lam) ∧
      ∀ l ∈ s, ∀ l' ∈ s, l ≠ l' → ∀ x y, (x, y) ∈ E l → x ≠ y → (x, y) ∉ E l' ∧ (y, x) ∉ E l' := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp, fun x => by simp [dg, fam], by simp⟩
    | @insert l₀ s hn ih =>
      obtain ⟨E, e1, e2, e3, e4, e5, e6⟩ := ih
      have hd : ∀ x, dg (W ⊔ fam E s) x ≤ δ + κ * lam := fun x => by
        have h1 : dg (W ⊔ fam E s) x ≤ dg W x + dg (fam E s) x := by
          exact dg_le_add (fun x y h => h) x
        refine h1.trans (add_le_add (hW x) ((e5 x).trans (Nat.mul_le_mul_right _ ?_)))
        exact (sum_le_sum_of_subset (subset_univ s)).trans (hκ x)
      obtain ⟨E₀, f1, f2, f3, f4⟩ := bundle_exists (φ l₀) (ψ l₀) (hφ l₀) (hψ l₀) _ hd hl
      have ne : ∀ l ∈ s, l ≠ l₀ := fun l hl e => hn (e ▸ hl)
      have up : ∀ l ∈ s, update E l₀ E₀ l = E l := fun l hl => update_of_ne (ne l hl) _ _
      have dis : ∀ l ∈ s, ∀ x y, x ≠ y → (x, y) ∈ E₀ → (x, y) ∉ E l ∧ (y, x) ∉ E l := fun l hl x y hxy h => by
        have := (f1 _ h).2
        refine ⟨fun h' => this (Or.inr ⟨hxy, l, hl, Or.inl h'⟩), fun h' => this (Or.inr ⟨hxy, l, hl, Or.inr h'⟩)⟩
      refine ⟨update E l₀ E₀, ?_, ?_, ?_, ?_, fun x => ?_, ?_⟩
      · intro l hl; rcases mem_insert.1 hl with rfl | hl
        · rw [update_self]; exact fun e he => ⟨(f1 e he).1, fun h => (f1 e he).2 (Or.inl h)⟩
        · rw [up l hl]; exact e1 l hl
      · intro l hl; rcases mem_insert.1 hl with rfl | hl
        · rw [update_self]; exact f2
        · rw [up l hl]; exact e2 l hl
      · intro l hl; rcases mem_insert.1 hl with rfl | hl
        · rw [update_self]; exact f3
        · rw [up l hl]; exact e3 l hl
      · intro l hl; rcases mem_insert.1 hl with rfl | hl
        · rw [update_self]; exact f4
        · rw [up l hl]; exact e4 l hl
      · rw [sum_insert hn, add_mul, add_comm]
        have hsub : (univ.filter fun y => (fam (update E l₀ E₀) (insert l₀ s : Finset τ)).Adj x y) ⊆
            (univ.filter fun y => (fam E s).Adj x y) ∪ (((E₀.filter fun e => e.1 = x).image Prod.snd) ∪ ((E₀.filter fun e => e.2 = x).image Prod.fst)) := by
          intro y hy
          obtain ⟨hxy, l, hl, h⟩ := (mem_filter.1 hy).2
          rcases mem_insert.1 (mem_coe.1 hl) with rfl | hl
          · rw [update_self] at h
            refine mem_union_right _ ?_
            rcases h with h | h
            · exact mem_union_left _ (mem_image.2 ⟨_, mem_filter.2 ⟨h, rfl⟩, rfl⟩)
            · exact mem_union_right _ (mem_image.2 ⟨_, mem_filter.2 ⟨h, rfl⟩, rfl⟩)
          · rw [up l hl] at h
            exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hxy, l, hl, h⟩)
        have c1 : ((E₀.filter fun e => e.1 = x).image Prod.snd).card ≤ (if ∃ a, φ l₀ a = x then 1 else 0) * lam := by
          split_ifs with h
          · rw [one_mul]; exact card_image_le.trans (f2 x)
          · have : (E₀.filter fun e => e.1 = x) = ∅ := filter_eq_empty_iff.2 fun e he h' => by
              obtain ⟨a, a', rfl⟩ := (f1 e he).1; exact h ⟨a, h'⟩
            rw [this]; simp
        have c2 : ((E₀.filter fun e => e.2 = x).image Prod.fst).card ≤ (if ∃ a, ψ l₀ a = x then 1 else 0) * lam := by
          split_ifs with h
          · rw [one_mul]; exact card_image_le.trans (f3 x)
          · have : (E₀.filter fun e => e.2 = x) = ∅ := filter_eq_empty_iff.2 fun e he h' => by
              obtain ⟨a, a', rfl⟩ := (f1 e he).1; exact h ⟨a', h'⟩
            rw [this]; simp
        refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add (e5 x) ((card_union_le _ _).trans ?_)))
        rw [add_mul]; exact add_le_add c1 c2
      · intro l hl l' hl' hne x y hxy hne'
        rcases mem_insert.1 hl with e | hls <;> rcases mem_insert.1 hl' with e' | hls'
        · exact absurd (e.trans e'.symm) hne
        · subst e; rw [update_self] at hxy; rw [up l' hls']; exact dis l' hls' x y hne' hxy
        · subst e'; rw [up l hls] at hxy; rw [update_self]
          exact ⟨fun h => (dis l hls x y hne' h).1 hxy, fun h => (dis l hls y x hne'.symm h).2 hxy⟩
        · rw [up l hls] at hxy; rw [up l' hls']; exact e6 l hls l' hls' hne x y hxy hne'
  obtain ⟨E, e1, e2, e3, e4, e5, e6⟩ := main univ
  refine ⟨E, fun l => e1 l (mem_univ _), fun l => e2 l (mem_univ _), fun l => e3 l (mem_univ _), fun l => e4 l (mem_univ _), fun x => ?_,
    fun l l' => e6 l (mem_univ _) l' (mem_univ _)⟩
  have := (e5 x).trans (Nat.mul_le_mul_right lam (hκ x))
  rwa [coe_univ] at this

end Jackson
