module

public import RuskeySavage.Merging.Connections.NearSquares
public import RuskeySavage.Merging.Connections.LoopErasure

@[expose] public section

/-!
# The lemma on disjoint connections: from the walks to the paths

The walks chosen by `draw` have no failure and no conflict. After erasing the loops they give the disjoint simple
paths of the lemma on disjoint connections, with the local count of the visits and the property of proximity.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Paths

open Finset SimpleGraph RuskeySavage Combined Combined.Skel Combined.Mix
open Classical

variable {n : ℕ} {a B C : ℝ} {k : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι : Type} [Fintype ι]
  {inn out : ι → Place n} {lev : ι → ZMod k} {W : Sym2 (Place n) → ℝ} {l : ℕ}
  {H H₀ J₁ J₂ T L : ℕ} {Fam : SkelSquare ι → Prop} {S : Finset ι} {Δ : Type} [Fintype Δ]
  {st gl : Δ → ι} {len : Δ → ℕ}

/-- Walks without failure and without conflict. -/
structure Good (inn out : ι → Place n) (W : Sym2 (Place n) → ℝ) (S : Finset ι) (T H₀ J₁ J₂ : ℕ)
    (st gl : Δ → ι) (len : Δ → ℕ) (ω : ∀ i, Fin (len i + 1) → ι) : Prop where
  ne : ∀ i, bridge (passM inn out W) (len i) (st i) (gl i) (ω i) ≠ 0
  ok : ∀ i, ¬ fail S (univ.filter fun z => ∃ s ∈ S, Near inn out J₁ z s)
    (fun x y => Near inn out (2 * H₀) x y) T J₂ len i ω
  free : ∀ i j, ¬ clash (fun x y => Near inn out (2 * H₀) x y) T J₂ len i j ω

section

variable (hD : LevelData a B C k M o P Lk inn out lev W l) (hq : Sqs inn out H Fam S)
  (hQ : Dem (passM inn out W) l T L S st gl len) (hlen : ∀ i, 2 * T ≤ len i)
  {ω : ∀ i, Fin (len i + 1) → ι} (hω : Good inn out W S T H₀ J₁ J₂ st gl len ω)
include hD hq hQ hlen hω

/-- The position at time zero is the end. -/
lemma pos_zero (e : Bool) (i : Δ) : pos e (ω i) 0 = en st gl e i := by
  obtain ⟨h1, h2, -⟩ := bridge_ne (hω.ne i)
  cases e
  · show ex (rv (ω i)) 0 = gl i
    rw [ex_rv _ (Nat.zero_le _), Nat.sub_zero]; exact h2
  · exact h1

/-- After `τ` steps from an end one is at distance at most `τ`. -/
lemma pos_near (e : Bool) (i : Δ) (τ : ℕ) (hτ : τ ≤ len i) : Near inn out τ (en st gl e i) (pos e (ω i) τ) := by
  obtain ⟨h1, h2, h3⟩ := bridge_ne (hω.ne i)
  induction τ with
  | zero => rw [pos_zero hD hq hQ hlen hω]; exact near_refl _ _
  | succ τ ih =>
    refine near_trans (ih (by omega)) ?_
    cases e
    · show Near inn out 1 (ex (rv (ω i)) τ) (ex (rv (ω i)) (τ + 1))
      rw [ex_rv _ (by omega), ex_rv _ hτ]
      have h4 := h3 (len i - (τ + 1)) (by omega)
      rw [show len i - (τ + 1) + 1 = len i - τ by omega] at h4
      exact dir_near hD false h4
    · exact dir_near hD true (h3 τ (by omega))

/-- A visit to `S` at a time counted from an end is the end itself. -/
lemma pos_mem_S {e : Bool} {i : Δ} {τ : ℕ} (hτ : τ + T ≤ len i) (h : pos e (ω i) τ ∈ S) :
    pos e (ω i) τ = en st gl e i := by
  by_cases h0 : τ = 0
  · subst h0; exact pos_zero hD hq hQ hlen hω e i
  · exact absurd (Or.inl ⟨e, τ, by omega, hτ, h⟩) (hω.ok i)

/-- An instant near a square is among the first steps from an end on this square. -/
lemma pos_prox (h1 : J₁ + J₂ ≤ H) {e : Bool} {i : Δ} {τ : ℕ} (hτ : τ + T ≤ len i) {q : SkelSquare ι}
    (hF : Fam q) {z : ι} (hz : z ∈ q.pieces) (hn : Near inn out J₁ (pos e (ω i) τ) z) :
    τ < J₂ ∧ en st gl e i ∈ q.pieces := by
  have h2 : τ < J₂ := by
    by_contra hc
    refine hω.ok i (Or.inr (Or.inl ⟨e, τ, by omega, hτ, mem_filter.2 ⟨mem_univ _, z, ?_, hn⟩⟩))
    exact (hq.mem z).2 ⟨q, hF, hz⟩
  refine ⟨h2, ?_⟩
  obtain ⟨q', hF', hq'⟩ := (hq.mem _).1 (hQ.en_mem e i)
  by_cases hne : q' = q
  · rw [← hne]; exact hq'
  · exact absurd (near_mono (by omega) (near_trans (pos_near hD hq hQ hlen hω e i τ (by omega)) hn))
      (hq.far q' q hF' hF hne _ hq' z hz)

/-- **The paths.** -/
theorem paths_of (h1 : J₁ + J₂ ≤ H) : ∃ path : Δ → List ι,
    (∀ i, (path i).head? = some (st i) ∧ (path i).getLast? = some (gl i) ∧ (path i).Nodup ∧
      (path i).IsChain fun x y => W s(out x, inn y) ≠ 0) ∧
    (∀ i j, i ≠ j → List.Disjoint (path i) (path j)) ∧
    (∀ i, ∀ x ∈ path i, x ∈ S → x = st i ∨ x = gl i) ∧
    (∀ i, ∀ x ∈ path i, ∃ e τ, τ + T ≤ len i ∧ pos e (ω i) τ = x) ∧
    ∀ i, ∀ m : ℕ, ∀ x, (path i)[m]? = some x → ∀ q, Fam q → (∃ z ∈ q.pieces, Near inn out J₁ x z) →
      (st i ∈ q.pieces ∧ m < J₂) ∨ (gl i ∈ q.pieces ∧ (path i).length ≤ m + J₂) := by
  choose path hp using fun i => erase (fun x y => W s(out x, inn y) ≠ 0) (len i) (ex (ω i))
    (bridge_ne (hω.ne i)).2.2
  -- the instant of a piece, read from one of the ends
  have hvis : ∀ i (m : ℕ) x, (path i)[m]? = some x → ∃ e τ, τ + T ≤ len i ∧ pos e (ω i) τ = x ∧
      (e = true → m ≤ τ) ∧ (e = false → (path i).length ≤ m + 1 + τ) := by
    intro i m x hx
    obtain ⟨s, hs, h2, h3, h4⟩ := (hp i).2.2.2.2 m x hx
    have := hlen i
    by_cases h5 : s + T ≤ len i
    · exact ⟨true, s, h5, h2, fun _ => h3, fun h => absurd h (by simp)⟩
    · refine ⟨false, len i - s, by omega, ?_, fun h => absurd h (by simp), fun _ => h4⟩
      show ex (rv (ω i)) (len i - s) = x
      rw [ex_rv _ (by omega), show len i - (len i - s) = s by omega]; exact h2
  have hvis' : ∀ i, ∀ x ∈ path i, ∃ e τ, τ + T ≤ len i ∧ pos e (ω i) τ = x := by
    intro i x hx
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨e, τ, h2, h3, -⟩ := hvis i m x hm
    exact ⟨e, τ, h2, h3⟩
  refine ⟨path, fun i => ?_, fun i j hij x hx hx' => ?_, fun i x hx hS => ?_, hvis', fun i m x hx q hF hz => ?_⟩
  · obtain ⟨h2, h3, h4, h5, -⟩ := hp i
    obtain ⟨e1, e2, -⟩ := bridge_ne (hω.ne i)
    exact ⟨by rw [h2, e1], by rw [h3, e2], h4, h5⟩
  · obtain ⟨e, τ, h2, h3⟩ := hvis' i x hx
    obtain ⟨e', τ', h4, h5⟩ := hvis' j x hx'
    exact hω.free i j ⟨hij, e, τ, e', τ', h2, h4, Or.inl (h3.trans h5.symm)⟩
  · obtain ⟨e, τ, h2, h3⟩ := hvis' i x hx
    subst h3
    have h4 := pos_mem_S hD hq hQ hlen hω h2 hS
    rw [h4]
    cases e
    · exact Or.inr rfl
    · exact Or.inl rfl
  · obtain ⟨e, τ, h2, h3, h4, h5⟩ := hvis i m x hx
    obtain ⟨z, hz, hn⟩ := hz
    subst h3
    obtain ⟨h6, h7⟩ := pos_prox hD hq hQ hlen hω h1 h2 hF hz hn
    cases e
    · exact Or.inr ⟨h7, by have := h5 rfl; omega⟩
    · exact Or.inl ⟨h7, by have := h4 rfl; omega⟩

/-- **The local count of the visits**, for the set of all the visits. -/
theorem local_count (h1 : 2 * (H₀ + J₂) ≤ H) {D : Finset ι}
    (hDm : ∀ x ∈ D, x ∈ S ∨ ∃ i e τ, τ + T ≤ len i ∧ pos e (ω i) τ = x) (x : ι) :
    (D.filter fun y => Near inn out H₀ x y).card ≤ 6 * J₂ + 4 := by
  -- the ends close to `x`
  let Q : Finset (Bool × Δ) := univ.filter fun p => Near inn out (H₀ + J₂) x (en st gl p.1 p.2)
  have hQ4 : Q.card ≤ 4 := by
    refine le_trans ?_ (hq.card_near h1 x)
    refine card_le_card_of_injOn (fun p => en st gl p.1 p.2) (fun p hp => ?_) ?_
    · exact mem_coe.2 (mem_filter.2 ⟨hQ.en_mem _ _, (mem_filter.1 (mem_coe.1 hp)).2⟩)
    · rintro ⟨e, i⟩ - ⟨e', i'⟩ - h
      simp only at h
      by_cases hi : i = i'
      · subst hi
        cases e <;> cases e'
        · rfl
        · exact absurd h.symm (hQ.ne i i)
        · exact absurd h (hQ.ne i i)
        · rfl
      · exact absurd h (hQ.en_ne hi e e')
  -- early visits
  let V₁ : Finset ι := (Q ×ˢ range J₂).image fun p => pos p.1.1 (ω p.1.2) p.2
  have hV₁ : V₁.card ≤ 4 * J₂ := by
    refine card_image_le.trans ?_
    rw [card_product, card_range]; exact Nat.mul_le_mul_right _ hQ4
  -- late visits: all from one demand
  let late : Δ → Bool → Finset ℕ := fun i e => (range (len i + 1)).filter fun τ =>
    J₂ ≤ τ ∧ τ + T ≤ len i ∧ Near inn out H₀ x (pos e (ω i) τ)
  have hlate : ∀ i e, (late i e).card ≤ J₂ := by
    intro i e
    by_cases hne : (late i e).Nonempty
    · obtain ⟨-, h3, h4, h5⟩ := mem_filter.1 ((late i e).min'_mem hne)
      set τ₀ := (late i e).min' hne
      have h6 : late i e ⊆ Ico τ₀ (τ₀ + J₂) := by
        intro τ hτ
        have h7 := (late i e).min'_le τ hτ
        obtain ⟨-, h8, h9, h10⟩ := mem_filter.1 hτ
        refine mem_Ico.2 ⟨h7, ?_⟩
        by_contra hc
        refine hω.ok i (Or.inr (Or.inr ⟨e, τ₀, τ - τ₀, by omega, by omega, ?_⟩))
        rw [show τ₀ + (τ - τ₀) = τ by omega]
        exact near_mono (by omega) (near_trans (near_symm h5) h10)
      refine (card_le_card h6).trans ?_
      rw [Nat.card_Ico]; omega
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  have hone : ∃ V₂ : Finset ι, V₂.card ≤ 2 * J₂ ∧ ∀ i e, ∀ τ ∈ late i e, pos e (ω i) τ ∈ V₂ := by
    by_cases hex : ∃ i e, (late i e).Nonempty
    · obtain ⟨i, e₀, τ₀, h0⟩ := hex
      refine ⟨(late i false).image (pos false (ω i)) ∪ (late i true).image (pos true (ω i)), ?_, ?_⟩
      · refine (card_union_le _ _).trans ?_
        have h2 := (card_image_le (s := late i false) (f := pos false (ω i))).trans (hlate i false)
        have h3 := (card_image_le (s := late i true) (f := pos true (ω i))).trans (hlate i true)
        omega
      · intro j e τ hτ
        have hij : j = i := by
          by_contra hne
          obtain ⟨-, h3, h4, h5⟩ := mem_filter.1 h0
          obtain ⟨-, h6, h7, h8⟩ := mem_filter.1 hτ
          exact hω.free j i ⟨hne, e, τ, e₀, τ₀, h7, h4, Or.inr ⟨h6, h3,
            near_mono (by omega) (near_trans (near_symm h8) h5)⟩⟩
        subst hij
        cases e
        · exact mem_union_left _ (mem_image_of_mem _ hτ)
        · exact mem_union_right _ (mem_image_of_mem _ hτ)
    · exact ⟨∅, by simp, fun i e τ hτ => absurd ⟨i, e, τ, hτ⟩ hex⟩
  obtain ⟨V₂, hV₂, hV₂'⟩ := hone
  have hsub : (D.filter fun y => Near inn out H₀ x y) ⊆ (S.filter fun y => Near inn out H₀ x y) ∪ (V₁ ∪ V₂) := by
    intro y hy
    obtain ⟨h2, h3⟩ := mem_filter.1 hy
    rcases hDm y h2 with h4 | ⟨i, e, τ, h4, rfl⟩
    · exact mem_union_left _ (mem_filter.2 ⟨h4, h3⟩)
    · refine mem_union_right _ ?_
      by_cases h5 : τ < J₂
      · refine mem_union_left _ (mem_image.2 ⟨((e, i), τ), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩,
          mem_range.2 h5⟩, rfl⟩)
        exact near_mono (by omega) (near_trans h3
          (near_symm (pos_near hD hq hQ hlen hω e i τ (by omega))))
      · exact mem_union_right _ (hV₂' i e τ (mem_filter.2 ⟨mem_range.2 (by omega), by omega, h4, h3⟩))
  have h2 := hq.card_near (r := H₀) (by omega) x
  have h3 := card_union_le (S.filter fun y => Near inn out H₀ x y) (V₁ ∪ V₂)
  have h4 := card_union_le V₁ V₂
  have h5 := card_le_card hsub
  omega

omit hD hq hQ hlen hω in
/-- **Mass of the touched pieces**: the mass of the touched pieces is at most that of `S` plus that of the visits. -/
theorem mass_count {D : Finset ι} (hL : ∀ i, len i ≤ L) (ω : ∀ i, Fin (len i + 1) → ι)
    (hDm : ∀ x ∈ D, x ∈ S ∨ ∃ i e τ, τ + T ≤ len i ∧ pos e (ω i) τ = x)
    {U : ι → ι → ℝ} (hU : ∀ x y, 0 ≤ U x y) (j : ℕ) (x : ι) :
    iterP U j (indS D) x ≤ iterP U j (indS S) x + ∑ i, ∑ e : Bool, ∑ τ ∈ range (L + 1),
      if τ + T ≤ len i then iterP U j (indS {pos e (ω i) τ}) x else 0 := by
  have hp : ∀ y, 0 ≤ iterP U j (indS {y}) x := fun y => it_nonneg hU (indS_nonneg _) j x
  have hs : ∀ R : Finset ι, iterP U j (indS R) x = ∑ y ∈ R, iterP U j (indS {y}) x := fun R => by
    rw [ind_sum R]; exact it_sum R (fun y => indS {y}) j x
  rw [hs D, hs S]
  -- the visits, as a finite set of labels
  let R : Finset (Δ × Bool × ℕ) := (univ ×ˢ (univ ×ˢ range (L + 1))).filter fun p => p.2.2 + T ≤ len p.1
  have h1 : D ⊆ S ∪ R.image fun p => pos p.2.1 (ω p.1) p.2.2 := by
    intro y hy
    rcases hDm y hy with h | ⟨i, e, τ, h2, rfl⟩
    · exact mem_union_left _ h
    · refine mem_union_right _ (mem_image.2 ⟨(i, e, τ), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _,
        mem_product.2 ⟨mem_univ _, mem_range.2 (show τ < L + 1 by have := hL i; omega)⟩⟩, h2⟩, rfl⟩)
  refine (sum_le_sum_of_subset_of_nonneg h1 fun y _ _ => hp y).trans ?_
  have h2 := sum_union_inter (s₁ := S) (s₂ := R.image fun p => pos p.2.1 (ω p.1) p.2.2)
    (f := fun y => iterP U j (indS {y}) x)
  have h3 : 0 ≤ ∑ y ∈ S ∩ R.image fun p => pos p.2.1 (ω p.1) p.2.2, iterP U j (indS {y}) x :=
    sum_nonneg fun y _ => hp y
  have h4 : ∑ y ∈ R.image fun p => pos p.2.1 (ω p.1) p.2.2, iterP U j (indS {y}) x ≤
      ∑ p ∈ R, iterP U j (indS {pos p.2.1 (ω p.1) p.2.2}) x :=
    sum_image_le_of_nonneg (g := fun p : Δ × Bool × ℕ => pos p.2.1 (ω p.1) p.2.2)
      (f := fun y => iterP U j (indS {y}) x) fun y _ => hp y
  have h5 : ∑ p ∈ R, iterP U j (indS {pos p.2.1 (ω p.1) p.2.2}) x = ∑ i, ∑ e : Bool, ∑ τ ∈ range (L + 1),
      if τ + T ≤ len i then iterP U j (indS {pos e (ω i) τ}) x else 0 := by
    rw [sum_filter, sum_product]
    exact sum_congr rfl fun i _ => sum_product _ _ _
  linarith

end

end Combined.Paths
