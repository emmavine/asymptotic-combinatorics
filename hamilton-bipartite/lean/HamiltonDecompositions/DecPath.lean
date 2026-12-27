module

public import HamiltonDecompositions.RowOne
public import HamiltonDecompositions.DecPsi

/-!
# The paths outside a set of points

`V` is a matching of `S`, `G` a matching of `S \ B`. The path of `y` is `y, V (G y), V (G (V (G y))), …` until it enters
`B`. `longP s y`: it has not entered `B` after `s` steps; `hitP h₀ s y`: one of the first `s` edges of `G` arrives at `h₀`.

* `long_count`: there are at most `#S / s` long paths;
* `hit_le`: in a family of matchings `G` where an edge has probability at most `δ` given at most `ℓ` other edges, the
  probability of `hitP h₀ s y` is at most `s δ`.
-/

@[expose] public section

namespace HamiltonDecompositions.Crs

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff)
open HamiltonDecompositions.LH
open scoped Classical

noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {B S : Finset α} {V G M : Perm α} {h₀ : α}

/-- The path has not entered `B` after `s` steps. -/
def longP (V G : Perm α) (B : Finset α) : ℕ → α → Prop
  | 0, _ => True
  | s + 1, y => V (G y) ∉ B ∧ longP V G B s (V (G y))

/-- One of the first `s` edges of the path arrives at `h₀`. -/
def hitP (V G : Perm α) (B : Finset α) (h₀ : α) : ℕ → α → Prop
  | 0, _ => False
  | s + 1, y => G y = h₀ ∨ (V (G y) ∉ B ∧ hitP V G B h₀ s (V (G y)))

theorem Reach.hit (hV : ∀ x, V (V x) = x) {y w : α} (h : Reach V G B y w) :
    ∀ s, ¬longP V G B s y → hitP V G B (V w) s y := by
  induction h with
  | base _ =>
    intro s hs
    cases s with
    | zero => exact absurd trivial hs
    | succ s => exact Or.inl (hV _).symm
  | step hb _ ih =>
    intro s hs
    cases s with
    | zero => exact absurd trivial hs
    | succ s => exact Or.inr ⟨hb, ih s fun h => hs ⟨hb, h⟩⟩

/-- The points of a long path are outside `B`. -/
theorem long_mem (hV : V ∈ mOn S) (hG : G ∈ mOn (S \ B)) : ∀ (s : ℕ) (y : α), y ∈ S \ B → longP V G B s y → ∀ i ≤ s,
    (fun x => V (G x))^[i] y ∈ S \ B := by
  intro s
  induction s with
  | zero => intro y hy _ i hi; have : i = 0 := by omega
            subst this; exact hy
  | succ s ih =>
    intro y hy h i hi
    cases i with
    | zero => exact hy
    | succ i =>
      rw [Function.iterate_succ_apply]
      refine ih _ (mem_sdiff.2 ⟨?_, h.1⟩) h.2 i (by omega)
      exact mOn_apply_mem hV (mem_sdiff.1 (mOn_apply_mem hG hy)).1

/-- **Few paths are long.** -/
theorem long_count (hV : V ∈ mOn S) (hG : G ∈ mOn (S \ B)) (hBS : B ⊆ S) (s : ℕ) :
    (B.filter fun p => V p ∉ B ∧ longP V G B s (V p)).card * s ≤ S.card := by
  set W : α → α := fun x => V (G x) with hW
  have hWinj : Function.Injective W := V.injective.comp G.injective
  set P := B.filter fun p => V p ∉ B ∧ longP V G B s (V p) with hP
  have hpath : ∀ p ∈ P, ∀ i ≤ s, W^[i] (V p) ∈ S \ B := by
    intro p hp i hi
    obtain ⟨hpB, h1, h2⟩ := mem_filter.1 hp
    exact long_mem hV hG s _ (mem_sdiff.2 ⟨mOn_apply_mem hV (hBS hpB), h1⟩) h2 i hi
  have key : ∀ p ∈ P, ∀ p' ∈ P, ∀ d < s, V p = W^[d] (V p') → d = 0 := by
    intro p hp p' hp' d hd e
    by_contra h0
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [Function.iterate_succ_apply'] at e
    have h1 : p = G (W^[d] (V p')) := V.injective e
    have h2 := mOn_apply_mem hG (hpath p' hp' d (by omega))
    rw [← h1] at h2
    exact (mem_sdiff.1 h2).2 (mem_filter.1 hp).1
  have hcard : (P ×ˢ range s).card ≤ (S \ B).card := by
    refine card_le_card_of_injOn (fun x => W^[x.2] (V x.1)) (fun x hx => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hx)
      exact mem_coe.2 (hpath _ h1 _ (mem_range.1 h2).le)
    · have main : ∀ p ∈ P, ∀ p' ∈ P, ∀ i j, i < s → j < s → i ≤ j → W^[i] (V p) = W^[j] (V p') → p = p' ∧ i = j := by
        intro p hp p' hp' i j hi hj hij e
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
        rw [Function.iterate_add_apply] at e
        have h1 := (hWinj.iterate i) e
        have h2 := key p hp p' hp' d (by omega) h1
        subst h2
        exact ⟨V.injective h1, rfl⟩
      rintro ⟨p, i⟩ hx ⟨p', j⟩ hx' e
      obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hx)
      obtain ⟨h1', h2'⟩ := mem_product.1 (mem_coe.1 hx')
      dsimp only at h1 h2 h1' h2' e
      rw [mem_range] at h2 h2'
      rcases le_total i j with h | h
      · obtain ⟨a, b⟩ := main p h1 p' h1' i j h2 h2' h e
        exact Prod.ext a b
      · obtain ⟨a, b⟩ := main p' h1' p h1 j i h2' h2 h e.symm
        exact Prod.ext a.symm b.symm
  rw [card_product, card_range] at hcard
  exact hcard.trans (card_le_card sdiff_subset)

/-! ## The probability of a hit -/

/-- The edges of `l` are the revealed edges of a path which is now at `y`. -/
structure Inv (V : Perm α) (B S : Finset α) (l : List (α × α)) (y : α) : Prop where
  mem : y ∈ S \ B
  pts : ∀ e ∈ l, e.1 ∈ S \ B ∧ e.2 ∈ S \ B ∧ e.1 ≠ e.2
  dj : l.Pairwise Dj
  new : ∀ e ∈ l, y ≠ e.1 ∧ y ≠ e.2
  snd : ∀ e ∈ l, V e.2 = y ∨ ∃ f ∈ l, V e.2 = f.1
  now : V y ∈ B ∨ ∃ f ∈ l, V y = f.2
  fst : ∀ e ∈ l, V e.1 ∈ B ∨ ∃ f ∈ l, V e.1 = f.2

theorem Inv.start (hV : V ∈ mOn S) (hBS : B ⊆ S) {p : α} (hp : p ∈ B) (h : V p ∉ B) : Inv V B S [] (V p) where
  mem := mem_sdiff.2 ⟨mOn_apply_mem hV (hBS hp), h⟩
  pts := fun e he => absurd he List.not_mem_nil
  dj := List.Pairwise.nil
  new := fun e he => absurd he List.not_mem_nil
  snd := fun e he => absurd he List.not_mem_nil
  now := Or.inl (by rw [inv_of_mem hV]; exact hp)
  fst := fun e he => absurd he List.not_mem_nil

/-- The new edge has no common point with the revealed edges. -/
theorem Inv.newEdge (hG : G ∈ mOn (S \ B)) {l : List (α × α)} {y : α} (h : Inv V B S l y) (hl : ∀ e ∈ l, G e.1 = e.2) :
    G y ∈ S \ B ∧ y ≠ G y ∧ ∀ e ∈ l, Dj (y, G y) e := by
  have iG := inv_of_mem hG
  refine ⟨mOn_apply_mem hG h.mem, (ne_of_mem hG h.mem).symm, fun e he => ⟨(h.new e he).1, (h.new e he).2, fun e' => ?_, fun e' => ?_⟩⟩
  · dsimp only at e'
    exact (h.new e he).2 (by rw [← hl e he, ← e', iG])
  · dsimp only at e'
    exact (h.new e he).1 (by rw [← iG e.1, hl e he, ← e', iG])

theorem Inv.next (hV : V ∈ mOn S) (hG : G ∈ mOn (S \ B)) {l : List (α × α)} {y : α} (h : Inv V B S l y)
    (hl : ∀ e ∈ l, G e.1 = e.2) (hb : V (G y) ∉ B) : Inv V B S ((y, G y) :: l) (V (G y)) := by
  have iV := inv_of_mem hV
  obtain ⟨g1, g2, g3⟩ := h.newEdge hG hl
  have hzB := (mem_sdiff.1 g1).2
  have flip : ∀ x, V (G y) = x → G y = V x := fun x e => by rw [← e, iV]
  refine ⟨mem_sdiff.2 ⟨mOn_apply_mem hV (mem_sdiff.1 g1).1, hb⟩, fun e he => ?_, List.pairwise_cons.2 ⟨g3, h.dj⟩,
    fun e he => ?_, fun e he => ?_, Or.inr ⟨(y, G y), List.mem_cons_self, iV _⟩, fun e he => ?_⟩
  · rcases List.mem_cons.1 he with rfl | he
    exacts [⟨h.mem, g1, g2⟩, h.pts e he]
  · rcases List.mem_cons.1 he with rfl | he
    · refine ⟨fun e' => ?_, ne_of_mem hV (mem_sdiff.1 g1).1⟩
      have h1 := flip _ e'
      rcases h.now with h2 | ⟨f, hf, h2⟩
      · exact hzB (h1 ▸ h2)
      · exact (g3 f hf).2.2.2 (h1.trans h2)
    · refine ⟨fun e' => ?_, fun e' => ?_⟩
      · have h1 := flip _ e'
        rcases h.fst e he with h2 | ⟨f, hf, h2⟩
        · exact hzB (h1 ▸ h2)
        · exact (g3 f hf).2.2.2 (h1.trans h2)
      · have h1 := flip _ e'
        rcases h.snd e he with h2 | ⟨f, hf, h2⟩
        · exact g2 (h1.trans h2).symm
        · exact (g3 f hf).2.2.1 (h1.trans h2)
  · rcases List.mem_cons.1 he with rfl | he
    · exact Or.inl rfl
    · rcases h.snd e he with h2 | ⟨f, hf, h2⟩
      · exact Or.inr ⟨(y, G y), List.mem_cons_self, h2⟩
      · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, h2⟩
  · rcases List.mem_cons.1 he with rfl | he
    · rcases h.now with h2 | ⟨f, hf, h2⟩
      exacts [Or.inl h2, Or.inr ⟨f, List.mem_cons_of_mem _ hf, h2⟩]
    · rcases h.fst e he with h2 | ⟨f, hf, h2⟩
      exacts [Or.inl h2, Or.inr ⟨f, List.mem_cons_of_mem _ hf, h2⟩]

/-- In the family `Z`, an edge has probability at most `δ` given at most `ℓ` other edges. -/
def EP {β : Type*} (Z : Finset β) (Gf : β → Perm α) (T : Finset α) (δ : ℝ) (ℓ : ℕ) : Prop :=
  ∀ (l : List (α × α)) (y z : α), l.length < ℓ → l.Pairwise Dj → (∀ e ∈ l, e.1 ∈ T ∧ e.2 ∈ T ∧ e.1 ≠ e.2) → y ∈ T → z ∈ T →
    y ≠ z → (∀ e ∈ l, Dj (y, z) e) →
      ((Z.filter fun τ => ∀ e ∈ (y, z) :: l, Gf τ e.1 = e.2).card : ℝ) ≤ δ * (Z.filter fun τ => ∀ e ∈ l, Gf τ e.1 = e.2).card

/-- **The probability of a hit.** -/
theorem hit_le {β : Type*} {Z : Finset β} {Gf : β → Perm α} {δ : ℝ} {ℓ : ℕ} (hδ : 0 ≤ δ) (hV : V ∈ mOn S)
    (hG : ∀ τ ∈ Z, Gf τ ∈ mOn (S \ B)) (hEP : EP Z Gf (S \ B) δ ℓ) (h₀ : α) :
    ∀ (s : ℕ) (l : List (α × α)) (y : α), l.length + s ≤ ℓ → Inv V B S l y →
      ((Z.filter fun τ => (∀ e ∈ l, Gf τ e.1 = e.2) ∧ hitP V (Gf τ) B h₀ s y).card : ℝ) ≤
        s * δ * (Z.filter fun τ => ∀ e ∈ l, Gf τ e.1 = e.2).card := by
  intro s
  induction s with
  | zero =>
    intro l y _ _
    rw [filter_false_of_mem fun τ _ h => h.2]
    simp
  | succ s ih =>
    intro l y hl hinv
    set Zl := Z.filter fun τ => ∀ e ∈ l, Gf τ e.1 = e.2 with hZl
    -- the first edge
    set P₁ := Zl.filter fun τ => Gf τ y = h₀ with hP₁
    set P₂ := Zl.filter fun τ => V (Gf τ y) ∉ B ∧ hitP V (Gf τ) B h₀ s (V (Gf τ y)) with hP₂
    have hsplit : (Z.filter fun τ => (∀ e ∈ l, Gf τ e.1 = e.2) ∧ hitP V (Gf τ) B h₀ (s + 1) y) ⊆ P₁ ∪ P₂ := by
      intro τ hτ
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hτ
      have h4 : τ ∈ Zl := mem_filter.2 ⟨h1, h2⟩
      rcases h3 with h3 | h3
      · exact mem_union_left _ (mem_filter.2 ⟨h4, h3⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨h4, h3⟩)
    have hcons : ∀ (z : α), (Zl.filter fun τ => Gf τ y = z) = Z.filter fun τ => ∀ e ∈ (y, z) :: l, Gf τ e.1 = e.2 := by
      intro z
      ext τ
      rw [mem_filter, mem_filter, mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun e he => ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        exacts [h3, h2 e he]
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun e he => h2 e (List.mem_cons_of_mem _ he)⟩, h2 _ List.mem_cons_self⟩
    -- the edges which occur
    have hocc : ∀ τ ∈ Zl, Gf τ y ∈ S \ B ∧ y ≠ Gf τ y ∧ ∀ e ∈ l, Dj (y, Gf τ y) e := fun τ hτ =>
      hinv.newEdge (hG τ (mem_filter.1 hτ).1) (mem_filter.1 hτ).2
    have b1 : (P₁.card : ℝ) ≤ δ * Zl.card := by
      rcases P₁.eq_empty_or_nonempty with h0 | ⟨τ, hτ⟩
      · rw [h0, card_empty, Nat.cast_zero]; exact mul_nonneg hδ (Nat.cast_nonneg _)
      · obtain ⟨hτ, h1⟩ := mem_filter.1 hτ
        obtain ⟨g1, g2, g3⟩ := hocc τ hτ
        rw [h1] at g1 g2 g3
        rw [hP₁, hcons]
        exact hEP l y h₀ (by omega) hinv.dj hinv.pts hinv.mem g1 g2 g3
    have b2 : (P₂.card : ℝ) ≤ s * δ * Zl.card := by
      have h1 : P₂.card = ∑ z : α, (P₂.filter fun τ => Gf τ y = z).card :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      have h2 : Zl.card = ∑ z : α, (Zl.filter fun τ => Gf τ y = z).card :=
        card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      rw [h1, h2]
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rcases (P₂.filter fun τ => Gf τ y = z).eq_empty_or_nonempty with h0 | ⟨τ, hτ⟩
      · rw [h0, card_empty, Nat.cast_zero]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) (Nat.cast_nonneg _)
      · obtain ⟨hτ, h3⟩ := mem_filter.1 hτ
        obtain ⟨hτ, h4, _⟩ := mem_filter.1 hτ
        have hn := hinv.next hV (hG τ (mem_filter.1 hτ).1) (mem_filter.1 hτ).2 h4
        rw [h3] at hn
        have h5 := ih ((y, z) :: l) (V z) (by rw [List.length_cons]; omega) hn
        rw [hcons]
        refine le_trans (Nat.cast_le.2 (card_le_card fun τ' hτ' => ?_)) h5
        obtain ⟨hτ', h6⟩ := mem_filter.1 hτ'
        obtain ⟨hτ', _, h7⟩ := mem_filter.1 hτ'
        have h8 : τ' ∈ Zl.filter fun τ => Gf τ y = z := mem_filter.2 ⟨hτ', h6⟩
        rw [hcons] at h8
        obtain ⟨h9, h10⟩ := mem_filter.1 h8
        exact mem_filter.2 ⟨h9, h10, by rw [h6] at h7; exact h7⟩
    have h3 : ((Z.filter fun τ => (∀ e ∈ l, Gf τ e.1 = e.2) ∧ hitP V (Gf τ) B h₀ (s + 1) y).card : ℝ) ≤ P₁.card + P₂.card := by
      exact_mod_cast (card_le_card hsplit).trans (card_union_le _ _)
    refine h3.trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    push_cast; ring

/-- **The accidental common points**: `M` joins the ends of the paths of `V ∪ G`; the points where `M` agrees with a
matching `M'` are on a path of length one, on a long path, or on a path which arrives at a point fixed by `M'`. -/
theorem common_le (hV : V ∈ mOn S) (hPM : PM V G B M) (M' : Perm α) (s : ℕ) :
    (B.filter fun p => V p ∉ B ∧ M p = M' p).card ≤ (B.filter fun p => V p ∉ B ∧ longP V G B s (V p)).card +
      (B.filter fun p => V p ∉ B ∧ hitP V G B (V (M' p)) s (V p)).card := by
  rw [← card_union_add_card_inter]
  refine le_trans (card_le_card fun p hp => ?_) (Nat.le_add_right _ _)
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
  rcases hPM p h1 with ⟨h4, _⟩ | ⟨_, h4⟩
  · exact absurd h4 h2
  · by_cases hl : longP V G B s (V p)
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h2, hl⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨h1, h2, ?_⟩)
      rw [← h3]
      exact h4.hit (inv_of_mem hV) s hl

end

end HamiltonDecompositions.Crs
