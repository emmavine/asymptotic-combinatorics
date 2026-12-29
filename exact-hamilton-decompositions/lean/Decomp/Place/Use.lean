module

public import Decomp.Place.Main

@[expose] public section

/-!
# How the placement is used

* `role_main`, `role_separate`: in a window, the classes of the wires of a copy (for `Window.word_win`, and for the packets of ten paths).
* `copyEdges_deg`: the edges of the copies form a graph of bounded degree.
* `copies_thin`: they are thin in every restriction, so `Mask.delete_thin` deletes them.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Place

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Commutator
open Realization.Slicing hiding ind

noncomputable section

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {L : Layout T} {sd : ℕ → σ} {i₀ j₀ : σ} {pt : V → σ}
  {ν : (Vertex → V) → ℝ} {a β D F Cₑ : ℝ} {nn : ℕ → ℕ} {n d M : ℕ} {G : SimpleGraph V} {I J : Finset V} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}

/-- The wire `w` of the principal colour of a copy is in the class (active lot, `w`), at every stage of the phase. -/
lemma role_main (τ : L.Ty) {t : ℕ} (ht : t ≤ 313) (w : Fin 10) :
    ((L.role τ (commutator.place 1 t w)).1 : ℕ) = L.wa τ.1 + 314 * τ.2.1 + t ∧ (L.role τ (commutator.place 1 t w)).2 = (τ.2.2, (Layout.lot τ.2.1, w)) := by
  refine ⟨?_, ?_⟩
  · change L.wa τ.1 + 314 * τ.2.1 + commutator.stage (commutator.place 1 t w) = _
    rw [commutator.stage_place 1 t ht w]
  · change (τ.2.2, cls (Layout.lot τ.2.1) (commutator.place 1 t w)) = _
    rw [cls_main _ ht]

/-- At a separate stage the wire `w` of the colour `c` is in the class (active lot `+ c - 1`, `w`). -/
lemma role_separate (τ : L.Ty) (c : Fin 3) {t : ℕ} (ht : t ≤ 313) (hs : ¬ commutator.common t) (w : Fin 10) :
    ((L.role τ (commutator.place c t w)).1 : ℕ) = L.wa τ.1 + 314 * τ.2.1 + t ∧
      (L.role τ (commutator.place c t w)).2 = (τ.2.2, (Layout.lot τ.2.1 + (c - 1), w)) := by
  refine ⟨?_, ?_⟩
  · change L.wa τ.1 + 314 * τ.2.1 + commutator.stage (commutator.place c t w) = _
    rw [commutator.stage_place c t ht w]
  · change (τ.2.2, cls (Layout.lot τ.2.1) (commutator.place c t w)) = _
    rw [cls_separate _ c ht hs]

/-- **The active lot is filled by the copies**: every vertex of a class (active lot, `w`) at a stage of a phase is on the principal wire `w` of exactly
one copy. -/
theorem active_lot (H : Placed (L.plan sd) pt ν cell copies) (τ : L.Ty) {t : ℕ} (ht : t ≤ 313) (w : Fin 10) (v : V)
    (h1 : ((cell v).1 : ℕ) = L.wa τ.1 + 314 * τ.2.1 + t) (h2 : (cell v).2 = (τ.2.2, (Layout.lot τ.2.1, w))) : ∃! φ, φ ∈ copies τ ∧ φ (commutator.place 1 t w) = v := by
  obtain ⟨r1, r2⟩ := role_main τ ht w
  have e : cell v = L.role τ (commutator.place 1 t w) := Prod.ext (Fin.ext (h1.trans r1.symm)) (h2.trans r2.symm)
  obtain ⟨φ, hφ, hv⟩ := H.covered v τ _ e
  exact ⟨φ, ⟨hφ, hv⟩, fun φ' h' => (H.disjoint τ τ φ' h'.1 φ hφ _ _ (h'.2.trans hv.symm)).2⟩

/-- The entries are `0` or `1`. -/
lemma copyEdges01 {R : Plan σ Vertex} (copies : R.Ty → Finset (Vertex → V)) (A : Finset (R.Ty × Vertex × Vertex)) (x : I) (y : J) :
    copyEdges I J copies A x y = 0 ∨ copyEdges I J copies A x y = 1 := by unfold copyEdges; split_ifs <;> simp

/-- **Bounded degrees.** -/
theorem copyEdges_deg {R : Plan σ Vertex} {cell : V → R.Cell} {copies : R.Ty → Finset (Vertex → V)} (H : Placed R pt ν cell copies) (hν : ∀ φ, ν φ ≠ 0 → Function.Injective φ)
    (A : Finset (R.Ty × Vertex × Vertex)) :
    (∀ x : I, ∑ y : J, copyEdges I J copies A x y ≤ 8340) ∧ ∀ y : J, ∑ x : I, copyEdges I J copies A x y ≤ 8340 := by
  classical
  have card : #(univ : Finset Vertex) = 8340 := card_vertex
  have key : ∀ (K : Finset V) (v : V) (E : K → Prop) [DecidablePred E], (∀ y, E y → ∃ t, ∃ φ ∈ copies t, v ∈ univ.image φ ∧ (y : V) ∈ univ.image φ) →
      ∑ y : K, (if E y then (1 : ℝ) else 0) ≤ 8340 := by
    intro K v E _ hE
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rcases (univ.filter fun y : K => E y).eq_empty_or_nonempty with e | ⟨y₀, h₀⟩
    · rw [e]; norm_num
    obtain ⟨t, φ, hφ, h1, -⟩ := hE y₀ (mem_filter.1 h₀).2
    have : #(univ.filter fun y : K => E y) ≤ #(univ.image φ) := by
      refine card_le_card_of_injOn (fun y => (y : V)) (fun y hy => ?_) fun y _ y' _ h => Subtype.ext h
      obtain ⟨t', φ', hφ', h2, h3⟩ := hE y (mem_filter.1 hy).2
      obtain ⟨p, -, hp⟩ := mem_image.1 h1
      obtain ⟨p', -, hp'⟩ := mem_image.1 h2
      have := (H.disjoint t t' φ hφ φ' hφ' p p' (hp.trans hp'.symm)).2
      rw [this]; exact h3
    exact_mod_cast this.trans (card_image_le.trans card.le)
  constructor
  · intro x
    unfold copyEdges
    refine key J x _ fun y hy => ?_
    obtain ⟨z, -, φ, hφ, h1, h2⟩ := hy
    exact ⟨z.1, φ, hφ, h1 ▸ mem_image_of_mem _ (mem_univ _), h2 ▸ mem_image_of_mem _ (mem_univ _)⟩
  · intro y
    unfold copyEdges
    refine key I y _ fun x hx => ?_
    obtain ⟨z, -, φ, hφ, h1, h2⟩ := hx
    exact ⟨z.1, φ, hφ, h2 ▸ mem_image_of_mem _ (mem_univ _), h1 ▸ mem_image_of_mem _ (mem_univ _)⟩

/-- **The edges of all the copies between two stages are thin in every restriction** of density `p₀ ≥ u / M`: the hypothesis of `Mask.delete_thin`. -/
theorem LevelPlaced.copies_thin (H : LevelPlaced L sd i₀ j₀ pt ν a β D F Cₑ nn n d M G I J cell copies) (hν : ∀ φ, ν φ ≠ 0 → Function.Injective φ)
    (hY : IsSector a β D F nn n (blk G d I J)) (hC : 8340 ≤ Cₑ) {s s' : Fin L.K} (hs : sd s = i₀) (hs' : sd s' = j₀) {p₀ : ℝ} (hp : (L.u : ℝ) / M ≤ p₀) {S : Finset (I ⊕ J)}
    (hS : Restricted a β D F nn n (blk G d I J) p₀ (L.u / M) S) (f : I ⊕ J → ℝ) :
    En (cut (copyEdges (R := L.plan sd) I J copies (L.arcsAt s s')) S) f ≤ 32 * Cₑ / p₀ * En (cut (blk G d I J) S) f := by
  obtain ⟨d1, d2⟩ := copyEdges_deg (I := I) (J := J) H.placed hν (L.arcsAt s s')
  exact transfer_from_slow hY hS hp (fun x y => by rcases copyEdges01 (I := I) (J := J) (R := L.plan sd) copies (L.arcsAt s s') x y with h | h <;> rw [h]; norm_num)
    (by linarith) (fun x => (d1 x).trans hC) (fun y => (d2 y).trans hC) (H.energy s s' hs hs') f

end

end Decomp.Place
