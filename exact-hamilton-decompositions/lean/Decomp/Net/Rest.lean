module

public import Decomp.Net.Transition

@[expose] public section

/-!
# The sectors which remain between two levels

`free_even`: the even stage is on the rows. `free_swap`: with one part, the roles of the two stages can be exchanged.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Net

open Finset ArcMarginals Realization Decomp.Sector Decomp.Mask Decomp.Thin Decomp.Extract Decomp.Place Decomp.Commutator Relation
open Realization.Slicing hiding ind

noncomputable section

variable {V σ : Type} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] {T : ℕ} {a β D F Cₑ C₁ Cm : ℝ} {nn : ℕ → ℕ} {n : ℕ} {sd : ℕ → σ} {i₀ j₀ : σ}
  {G : SimpleGraph V} {d M : ℕ} {pt : V → σ} {I J : Finset V} {ν : (Vertex → V) → ℝ} {L : Layout T} {cell : V → L.Cell} {copies : L.Ty → Finset (Vertex → V)}

/-- The conclusion of `FreeSectors` for two levels. -/
def FreeAt (cell : V → L.Cell) (mt : Fin 3 → V → V) (a β D F : ℝ) (nn : ℕ → ℕ) (n d M : ℕ) (G : SimpleGraph V) (I J : Finset V) (x y : Fin L.K × Word T) : Prop :=
  ∃ Z : I → J → ℝ, (∀ (v : I) (w : J), Des cell mt v w → Z v w = 0) ∧
    (∀ v w, Z v w = 0 ∨ |Z v w - cut (blk G d I J) (rc I J (lvl cell x) (lvl cell y)) v w / (30 * (L.u / M))| ≤
      (n : ℝ) ^ (-a / 20) * (cut (blk G d I J) (rc I J (lvl cell x) (lvl cell y)) v w / (30 * (L.u / M)))) ∧
    IsSector (a / 3) (β + a / 50) D (F + 2) nn n fun (v : Rows (rc I J (lvl cell x) (lvl cell y))) (w : Cols (rc I J (lvl cell x) (lvl cell y))) => Z v w

/-- **The even stage on the rows.** `R` contains the designated edges from `s₁` to `s₂`. -/
lemma free_even (E : Setup a β D F Cₑ C₁ Cm nn n sd i₀ j₀ G d M pt I J ν L cell copies) {s₁ s₂ : Fin L.K} (h1 : sd s₁ = i₀) (h2 : sd s₂ = j₀) (n1 : ∀ x ∈ L.Sh, x.1 ≠ s₁)
    (n2 : ∀ x ∈ L.Sh, x.1 ≠ s₂) (C0 : 0 ≤ Cm) {R : V → V → Prop} (hR : Thinned (blk G d I J) (L.u / M) Cm fun x y => R x y) {mt : Fin 3 → V → V}
    (hD : ∀ v w, sg' cell v = s₁ → sg' cell w = s₂ → Des cell mt v w → R v w) (z z' : Word T) : FreeAt cell mt a β D F nn n d M G I J (s₁, z) (s₂, z') := by
  have m1 : 1 ≤ n := by have := E.large.two; omega
  have p0 : 0 < (L.u : ℝ) / M := (rpow_pos m1 _).trans_le E.dens
  obtain ⟨Rs, -⟩ := E.placed.class_sector E.frame.mem_I E.frame.mem_J h1 h2 n1 n2 (Q := full z) (Q' := full z') (by rw [full_card, full_card])
    (card_pos.1 (by rw [full_card]; norm_num))
  rw [show vs cell s₁ (full z) = lvl cell (s₁, z) from vs_full (s₁, z), show vs cell s₂ (full z') = lvl cell (s₂, z') from vs_full (s₂, z'), full_card] at Rs
  push_cast at Rs
  have sub : ∀ (x : Fin L.K × Word T), ∀ v ∈ lvl cell x, pt v = sd x.1 := fun x v hv => by
    rw [← E.placed.placed.side v]
    change sd (cell v).1 = _
    rw [← mem_lvl.1 hv]
  have sI : lvl cell (s₁, z) ⊆ I := fun v h => (E.frame.mem_I v).2 ((sub _ v h).trans h1)
  have sJ : lvl cell (s₂, z') ⊆ J := fun v h => (E.frame.mem_J v).2 ((sub _ v h).trans h2)
  have cards : Fintype.card (Rows (rc I J (lvl cell (s₁, z)) (lvl cell (s₂, z')))) = Fintype.card (Cols (rc I J (lvl cell (s₁, z)) (lvl cell (s₂, z')))) := by
    rw [rows_card sI, cols_card sJ, ← vs_full, ← vs_full, vs_card E.placed.placed n1, vs_card E.placed.placed n2, full_card, full_card]
  obtain ⟨Z, z1, z2, z3, z4⟩ := free_sector E.frame.sector E.ha E.large Rs E.dens (by linarith) cards hR C0 le_rfl
  refine ⟨Z, fun v w h => ?_, z2, z4⟩
  by_cases c : .inl v ∈ rc I J (lvl cell (s₁, z)) (lvl cell (s₂, z')) ∧ .inr w ∈ rc I J (lvl cell (s₁, z)) (lvl cell (s₂, z'))
  · rw [mem_active, mem_active] at c
    have c1 := mem_lvl.1 c.1
    have c2 := mem_lvl.1 c.2
    exact z1 v w (hD v w (congrArg (fun x : Fin L.K × Word T => (x.1 : ℕ)) c1) (congrArg (fun x : Fin L.K × Word T => (x.1 : ℕ)) c2) h)
  · have := z3 v w
    rw [show cut (blk G d I J) (rc I J (lvl cell (s₁, z)) (lvl cell (s₂, z'))) v w = 0 from if_neg c, zero_div, sub_zero] at this
    exact abs_nonpos_iff.1 this

lemma Des.symm {mt : Fin 3 → V → V} {v w : V} (h : Des cell mt v w) : Des cell mt w v := by
  obtain ⟨j, c, h⟩ := h; exact ⟨j, c, h.symm⟩

/-- **One part**: exchanging the two stages. -/
lemma free_swap {mt : Fin 3 → V → V} {x y : Fin L.K × Word T} (h : FreeAt cell mt a β D F nn n d M G I I x y) : FreeAt cell mt a β D F nn n d M G I I y x := by
  obtain ⟨Z, z1, z2, z3⟩ := h
  have e : ∀ v w : I, cut (blk G d I I) (rc I I (lvl cell y) (lvl cell x)) v w = cut (blk G d I I) (rc I I (lvl cell x) (lvl cell y)) w v := fun v w => by
    unfold cut
    refine if_congr ?_ ?_ rfl
    · simp only [mem_active, Sum.elim_inl, Sum.elim_inr]; exact and_comm
    · exact walk_symm G d _ _
  refine ⟨fun v w => Z w v, fun v w h => z1 w v h.symm, fun v w => ?_, ?_⟩
  · rw [e]; exact z2 w v
  · let e₁ : Rows (rc I I (lvl cell y) (lvl cell x)) ≃ Cols (rc I I (lvl cell x) (lvl cell y)) :=
      Equiv.subtypeEquivRight fun v => by simp only [mem_active, Sum.elim_inl, Sum.elim_inr]
    let e₂ : Cols (rc I I (lvl cell y) (lvl cell x)) ≃ Rows (rc I I (lvl cell x) (lvl cell y)) :=
      Equiv.subtypeEquivRight fun v => by simp only [mem_active, Sum.elim_inl, Sum.elim_inr]
    exact (isSector_transpose z3).reindex e₁ e₂

end

end Decomp.Net
