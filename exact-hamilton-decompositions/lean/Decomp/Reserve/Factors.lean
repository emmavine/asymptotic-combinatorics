module

public import Decomp.Reserve.Pieces

@[expose] public section

/-!
# One permutation for each colour of the second phase

`exists_factors`: the pieces are regular bipartite graphs of the right degrees, so König's theorem and `glue` give the initial factors.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Decomp.Sector Decomp.Thin Decomp.Place Decomp.Net Decomp.Extract

noncomputable section

variable {V U : Type} {T : ℕ} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] {L : Layout T} [NeZero L.K] {cell : V → L.Cell}
  {levU : U → Fin L.K × Word T} {G : SimpleGraph V} {mt : Fin 3 → V → V} {e : ℕ} {z₀ : Word T} {h b p : ℕ} {fd : Fin T → ℕ}
  {a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ : ℝ} {nn : ℕ → ℕ} {n : ℕ} {S : Sk V U p} {copies : L.Ty → Finset (Commutator.Vertex → V)} {l : Fin T}

lemma hhf_zero (h w r : ℕ) (fd : Fin T → ℕ) : hhf h w r fd 0 = h - w := if_pos rfl

lemma hhf_mid (h w r : ℕ) (fd : Fin T → ℕ) (j : Fin T) (hj : (j : ℕ) ≠ 0) : hhf h w r fd j = fd j := by
  unfold hhf; rw [if_neg hj, dif_pos j.2]

lemma hhf_top (h w r : ℕ) (fd : Fin T → ℕ) (hT : 0 < T) : hhf h w r fd T = r := by
  unfold hhf; rw [if_neg (by omega), dif_neg (lt_irrefl _)]

lemma NumB.le_zero {w r : ℕ} (B : NumB h w r fd) {j : ℕ} (hj : j ≤ T) : hhf h w r fd j ≤ hhf h w r fd 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (B.mono j (by omega)).trans (ih (by omega))

/-- The number of colours of a piece. -/
def deg (h w : ℕ) (fd : Fin T → ℕ) {r : ℕ} : Pc T r → ℕ
  | .ord => h - w
  | .det j => if (j : ℕ) = 0 then 0 else h - w - fd j
  | .fre j => if (j : ℕ) = 0 then h - w else fd j
  | .win _ _ => 1
  | .rest _ => h - w - 3

lemma card_cset {w : ℕ} (hT : 0 < T) (B : NumB h w L.r fd) {g : Fin (hhf h w L.r fd 0) → ℕ} (hg : ∀ j ≤ T, ∀ c, j ≤ g c ↔ (c : ℕ) < hhf h w L.r fd j)
    {co : Fin L.r → Fin 3 → Fin (hhf h w L.r fd 0)} (hco : ∀ j, Function.Injective (co j)) (π : Pc T L.r) : Nat.card (CSet g co π) = deg h w fd π := by
  have h0 := hhf_zero h w L.r fd
  rcases π with _ | j | j | ⟨j, i⟩ | j
  · change Nat.card (Set.univ : Set _) = _
    rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_fin, h0]; rfl
  · have hc : CSet g co (.det j) = {c | (j : ℕ) ≤ g c}ᶜ := by ext c; simp [CSet]
    have h1 : ({c | (j : ℕ) ≤ g c} : Set (Fin (hhf h w L.r fd 0))).ncard = hhf h w L.r fd j := by
      rw [← Nat.card_coe_set_eq]; exact card_ge (B.le_zero j.2.le) fun c => hg j j.2.le c
    have h2 := Set.ncard_add_ncard_compl {c | (j : ℕ) ≤ g c}
    rw [h1, Nat.card_fin] at h2
    rw [hc, Nat.card_coe_set_eq]
    simp only [deg]
    split_ifs with c
    · have h3 : hhf h w L.r fd j = h - w := by rw [c, h0]
      omega
    · rw [hhf_mid _ _ _ _ j c] at h2; omega
  · refine (card_ge (B.le_zero j.2.le) fun c => hg j j.2.le c).trans ?_
    simp only [deg]
    split_ifs with c
    · rw [c, h0]
    · rw [hhf_mid _ _ _ _ j c]
  · change Nat.card ({co j i} : Set _) = 1
    rw [Nat.card_coe_set_eq, Set.ncard_singleton]
  · change Nat.card ((Set.range (co j))ᶜ : Set _) = h - w - 3
    have h2 := Set.ncard_add_ncard_compl (Set.range (co j))
    rw [Decomp.ncard_range_injective (hco j), Nat.card_fin, Nat.card_fin] at h2
    rw [Nat.card_coe_set_eq]; omega

/-- The degree of the deterministic part at a stage of a piece. -/
lemma wd_at (hgeo : Geo L e z₀) (s : ℕ) : (∀ j : Fin T, s = j → wd L h fd s = h - fd j) ∧ (T ≤ s → ¬ IsWin L s → wd L h fd s = h) ∧ (IsWin L s → wd L h fd s = h - 3) := by
  refine ⟨fun j hj => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · subst hj; unfold wd; rw [dif_pos j.2]
  · unfold wd; rw [dif_neg (by omega), if_neg h2]
  · unfold wd; rw [dif_neg (by have := h1.ge hgeo; omega), if_pos h1]

namespace Skel

variable (H : Skel L cell levU G mt e z₀ h b p fd a₂ B₂ D₂ F₂ a₃ B₃ D₃ F₃ nn n S)
include H

lemma rem_in {dr : V → V → Prop} {w : ℕ} (R : Rem S dr w) (y : V) : {x | dr x y}.ncard + w = wd L h fd (pd cell y) := by
  rw [R.inn, H.ds_in y (pd cell y) (pd_iff.1 rfl)]

lemma rem_out {dr : V → V → Prop} {w : ℕ} (R : Rem S dr w) (x : V) : {y | dr x y}.ncard + w = wd L h fd (cell x).1 := by
  rw [R.out, H.ds_out x]

theorem rel_out (N : Network G cell copies l mt) {dr : V → V → Prop} {w : ℕ} (R : Rem S dr w) (B : NumB h w L.r fd) (π : Pc T L.r) (x : V)
    (hx : At L π (cell x).1) : {y | Rel cell S mt dr π x y}.ncard = deg h w fd π := by
  have ro := H.rem_out R x
  obtain ⟨w1, w2, w3⟩ := wd_at (h := h) (fd := fd) H.geo (cell x).1
  rcases π with _ | j | j | ⟨j, i⟩ | j
  · have : {y | Rel cell S mt dr .ord x y} = {y | dr x y} := by ext y; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [this]; rw [w2 hx.1 hx.2] at ro; change _ = h - w; omega
  · have hx : ((cell x).1 : ℕ) = j := hx
    rw [w1 j hx] at ro
    simp only [deg]
    split_ifs with c
    · rw [Set.ncard_eq_zero]; exact Set.eq_empty_iff_forall_notMem.2 fun y hy => by have := hy.2.1; omega
    · have : {y | Rel cell S mt dr (.det j) x y} = {y | dr x y} := by ext y; exact ⟨fun h => h.2.2, fun h => ⟨hx, by omega, h⟩⟩
      rw [this]; omega
  · have hx : ((cell x).1 : ℕ) = j := hx
    have fo := H.fre_out x j hx
    rw [w1 j hx] at ro
    simp only [deg]
    split_ifs with c
    · have : {y | Rel cell S mt dr (.fre j) x y} = {y | S.fre x y} ∪ {y | dr x y} := by
        ext y; exact ⟨fun h => h.2.imp id fun h => h.2, fun h => ⟨hx, h.imp id fun h => ⟨c, h⟩⟩⟩
      rw [this, Set.ncard_union_eq (Set.disjoint_left.2 fun y h1 h2 => H.ds_not_fre (R.sub _ _ h2) h1) (Set.toFinite _) (Set.toFinite _), fo]
      have := B.deg j; omega
    · have : {y | Rel cell S mt dr (.fre j) x y} = {y | S.fre x y} := by
        ext y; exact ⟨fun h => h.2.elim id fun h => absurd h.1 c, fun h => ⟨hx, .inl h⟩⟩
      rw [this, fo]
  · have : {y | Rel cell S mt dr (.win j i) x y} = {mt i x} := by ext y; exact ⟨fun h => h.2.symm, fun h => ⟨hx, h.symm⟩⟩
    rw [this, Set.ncard_singleton]; rfl
  · have : {y | Rel cell S mt dr (.rest j) x y} = {y | dr x y} := by ext y; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [this]; rw [w3 ⟨j, hx⟩] at ro; change _ = h - w - 3; omega

theorem rel_in (N : Network G cell copies l mt) {dr : V → V → Prop} {w : ℕ} (R : Rem S dr w) (B : NumB h w L.r fd) (π : Pc T L.r) (y : V)
    (hy : At L π (pd cell y)) : {x | Rel cell S mt dr π x y}.ncard = deg h w fd π := by
  have ro := H.rem_in R y
  obtain ⟨w1, w2, w3⟩ := wd_at (h := h) (fd := fd) H.geo (pd cell y)
  have g2 := H.geo.e12
  have g3 := H.geo.big
  have low : ∀ s : ℕ, s ≤ T + 3 → ¬ IsWin L s := fun s hs h => by have := h.ge H.geo; omega
  rcases π with _ | j | j | ⟨j, i⟩ | j
  · have : {x | Rel cell S mt dr .ord x y} = {x | dr x y} := by
      ext x
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases H.ds_stage (R.sub _ _ h) with h1 | ⟨h1, h2⟩
      · rw [← h1]; exact hy
      · rw [h1]; exact ⟨by omega, low _ (by omega)⟩
    rw [this]; rw [w2 hy.1 hy.2] at ro; change _ = h - w; omega
  · have hy : (pd cell y : ℕ) = j := hy
    have hj := j.2
    rw [w1 j hy] at ro
    simp only [deg]
    split_ifs with c
    · rw [Set.ncard_eq_zero]; exact Set.eq_empty_iff_forall_notMem.2 fun y hy => by have := hy.2.1; omega
    · have : {x | Rel cell S mt dr (.det j) x y} = {x | dr x y} := by
        ext x
        refine ⟨fun h => h.2.2, fun h => ⟨?_, by omega, h⟩⟩
        rcases H.ds_stage (R.sub _ _ h) with h1 | ⟨h1, h2⟩
        · rw [← h1]; exact hy
        · omega
      rw [this]; omega
  · have hy : (pd cell y : ℕ) = j := hy
    have hj := j.2
    have hy1 : ((cell y).1 : ℕ) = j + 1 := by rw [pd_iff.1 rfl, val_next' H.K2 (by omega), hy]
    have fo := H.fre_in y j hy1
    have fs : ∀ x, S.fre x y → ((cell x).1 : ℕ) = j := fun x h => by rw [← H.fre_stage h]; exact hy
    rw [w1 j hy] at ro
    simp only [deg]
    split_ifs with c
    · have : {x | Rel cell S mt dr (.fre j) x y} = {x | S.fre x y} ∪ {x | dr x y} := by
        ext x
        refine ⟨fun h => h.2.imp id fun h => h.2, ?_⟩
        rintro (h | h)
        · exact ⟨fs x h, .inl h⟩
        · refine ⟨?_, .inr ⟨c, h⟩⟩
          rcases H.ds_stage (R.sub _ _ h) with h1 | ⟨h1, h2⟩
          · rw [← h1]; exact hy
          · omega
      rw [this, Set.ncard_union_eq (Set.disjoint_left.2 fun x h1 h2 => H.ds_not_fre (R.sub _ _ h2) h1) (Set.toFinite _) (Set.toFinite _), fo]
      have := B.deg j; omega
    · have : {x | Rel cell S mt dr (.fre j) x y} = {x | S.fre x y} := by
        ext x; exact ⟨fun h => h.2.elim id fun h => absurd h.1 c, fun h => ⟨fs x h, .inl h⟩⟩
      rw [this, fo]
  · obtain ⟨x, hx, hxy⟩ := H.win_surj N hy i (pd_iff.1 (rfl : pd cell y = pd cell y))
    have : {x | Rel cell S mt dr (.win j i) x y} = {x} := by
      ext x'
      constructor
      · rintro ⟨h1, h2⟩
        exact N.inj j x' x h1 (by unfold InW sg'; rw [hx]; exact hy) i (h2.trans hxy.symm)
      · rintro rfl
        exact ⟨by rw [hx]; exact hy, hxy⟩
    rw [this, Set.ncard_singleton]; rfl
  · have : {x | Rel cell S mt dr (.rest j) x y} = {x | dr x y} := by
      ext x
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases H.ds_stage (R.sub _ _ h) with h1 | ⟨h1, h2⟩
      · rw [← h1]; exact hy
      · have := (show IsWin L _ from ⟨j, hy⟩).ge H.geo; omega
    rw [this]; rw [w3 ⟨j, hy⟩] at ro; change _ = h - w - 3; omega

/-- **The initial factors.** -/
theorem exists_factors (N : Network G cell copies l mt) {dr : V → V → Prop} {w : ℕ} (R : Rem S dr w) (B : NumB h w L.r fd)
    {g : Fin (hhf h w L.r fd 0) → ℕ} (hg : ∀ j ≤ T, ∀ c, j ≤ g c ↔ (c : ℕ) < hhf h w L.r fd j)
    {co : Fin L.r → Fin 3 → Fin (hhf h w L.r fd 0)} (hco : ∀ j, Function.Injective (co j)) :
    ∃ σ : Fin (hhf h w L.r fd 0) → Equiv.Perm V, ∀ (π : Pc T L.r) x, At L π (cell x).1 → (∀ c ∈ CSet g co π, Rel cell S mt dr π x (σ c x)) ∧
      Set.InjOn (fun c => σ c x) (CSet g co π) :=
  glue (Rel cell S mt dr) (CSet g co) (fun π => {x | At L π (cell x).1}) (fun π => {y | At L π (pd cell y)}) (fun π _ _ h => H.rel_stage N R π h)
    (fun π x hx => (H.rel_out N R B π x hx).trans (card_cset H.geo.pos B hg hco π).symm) (fun π y hy => (H.rel_in N R B π y hy).trans (card_cset H.geo.pos B hg hco π).symm)
    (fun c x => piece_unique H.geo g co hco c _) fun c y => piece_unique H.geo g co hco c _

end Skel

end

end Decomp.Reserve
