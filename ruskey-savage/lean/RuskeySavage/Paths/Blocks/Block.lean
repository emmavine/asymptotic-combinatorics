module

public import RuskeySavage.Paths.Blocks.Rounding
public import RuskeySavage.Paths.Blocks.Separation
public import RuskeySavage.Grid.OneStep

@[expose] public section

/-!
# Blocks: masses and removals

A block is a component of `M ∪ F`. `Bl κ` is its set of positions, `Fi κ` its edges of `F`, `Ch κ` its chords,
that is, its other inner free edges. The mass of a block is at most `2 + 2 ε L` (`mass_le`). To every chord
corresponds a set of at most eight edges of `F` whose removal frees and separates its ends (`exists_rem`). An
edge of `F` has to be removed for this reason with probability at most `ε / 10` (`remove_le`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Pl

open Finset SimpleGraph RuskeySavage Mk

variable {n : ℕ}

/-- The blocks. -/
abbrev Blk (M F : Finset (Sym2 (V n))) : Type := (edgeGraph (M ∪ F)).ConnectedComponent

/-- Block of a position. -/
def bk (M F : Finset (Sym2 (V n))) (v : V n) : Blk M F := (edgeGraph (M ∪ F)).connectedComponentMk v

lemma bk_eq {M F : Finset (Sym2 (V n))} {u v : V n} : bk M F u = bk M F v ↔ Reach (M ∪ F) u v :=
  ConnectedComponent.eq

open Classical in
/-- Positions of a block. -/
noncomputable def Bl (M F : Finset (Sym2 (V n))) (κ : Blk M F) : Finset (V n) :=
  univ.filter fun v => bk M F v = κ

open Classical in
/-- Edges of `F` of a block. -/
noncomputable def Fi (M F : Finset (Sym2 (V n))) (κ : Blk M F) : Finset (Sym2 (V n)) :=
  F.filter fun g => ∀ v ∈ g, bk M F v = κ

open Classical in
/-- Chords of a block. -/
noncomputable def Ch (M F : Finset (Sym2 (V n))) (κ : Blk M F) : Finset (Sym2 (V n)) :=
  (freeE M).filter fun e => e ∉ F ∧ ∀ v ∈ e, bk M F v = κ

lemma mem_Bl {M F : Finset (Sym2 (V n))} {κ : Blk M F} {v : V n} : v ∈ Bl M F κ ↔ bk M F v = κ := by
  classical
  unfold Bl; rw [mem_filter]; simp

lemma mem_Fi {M F : Finset (Sym2 (V n))} {κ : Blk M F} {g : Sym2 (V n)} :
    g ∈ Fi M F κ ↔ g ∈ F ∧ ∀ v ∈ g, bk M F v = κ := by
  classical
  unfold Fi; rw [mem_filter]

lemma mem_Ch {M F : Finset (Sym2 (V n))} {κ : Blk M F} {e : Sym2 (V n)} :
    e ∈ Ch M F κ ↔ e ∈ freeE M ∧ e ∉ F ∧ ∀ v ∈ e, bk M F v = κ := by
  classical
  unfold Ch; rw [mem_filter]

open Classical in
/-- Data of a block law: `F` and its reserve `W`, `ε` the demand left on an edge of `F`, `η` the quotient,
`L` the bound on the lengths. -/
structure BlkData (ε η : ℝ) (L : ℕ) (M F : Finset (Sym2 (V n))) (W : Sym2 (V n) → ℝ) : Prop where
  maximal : IsMaximalMatchingOf (Q n) M
  F_free : F ⊆ freeE M
  forest : IsLinearForest (M ∪ F)
  weight : IsWeight (freeE M) W
  deg_eq : ∀ v, wdeg W v = bdem M v - (1 - ε) * deg F v
  quot : ∀ u v, W s(u, v) ≤ η * (wdeg W u * wdeg W v)
  chord : ∀ u v, s(u, v) ∈ chords M F ∅ → W s(u, v) ≤ ε * (1 / 500) * (wdeg W u * wdeg W v)
  len : ∀ u, (F.filter fun g => InComp (M ∪ F) u g).card < L
  eps0 : 0 < ε
  eps1 : ε ≤ 1 / 10
  eta0 : 0 ≤ η
  small : η * (2 + 2 * ε * L) ≤ 1 / 400
  small' : η * (2 + 2 * ε * L) ^ 2 ≤ 1 / 2

/-- Sum over the edges at `w`, read on the other ends. -/
lemma sum_inc (E : Finset (Sym2 (V n))) (f : Sym2 (V n) → ℝ) (w : V n) :
    ∑ e ∈ E.filter (fun e => w ∈ e), f e = ∑ x ∈ univ.filter (fun x => s(w, x) ∈ E), f s(w, x) := by
  have h1 : E.filter (fun e => w ∈ e) = (univ.filter fun x => s(w, x) ∈ E).image fun x => s(w, x) := by
    ext e
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 h2
      exact ⟨x, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(mem_filter.1 hx).2, Sym2.mem_mk_left _ _⟩
  rw [h1, sum_image fun _ _ _ _ h => Sym2.congr_right.1 h]

section Facts

variable {ε η : ℝ} {L : ℕ} {M F : Finset (Sym2 (V n))} {W : Sym2 (V n) → ℝ} (h : BlkData ε η L M F W)

include h

lemma BlkData.degH (x : V n) : deg (M ∪ F) x = deg M x + deg F x :=
  deg_union_of_disjoint (Finset.disjoint_left.2 fun _ he he' => (mem_freeE.1 (h.F_free he')).2 he) x

/-- The demand is the number of places of `M ∪ F`, plus `ε` per edge of `F`. -/
lemma BlkData.dem (v : V n) : wdeg W v = ForestPieces.rr (M ∪ F) v + ε * deg F v := by
  have h1 := h.forest.2.1 v
  have h2 := h.degH v
  have h3 : bdem M v = ForestPieces.rr (M ∪ F) v + deg F v := by unfold bdem ForestPieces.rr; omega
  rw [h.deg_eq, h3]; push_cast; ring

lemma BlkData.pos (v : V n) : 0 < wdeg W v := by
  have h1 := h.maximal.1.2 v
  have h2 := h.degH v
  have h4 := h.eps0
  rw [h.dem]
  rcases Nat.eq_zero_or_pos (deg F v) with h3 | h3
  · have : 1 ≤ ForestPieces.rr (M ∪ F) v := by unfold ForestPieces.rr; omega
    have : (1 : ℝ) ≤ ForestPieces.rr (M ∪ F) v := by exact_mod_cast this
    rw [h3]; push_cast; linarith
  · have h5 : (1 : ℝ) ≤ deg F v := by exact_mod_cast h3
    have h6 : (0 : ℝ) ≤ ForestPieces.rr (M ∪ F) v := Nat.cast_nonneg _
    nlinarith

lemma BlkData.two (v : V n) : wdeg W v ≤ 2 := by
  have h1 := h.forest.2.1 v
  have h2 := h.degH v
  rw [h.dem]
  have h3 : ForestPieces.rr (M ∪ F) v + deg F v ≤ 2 := by unfold ForestPieces.rr; omega
  have h4 : (ForestPieces.rr (M ∪ F) v : ℝ) + deg F v ≤ 2 := by exact_mod_cast h3
  have h5 : (0 : ℝ) ≤ deg F v := Nat.cast_nonneg _
  have := h.eps1
  nlinarith

/-- Interior positions have a demand at most `2 ε`. -/
lemma BlkData.interior {v : V n} (hv : deg (M ∪ F) v = 2) : wdeg W v ≤ 2 * ε := by
  have h2 := h.degH v
  have h3 : ForestPieces.rr (M ∪ F) v = 0 := by unfold ForestPieces.rr; omega
  have h4 : (deg F v : ℝ) ≤ 2 := by exact_mod_cast (by omega : deg F v ≤ 2)
  rw [h.dem, h3]; push_cast
  have := mul_le_mul_of_nonneg_left h4 h.eps0.le
  linarith

/-- Ends have a demand at most `1 + ε`. -/
lemma BlkData.end_le {v : V n} (hv : deg (M ∪ F) v = 1) : wdeg W v ≤ 11 / 10 := by
  have h2 := h.degH v
  have h3 : ForestPieces.rr (M ∪ F) v = 1 := by unfold ForestPieces.rr; omega
  have h4 : (deg F v : ℝ) ≤ 1 := by exact_mod_cast (by omega : deg F v ≤ 1)
  rw [h.dem, h3]; push_cast
  have := mul_le_mul_of_nonneg_left h4 h.eps0.le
  have := h.eps1
  linarith

open Classical in
lemma BlkData.Fi_eq (u : V n) : Fi M F (bk M F u) = F.filter fun g => InComp (M ∪ F) u g := by
  ext g
  rw [mem_Fi, mem_filter]
  refine and_congr_right fun hg => ⟨fun h1 => ?_, fun ⟨v, hv, hr⟩ w hw => ?_⟩
  · obtain ⟨v, hv⟩ := exists_mem_sym2 g
    exact ⟨v, hv, bk_eq.1 (h1 v hv).symm⟩
  · exact (bk_eq.2 (hr.trans' (reach_of_mem h.forest.1 (mem_union_right _ hg) hv hw))).symm

lemma BlkData.card_Fi (κ : Blk M F) : (Fi M F κ).card < L := by
  classical
  induction κ using ConnectedComponent.ind with
  | h u =>
    have h1 := h.Fi_eq u
    change (Fi M F (bk M F u)).card < L
    rw [h1]; convert h.len u

/-- All the ends of an edge of `F` are in the same block. -/
lemma BlkData.Fi_of_mem {g : Sym2 (V n)} (hg : g ∈ F) {v : V n} (hv : v ∈ g) : g ∈ Fi M F (bk M F v) :=
  mem_Fi.2 ⟨hg, fun w hw => bk_eq.2 (reach_of_mem h.forest.1 (mem_union_right _ hg) hw hv)⟩

/-- **The mass of a block.** -/
lemma BlkData.mass_le (κ : Blk M F) : ∑ v ∈ Bl M F κ, wdeg W v ≤ 2 + 2 * ε * L := by
  classical
  have h1 : ∑ v ∈ Bl M F κ, ForestPieces.rr (M ∪ F) v ≤ 2 := by
    induction κ using ConnectedComponent.ind with
    | h u =>
      refine le_trans (le_of_eq ?_) (comp_rr_le h.forest.1 h.forest.2.1 u)
      refine sum_congr (ext fun v => ?_) fun _ _ => rfl
      rw [mem_Bl, mem_filter]
      exact ⟨fun hv => ⟨mem_univ _, (bk_eq.1 hv).symm'⟩, fun hv => bk_eq.2 hv.2.symm'⟩
  have h2 : ∑ v ∈ Bl M F κ, deg F v ≤ 2 * L := by
    have h3 : ∀ v ∈ Bl M F κ, deg F v = deg (Fi M F κ) v := fun v hv => by
      unfold deg; congr 1; ext g
      rw [mem_filter, mem_filter]
      constructor
      · rintro ⟨h4, h5⟩
        have := h.Fi_of_mem h4 h5
        rw [mem_Bl.1 hv] at this; exact ⟨this, h5⟩
      · rintro ⟨h4, h5⟩; exact ⟨(mem_Fi.1 h4).1, h5⟩
    calc _ = ∑ v ∈ Bl M F κ, deg (Fi M F κ) v := sum_congr rfl h3
      _ ≤ ∑ v, deg (Fi M F κ) v := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * (Fi M F κ).card := ForestPieces.sum_deg_eq (h.forest.1.mono fun g hg =>
          mem_union_right _ (mem_Fi.1 hg).1)
      _ ≤ _ := by have := h.card_Fi κ; omega
  simp only [h.dem]
  rw [sum_add_distrib, ← mul_sum]
  have h1' : ∑ v ∈ Bl M F κ, (ForestPieces.rr (M ∪ F) v : ℝ) ≤ 2 := by exact_mod_cast h1
  have h2' : ∑ v ∈ Bl M F κ, (deg F v : ℝ) ≤ 2 * L := by exact_mod_cast h2
  have := mul_le_mul_of_nonneg_left h2' h.eps0.le
  linarith

/-- Mass towards the block. -/
lemma BlkData.inner_le (κ : Blk M F) (w : V n) :
    ∑ x ∈ Bl M F κ, W s(w, x) ≤ η * (2 + 2 * ε * L) * wdeg W w := by
  have h1 := (h.pos w).le
  calc _ ≤ ∑ x ∈ Bl M F κ, η * wdeg W w * wdeg W x := sum_le_sum fun x _ => by
        rw [mul_assoc]; exact h.quot w x
    _ = η * wdeg W w * ∑ x ∈ Bl M F κ, wdeg W x := by rw [mul_sum]
    _ ≤ η * wdeg W w * (2 + 2 * ε * L) :=
        mul_le_mul_of_nonneg_left (h.mass_le κ) (mul_nonneg h.eta0 h1)
    _ = _ := by ring

/-- Mass of the chords at `w`. -/
lemma BlkData.chords_at (κ : Blk M F) (w : V n) :
    ∑ e ∈ (Ch M F κ).filter (fun e => w ∈ e), W e ≤ η * (2 + 2 * ε * L) * wdeg W w := by
  classical
  refine le_trans ?_ (h.inner_le κ w)
  rw [sum_inc]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => h.weight.nonneg _
  exact mem_Bl.2 ((mem_Ch.1 (mem_filter.1 hx).2).2.2 x (Sym2.mem_mk_right _ _))

/-- Total mass of the chords of a block. -/
lemma BlkData.chords_total (κ : Blk M F) : ∑ e ∈ Ch M F κ, W e ≤ 1 / 2 := by
  classical
  have h1 : ∑ e ∈ Ch M F κ, W e ≤ ∑ w ∈ Bl M F κ, ∑ e ∈ (Ch M F κ).filter (fun e => w ∈ e), W e := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun e he => ?_
    obtain ⟨v, hv⟩ := exists_mem_sym2 e
    have h2 := single_le_sum (f := fun w => if w ∈ e then W e else 0) (s := Bl M F κ)
      (fun w _ => by split_ifs <;> [exact h.weight.nonneg e; exact le_rfl])
      (mem_Bl.2 ((mem_Ch.1 he).2.2 v hv))
    simpa only [if_pos hv] using h2
  have h0 : 0 ≤ η * (2 + 2 * ε * L) := mul_nonneg h.eta0 (by have := h.eps0; positivity)
  calc _ ≤ _ := h1
    _ ≤ ∑ w ∈ Bl M F κ, η * (2 + 2 * ε * L) * wdeg W w := sum_le_sum fun w _ => h.chords_at κ w
    _ = η * (2 + 2 * ε * L) * ∑ w ∈ Bl M F κ, wdeg W w := by rw [mul_sum]
    _ ≤ η * (2 + 2 * ε * L) * (2 + 2 * ε * L) := mul_le_mul_of_nonneg_left (h.mass_le κ) h0
    _ = η * (2 + 2 * ε * L) ^ 2 := by ring
    _ ≤ _ := h.small'

/-- An edge of `F` has an interior end, and carries a small weight. -/
lemma BlkData.F_small {g : Sym2 (V n)} (hg : g ∈ F) : W g ≤ ε / 100 := by
  have h1 := h.F_free hg
  have h3 : η * 4 ≤ 1 / 100 := by
    have h4 := h.small
    have h5 : 0 ≤ η * (2 * ε * L) := mul_nonneg h.eta0 (by have := h.eps0; positivity)
    linarith
  -- the case of an interior left end
  have key : ∀ x y, s(x, y) ∈ F → deg (M ∪ F) x = 2 → W s(x, y) ≤ ε / 100 := fun x y _ hx => by
    have h6 := h.interior hx
    calc W s(x, y) ≤ η * (wdeg W x * wdeg W y) := h.quot x y
      _ ≤ η * (2 * ε * 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h6 (h.two y) (h.pos y).le ?_) h.eta0
          have := h.eps0; positivity
      _ = η * 4 * ε := by ring
      _ ≤ 1 / 100 * ε := mul_le_mul_of_nonneg_right h3 h.eps0.le
      _ = _ := by ring
  induction g using Sym2.ind with
  | h x y =>
    have hx1 : 0 < deg F x := deg_pos_iff.2 ⟨_, hg, Sym2.mem_mk_left _ _⟩
    have hy1 : 0 < deg F y := deg_pos_iff.2 ⟨_, hg, Sym2.mem_mk_right _ _⟩
    have hx2 := h.forest.2.1 x
    have hy2 := h.forest.2.1 y
    rw [h.degH] at hx2 hy2
    by_cases hx : deg (M ∪ F) x = 2
    · exact key x y hg hx
    · by_cases hy : deg (M ∪ F) y = 2
      · rw [Sym2.eq_swap]; exact key y x (by rwa [Sym2.eq_swap]) hy
      · -- two adjacent holes
        exfalso
        rw [h.degH] at hx hy
        exact UncoveredVertices.not_adj_uncovered h.maximal (freeE_adj h1) (by omega) (by omega)

/-- Removal attached to a chord: at most eight edges, inside the block, after which both ends are free and
separated. Either it comes from an interior end, or both ends of the chord are ends of the block. -/
theorem BlkData.exists_rem (κ : Blk M F) (e : Sym2 (V n)) (he : e ∈ Ch M F κ) :
    ∃ R ⊆ Fi M F κ, R.card ≤ 8 ∧
      (∀ u v, e = s(u, v) → deg ((M ∪ F) \ R) u ≤ 1 ∧ deg ((M ∪ F) \ R) v ≤ 1 ∧
        ¬ Reach ((M ∪ F) \ R) u v) ∧
      ((∀ g ∈ R, ∃ w ∈ e, deg (M ∪ F) w = 2 ∧ g ∈ near M F w) ∨
        ∃ u v, e = s(u, v) ∧ deg (M ∪ F) u = 1 ∧ deg (M ∪ F) v = 1 ∧ s(u, v) ∈ chords M F ∅) := by
  classical
  obtain ⟨hef, heF, heκ⟩ := mem_Ch.1 he
  have hM := h.maximal.1.2
  have hloop := h.forest.1
  have hne : ∀ u v, e = s(u, v) → u ≠ v ∧ s(u, v) ∉ M ∧ Reach (M ∪ F) u v := fun u v huv => by
    subst huv
    exact ⟨(freeE_adj hef).ne, (mem_freeE.1 hef).2, bk_eq.1 ((heκ u (Sym2.mem_mk_left _ _)).trans
      (heκ v (Sym2.mem_mk_right _ _)).symm)⟩
  by_cases hint : ∃ w ∈ e, deg (M ∪ F) w = 2
  · set I := univ.filter fun w => w ∈ e ∧ deg (M ∪ F) w = 2 with hI
    have hIc : I.card ≤ 2 := (card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.1⟩).trans
      (card_filter_mem_sym2_le e)
    have hdegF2 : ∀ v, deg F v ≤ 2 := fun v => (deg_le_of_subset subset_union_right v).trans (h.forest.2.1 v)
    have hsub : ∀ w ∈ I, near M F w ⊆ I.biUnion (near M F) := fun w hw => subset_biUnion_of_mem (near M F) hw
    have hdeg : ∀ x ∈ e, deg ((M ∪ F) \ I.biUnion (near M F)) x ≤ 1 := fun x hx => by
      by_cases h2 : deg (M ∪ F) x = 2
      · exact deg_of_near hM (hsub x (mem_filter.2 ⟨mem_univ _, hx, h2⟩))
      · have h3 := deg_le_of_subset (sdiff_subset (s := M ∪ F) (t := I.biUnion (near M F))) x
        have h4 := h.forest.2.1 x
        omega
    refine ⟨I.biUnion (near M F), fun g hg => ?_, ?_, fun u v huv => ⟨?_, ?_, ?_⟩, Or.inl fun g hg => ?_⟩
    · obtain ⟨w, hw, hg⟩ := mem_biUnion.1 hg
      obtain ⟨hgF, x, hx, hxw⟩ := mem_near.1 hg
      have h2 := h.Fi_of_mem hgF hx
      have h3 : bk M F x = κ := by
        rw [← heκ w (mem_filter.1 hw).2.1]
        rcases hxw with rfl | hxw
        · rfl
        · exact (bk_eq.2 (Components.reach_of_pair_mem (mem_union_left _ hxw))).symm
      rwa [h3] at h2
    · calc _ ≤ I.card * 4 := card_biUnion_le_card_mul _ _ _ fun w _ => Mk.card_near_le hM hdegF2 w
        _ ≤ 8 := by omega
    · exact hdeg u (by rw [huv]; exact Sym2.mem_mk_left _ _)
    · exact hdeg v (by rw [huv]; exact Sym2.mem_mk_right _ _)
    · obtain ⟨h2, h3, -⟩ := hne u v huv
      obtain ⟨w, hw, hw2⟩ := hint
      have hwI := hsub w (mem_filter.2 ⟨mem_univ _, hw, hw2⟩)
      rw [huv, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact sep_of_near hM hwI h2 h3
      · exact fun hr => sep_of_near hM hwI h2.symm (by rwa [Sym2.eq_swap]) hr.symm'
    · obtain ⟨w, hw, hg⟩ := mem_biUnion.1 hg
      obtain ⟨-, h2, h3⟩ := mem_filter.1 hw
      exact ⟨w, h2, h3, hg⟩
  · push Not at hint
    -- terminal chord
    obtain ⟨u, v, huv⟩ : ∃ u v, e = s(u, v) := by
      induction e using Sym2.ind with | h u v => exact ⟨u, v, rfl⟩
    obtain ⟨h2, h3, h4⟩ := hne u v huv
    obtain ⟨g, hgF, hgH, hgr⟩ := exists_cut hloop h.forest.2.2 h4 (not_reach_M hM h2 h3)
    have hone : ∀ x ∈ e, deg (M ∪ F) x = 1 := fun x hx => by
      have h5 := h.forest.2.1 x
      have h6 := hint x hx
      have h7 : deg (M ∪ F) x ≠ 0 := fun h0 => by
        rw [huv, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact h2 (ForestPieces.reach_isolated h0 h4)
        · exact h2 (ForestPieces.reach_isolated h0 h4.symm').symm
      omega
    have hue : u ∈ e := by rw [huv]; exact Sym2.mem_mk_left _ _
    have hve : v ∈ e := by rw [huv]; exact Sym2.mem_mk_right _ _
    -- the cut is in the block
    have hgκ : ∃ x ∈ g, bk M F x = κ := by
      by_contra hcon
      push Not at hcon
      refine hgr (Components.reach_closed (fun x => Reach ((M ∪ F) \ {g}) u x) (fun a b ha hab => ?_) h4
        (Reachable.refl _))
      refine ha.trans' (Components.reach_of_pair_mem (mem_sdiff.2 ⟨hab, fun h' => ?_⟩))
      refine hcon a (by rw [← mem_singleton.1 h']; exact Sym2.mem_mk_left _ _) ?_
      rw [← heκ u hue]
      exact (bk_eq.2 (reach_mono sdiff_subset ha)).symm
    obtain ⟨x, hxg, hxκ⟩ := hgκ
    have hmon : ∀ y ∈ e, deg ((M ∪ F) \ {g}) y ≤ 1 := fun y hy =>
      (deg_le_of_subset sdiff_subset y).trans (hone y hy).le
    refine ⟨{g}, ?_, by simp, fun u' v' huv' => ⟨?_, ?_, ?_⟩, Or.inr ⟨u, v, huv, hone u hue, hone v hve, ?_⟩⟩
    · rw [singleton_subset_iff, ← hxκ]; exact h.Fi_of_mem hgF hxg
    · exact hmon u' (by rw [huv']; exact Sym2.mem_mk_left _ _)
    · exact hmon v' (by rw [huv']; exact Sym2.mem_mk_right _ _)
    · rw [huv] at huv'
      rcases Sym2.eq_iff.1 huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hgr
      · exact fun hr => hgr hr.symm'
    · refine mem_chords.2 ⟨by rw [← huv]; exact hef, u, v, rfl, ⟨h2, hone u hue, hone v hve, h4⟩,
        ⟨g, hgF, x, hxg, bk_eq.1 ((heκ u hue).trans hxκ.symm)⟩, by simp⟩

/-- **An edge of `F` is removed because of a chord with probability at most `ε / 10`.** -/
theorem BlkData.remove_le (κ : Blk M F) (Rm : Sym2 (V n) → Finset (Sym2 (V n)))
    (hRm : ∀ e ∈ Ch M F κ, ((∀ g ∈ Rm e, ∃ w ∈ e, deg (M ∪ F) w = 2 ∧ g ∈ near M F w) ∨
        ∃ u v, e = s(u, v) ∧ deg (M ∪ F) u = 1 ∧ deg (M ∪ F) v = 1 ∧ s(u, v) ∈ chords M F ∅))
    (g : Sym2 (V n)) : ∑ e ∈ (Ch M F κ).filter (fun e => g ∈ Rm e), W e ≤ ε / 10 := by
  classical
  have hW0 := h.weight.nonneg
  set T := univ.filter fun w => g ∈ near M F w with hT
  have hTc : T.card ≤ 4 := by
    have h1 := card_rows_reading (F := F) h.maximal.1.2 (univ : Finset (V n)) (fun w => {w})
      (fun r _ r' _ hne => disjoint_singleton.2 hne) g
    refine le_trans (card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, ?_⟩) h1
    exact mem_reads.2 ⟨w, mem_singleton_self w, (mem_filter.1 hw).2⟩
  -- terminal chords
  set Et := (Ch M F κ).filter fun e => ∃ u v, e = s(u, v) ∧ deg (M ∪ F) u = 1 ∧ deg (M ∪ F) v = 1 ∧
    s(u, v) ∈ chords M F ∅ with hEt
  have hEc : Et.card ≤ 1 := card_le_one.2 fun e he e' he' => by
    obtain ⟨h1, u, v, rfl, hu, hv, h2⟩ := mem_filter.1 he
    obtain ⟨h1', u', v', rfl, hu', hv', h2'⟩ := mem_filter.1 he'
    have hκ := (mem_Ch.1 h1).2.2
    have hκ' := (mem_Ch.1 h1').2.2
    have huv : u ≠ v := (freeE_adj (mem_Ch.1 h1).1).ne
    have huv' : u' ≠ v' := (freeE_adj (mem_Ch.1 h1').1).ne
    have h3 := comp_rr_le h.forest.1 h.forest.2.1 u
    have hin : ∀ x, x ≠ u → x ≠ v → deg (M ∪ F) x = 1 → bk M F x = κ → False := fun x hxu hxv hx hxκ => by
      have h4 : ({u, v, x} : Finset (V n)) ⊆ univ.filter fun y => Reach (M ∪ F) u y := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        refine mem_filter.2 ⟨mem_univ _, bk_eq.1 ((hκ u (Sym2.mem_mk_left _ _)).trans ?_)⟩
        rcases hy with rfl | rfl | rfl
        exacts [(hκ y (Sym2.mem_mk_left _ _)).symm, (hκ y (Sym2.mem_mk_right _ _)).symm, hxκ.symm]
      have h5 := (sum_le_sum_of_subset (f := ForestPieces.rr (M ∪ F)) h4).trans h3
      rw [sum_insert (by simp [huv, hxu.symm]), sum_insert (by simp [hxv.symm]), sum_singleton] at h5
      unfold ForestPieces.rr at h5
      rw [hu, hv, hx] at h5; omega
    have hu'' : u' = u ∨ u' = v := by
      by_contra hcon; rw [not_or] at hcon
      exact hin u' hcon.1 hcon.2 hu' (hκ' u' (Sym2.mem_mk_left _ _))
    have hv'' : v' = u ∨ v' = v := by
      by_contra hcon; rw [not_or] at hcon
      exact hin v' hcon.1 hcon.2 hv' (hκ' v' (Sym2.mem_mk_right _ _))
    rcases hu'' with rfl | rfl <;> rcases hv'' with rfl | rfl
    · exact absurd rfl huv'
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv'
  have hEW : ∑ e ∈ Et, W e ≤ ε / 400 := by
    have h1 : ∀ e ∈ Et, W e ≤ ε / 400 := fun e he => by
      obtain ⟨-, u, v, rfl, hu, hv, h2⟩ := mem_filter.1 he
      have h3 := mul_le_mul (h.end_le hu) (h.end_le hv) (h.pos v).le (by norm_num)
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ε * (1 / 500) by have := h.eps0; positivity)
      have := h.eps0
      linarith [h.chord u v h2]
    calc _ ≤ Et.card • (ε / 400) := sum_le_card_nsmul _ _ _ h1
      _ = Et.card * (ε / 400) := nsmul_eq_mul _ _
      _ ≤ 1 * (ε / 400) := mul_le_mul_of_nonneg_right (by exact_mod_cast hEc)
          (by have := h.eps0; positivity)
      _ = _ := one_mul _
  set A : V n → Finset (Sym2 (V n)) := fun w =>
    if deg (M ∪ F) w = 2 then (Ch M F κ).filter (fun e => w ∈ e) else ∅ with hA
  have hAW : ∀ w, ∑ e ∈ A w, W e ≤ ε / 200 := fun w => by
    simp only [hA]
    split_ifs with hw
    · refine (h.chords_at κ w).trans ?_
      have h1 := mul_le_mul h.small (h.interior hw) (h.pos w).le (by norm_num)
      linarith
    · rw [sum_empty]; have := h.eps0; positivity
  have hsub : (Ch M F κ).filter (fun e => g ∈ Rm e) ⊆ Et ∪ T.biUnion A := fun e he => by
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    rcases hRm e h1 with h3 | h3
    · obtain ⟨w, hwe, hw2, hgw⟩ := h3 g h2
      refine mem_union_right _ (mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, hgw⟩, ?_⟩)
      simp only [hA]; rw [if_pos hw2]; exact mem_filter.2 ⟨h1, hwe⟩
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h3⟩)
  calc _ ≤ ∑ e ∈ Et ∪ T.biUnion A, W e := sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hW0 e
    _ ≤ ∑ e ∈ Et, W e + ∑ e ∈ T.biUnion A, W e := by
        rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun e _ => hW0 e)
    _ ≤ ε / 400 + ∑ w ∈ T, ∑ e ∈ A w, W e := add_le_add hEW (sum_biUnion_le hW0 T A)
    _ ≤ ε / 400 + T.card • (ε / 200) := add_le_add le_rfl (sum_le_card_nsmul _ _ _ fun w _ => hAW w)
    _ ≤ ε / 400 + 4 * (ε / 200) := by
        rw [nsmul_eq_mul]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hTc) ?_)
        have := h.eps0; positivity
    _ ≤ _ := by have := h.eps0; linarith
where
  sum_biUnion_le {W : Sym2 (V n) → ℝ} (hW0 : ∀ e, 0 ≤ W e) (T : Finset (V n))
      (A : V n → Finset (Sym2 (V n))) : ∑ e ∈ T.biUnion A, W e ≤ ∑ w ∈ T, ∑ e ∈ A w, W e := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert w T hw ih =>
      rw [biUnion_insert, sum_insert hw]
      refine le_trans ?_ (add_le_add le_rfl ih)
      rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun e _ => hW0 e)

end Facts

end Combined.Proofs.Pl
