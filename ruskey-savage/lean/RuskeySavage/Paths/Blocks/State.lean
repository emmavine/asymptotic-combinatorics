module

public import RuskeySavage.Paths.Blocks.BlockLaw

@[expose] public section

/-!
# The proposition on paths and their ends, the forest `P` given by the states of the blocks

`x κ` is the state of the block `κ`. `Pst x` is `M ∪ F` without the removed edges and with the added chords. It
is a linear forest that contains `M` and stays inside the blocks (`Pst_forest`, `Pst_block`). The number of
places `2 - deg_P v` depends only on the state of the block of `v` (`bet`), and its mean is the degree of the
weight between blocks `betw` (`mean_bet`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Pl

open Finset SimpleGraph RuskeySavage Mk

variable {n : ℕ}

open Classical in
/-- Removed edges. -/
noncomputable def remd (M F : Finset (Sym2 (V n))) (x : Blk M F → BSt n) : Finset (Sym2 (V n)) :=
  F.filter fun g => ∃ κ, g ∈ (x κ).2

open Classical in
/-- Added chords. -/
noncomputable def addd (M F : Finset (Sym2 (V n))) (x : Blk M F → BSt n) : Finset (Sym2 (V n)) :=
  (freeE M).filter fun e => ∃ κ, (x κ).1 = some e

/-- The forest of the states `x`. -/
noncomputable def Pst (M F : Finset (Sym2 (V n))) (x : Blk M F → BSt n) : Finset (Sym2 (V n)) :=
  ((M ∪ F) \ remd M F x) ∪ addd M F x

section Det

variable {ε η : ℝ} {L N : ℕ} {M F : Finset (Sym2 (V n))} {W : Sym2 (V n) → ℝ} (h : BlkData ε η L M F W)
  {x : Blk M F → BSt n} (hx : ∀ κ, GoodSt N M F κ (x κ))

include hx

lemma mem_remd {g : Sym2 (V n)} {v : V n} (hv : v ∈ g) : g ∈ remd M F x ↔ g ∈ (x (bk M F v)).2 := by
  classical
  unfold remd
  rw [mem_filter]
  constructor
  · rintro ⟨-, κ, hκ⟩
    rw [(mem_Fi.1 ((hx κ).sub hκ)).2 v hv]; exact hκ
  · exact fun hg => ⟨(mem_Fi.1 ((hx _).sub hg)).1, _, hg⟩

lemma mem_addd {e : Sym2 (V n)} {v : V n} (hv : v ∈ e) : e ∈ addd M F x ↔ (x (bk M F v)).1 = some e := by
  classical
  unfold addd
  rw [mem_filter]
  constructor
  · rintro ⟨-, κ, hκ⟩
    rw [(mem_Ch.1 ((hx κ).chord e hκ).1).2.2 v hv]; exact hκ
  · exact fun he => ⟨(mem_Ch.1 ((hx _).chord e he).1).1, _, he⟩

/-- An added chord belongs to the chords of the block of its ends. -/
lemma addd_ch {e : Sym2 (V n)} {v : V n} (hv : v ∈ e) (he : e ∈ addd M F x) : e ∈ Ch M F (bk M F v) :=
  ((hx _).chord e ((mem_addd hx hv).1 he)).1

include h

lemma addd_not_mem {e : Sym2 (V n)} (he : e ∈ addd M F x) : e ∉ M ∪ F := by
  obtain ⟨v, hv⟩ := exists_mem_sym2 e
  obtain ⟨h1, h2, -⟩ := mem_Ch.1 (addd_ch hx hv he)
  exact fun h' => (mem_union.1 h').elim (mem_freeE.1 h1).2 h2

lemma M_sub_Pst : M ⊆ Pst M F x := fun e he => by
  classical
  refine mem_union_left _ (mem_sdiff.2 ⟨mem_union_left _ he, fun h' => ?_⟩)
  exact (mem_freeE.1 (h.F_free (mem_filter.1 h').1)).2 he

omit hx in
lemma Pst_sub : Pst M F x ⊆ M ∪ freeE M := fun e he => by
  classical
  rcases mem_union.1 he with he | he
  · rcases mem_union.1 (mem_sdiff.1 he).1 with h1 | h1
    · exact mem_union_left _ h1
    · exact mem_union_right _ (h.F_free h1)
  · exact mem_union_right _ (mem_filter.1 he).1

/-- The ends of an added chord are free and separated once the removals are done. -/
lemma chord_free {u v : V n} (he : s(u, v) ∈ addd M F x) :
    deg ((M ∪ F) \ remd M F x) u ≤ 1 ∧ deg ((M ∪ F) \ remd M F x) v ≤ 1 ∧
      ¬ Reach ((M ∪ F) \ remd M F x) u v := by
  have h1 := (mem_addd hx (Sym2.mem_mk_left u v)).1 he
  obtain ⟨-, h2⟩ := (hx _).chord _ h1
  obtain ⟨h3, h4, h5⟩ := h2 u v rfl
  have hsub : (M ∪ F) \ remd M F x ⊆ (M ∪ F) \ (x (bk M F u)).2 := sdiff_subset_sdiff subset_rfl fun g hg => by
    obtain ⟨w, hw⟩ := exists_mem_sym2 g
    have h6 := (mem_Fi.1 ((hx _).sub hg)).2 w hw
    rw [mem_remd hx hw, h6]; exact hg
  exact ⟨(deg_le_of_subset hsub u).trans h3, (deg_le_of_subset hsub v).trans h4,
    fun hr => h5 (reach_mono hsub hr)⟩

omit h in
lemma deg_addd_le (v : V n) : deg (addd M F x) v ≤ 1 := card_le_one.2 fun e he e' he' => by
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  obtain ⟨h3, h4⟩ := mem_filter.1 he'
  have h5 := (mem_addd hx h2).1 h1
  rw [(mem_addd hx h4).1 h3] at h5
  exact (Option.some.inj h5).symm

lemma deg_Pst (v : V n) :
    deg (Pst M F x) v = deg ((M ∪ F) \ remd M F x) v + deg (addd M F x) v :=
  deg_union_of_disjoint (Finset.disjoint_left.2 fun _ he he' => addd_not_mem h hx he' (mem_sdiff.1 he).1) v

/-- `P` is a linear forest. -/
theorem Pst_forest : IsLinearForest (Pst M F x) := by
  classical
  have hloop : IsLoopless (Pst M F x) := fun e he => by
    rcases mem_union.1 (Pst_sub h he) with h1 | h1
    · exact not_isDiag_of_edge (h.maximal.1.1 e h1)
    · exact not_isDiag_of_edge (mem_freeE.1 h1).1
  refine ⟨hloop, fun v => ?_, ?_⟩
  · rw [deg_Pst h hx]
    have h1 := deg_addd_le hx v
    have h2 := (deg_le_of_subset (sdiff_subset (s := M ∪ F) (t := remd M F x)) v).trans (h.forest.2.1 v)
    rcases Nat.eq_zero_or_pos (deg (addd M F x) v) with h3 | h3
    · omega
    · obtain ⟨e, he, hv⟩ := deg_pos_iff.1 h3
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
      have := (chord_free h hx he).1
      omega
  · refine acyc_add h.forest.1 sdiff_subset (h.forest.2.2.mono sdiff_subset) (fun u v he => ?_)
      fun u v u' v' he he' hne hr => hne ?_
    · have h1 := addd_ch hx (Sym2.mem_mk_left u v) he
      obtain ⟨h2, -, h3⟩ := mem_Ch.1 h1
      exact ⟨(freeE_adj h2).ne, bk_eq.1 (h3 v (Sym2.mem_mk_right _ _)).symm, (chord_free h hx he).2.2⟩
    · have h1 := (mem_addd hx (Sym2.mem_mk_left u v)).1 he
      have h2 := (mem_addd hx (Sym2.mem_mk_left u' v')).1 he'
      rw [← bk_eq.2 hr, h1] at h2
      exact Option.some.inj h2

/-- The paths of `P` stay inside the blocks. -/
lemma Pst_block {u v : V n} (hr : Reach (Pst M F x) u v) : Reach (M ∪ F) u v := by
  refine Components.reach_transport (fun a b hab => ?_) hr
  rcases mem_union.1 hab with h1 | h1
  · exact Components.reach_of_pair_mem (mem_sdiff.1 h1).1
  · exact bk_eq.1 ((mem_Ch.1 (addd_ch hx (Sym2.mem_mk_left a b) h1)).2.2 b (Sym2.mem_mk_right _ _)).symm

/-- A marked position keeps only its prescription. -/
lemma Pst_intact {v : V n} (hv : v ∈ marked M F) {e : Sym2 (V n)} (he : e ∈ Pst M F x) (hve : v ∈ e) :
    e ∈ M := by
  rcases mem_union.1 he with h1 | h1
  · exact edge_of_marked hv (mem_sdiff.1 h1).1 hve
  · exfalso
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    obtain ⟨h2, -, h3⟩ := mem_Ch.1 (addd_ch hx hve h1)
    rcases block_marked h.maximal.1.2 hv (bk_eq.1 (h3 w (Sym2.mem_mk_right _ _)).symm) with h4 | h4
    · exact (freeE_adj h2).ne h4.symm
    · exact (mem_freeE.1 h2).2 h4

end Det

/-! ## The number of places -/

open Classical in
/-- `2 - deg_P v` as a function of the state of the block of `v`. -/
noncomputable def bet (M F : Finset (Sym2 (V n))) (v : V n) (y : BSt n) : ℝ :=
  2 - deg (M ∪ F) v + ∑ g ∈ F.filter (fun g => v ∈ g), (if g ∈ y.2 then 1 else 0) -
    ∑ e ∈ (Ch M F (bk M F v)).filter (fun e => v ∈ e), if y.1 = some e then 1 else 0

lemma bet_eq {ε η : ℝ} {L N : ℕ} {M F : Finset (Sym2 (V n))} {W : Sym2 (V n) → ℝ}
    (h : BlkData ε η L M F W) {x : Blk M F → BSt n} (hx : ∀ κ, GoodSt N M F κ (x κ)) (v : V n) :
    bet M F v (x (bk M F v)) = 2 - deg (Pst M F x) v := by
  classical
  have h1 : (deg (M ∪ F) v : ℝ) = deg ((M ∪ F) \ remd M F x) v + deg (remd M F x) v := by
    have hsub : remd M F x ⊆ M ∪ F := fun g hg => mem_union_right _ (mem_filter.1 hg).1
    have := deg_union_of_disjoint (F := (M ∪ F) \ remd M F x) (G := remd M F x) sdiff_disjoint v
    rw [sdiff_union_of_subset hsub] at this
    exact_mod_cast this
  have h2 : ∑ g ∈ F.filter (fun g => v ∈ g), (if g ∈ (x (bk M F v)).2 then (1 : ℝ) else 0) =
      deg (remd M F x) v := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
    congr 2
    ext g
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨-, h3, h4⟩; exact ⟨(mem_remd hx h3).2 h4, h3⟩
    · rintro ⟨h3, h4⟩; exact ⟨(mem_filter.1 h3).1, h4, (mem_remd hx h4).1 h3⟩
  have h3 : ∑ e ∈ (Ch M F (bk M F v)).filter (fun e => v ∈ e),
      (if (x (bk M F v)).1 = some e then (1 : ℝ) else 0) = deg (addd M F x) v := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
    congr 2
    ext e
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨-, h3, h4⟩; exact ⟨(mem_addd hx h3).2 h4, h3⟩
    · rintro ⟨h3, h4⟩; exact ⟨addd_ch hx h4 h3, h4, (mem_addd hx h4).1 h3⟩
  unfold bet
  rw [h2, h3, deg_Pst h hx, h1]; push_cast; ring

/-! ## The weight between blocks -/

open Classical in
/-- Restriction of `W` to the edges between distinct blocks. -/
noncomputable def betw (M F : Finset (Sym2 (V n))) (W : Sym2 (V n) → ℝ) (e : Sym2 (V n)) : ℝ :=
  if ∃ u v, e = s(u, v) ∧ bk M F u = bk M F v then 0 else W e

lemma betw_mk (M F : Finset (Sym2 (V n))) (W : Sym2 (V n) → ℝ) (u v : V n)
    [Decidable (bk M F u = bk M F v)] :
    betw M F W s(u, v) = if bk M F u = bk M F v then 0 else W s(u, v) := by
  unfold betw
  by_cases h : bk M F u = bk M F v
  · rw [if_pos h, if_pos ⟨u, v, rfl, h⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨a, b, hab, h'⟩
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h h'
    · exact h h'.symm

section Mean

variable {ε η : ℝ} {L N : ℕ} {M F : Finset (Sym2 (V n))} {W : Sym2 (V n) → ℝ} (h : BlkData ε η L M F W)

include h

lemma betw_weight : IsWeight (freeE M) (betw M F W) := by
  refine ⟨fun e => ?_, fun e he => ?_⟩ <;> unfold betw <;> split_ifs
  exacts [le_rfl, h.weight.nonneg e, rfl, h.weight.off e he]

lemma betw_le (e : Sym2 (V n)) : betw M F W e ≤ W e := by
  unfold betw; split_ifs <;> [exact h.weight.nonneg e; exact le_rfl]

/-- Degree of the weight between blocks. -/
lemma wdeg_betw (v : V n) :
    wdeg (betw M F W) v = wdeg W v - ∑ u ∈ Bl M F (bk M F v), W s(v, u) := by
  classical
  have h1 : ∑ u ∈ Bl M F (bk M F v), W s(v, u) = ∑ u, if bk M F v = bk M F u then W s(v, u) else 0 := by
    rw [← sum_filter]
    refine sum_congr (ext fun u => ?_) fun _ _ => rfl
    rw [mem_Bl, mem_filter]; simp [eq_comm]
  rw [h1]; unfold wdeg
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [betw_mk]; split_ifs <;> ring

lemma betw_low (v : V n) : wdeg W v / 2 ≤ wdeg (betw M F W) v := by
  rw [wdeg_betw h]
  have h1 := h.inner_le (bk M F v) v
  have h2 := mul_le_mul_of_nonneg_right h.small (h.pos v).le
  linarith [h.pos v]

/-- **Means.** The mean number of places at `v` is the degree of the weight between blocks. -/
lemma mean_bet {p : BSt n → ℝ} {v : V n} (hp : BlockLaw ε N M F W (bk M F v) p) :
    ∑ y, p y * bet M F v y = wdeg (betw M F W) v := by
  classical
  have h1 : ∀ y, p y * bet M F v y = (2 - deg (M ∪ F) v) * p y +
      ∑ g ∈ F.filter (fun g => v ∈ g), (if g ∈ y.2 then p y else 0) -
      ∑ e ∈ (Ch M F (bk M F v)).filter (fun e => v ∈ e), (if y.1 = some e then p y else 0) := fun y => by
    unfold bet
    rw [mul_sub, mul_add, mul_sum, mul_sum]
    simp only [mul_ite, mul_one, mul_zero]
    ring
  simp only [h1]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hp.total, sum_comm, sum_comm (s := univ)]
  rw [sum_congr rfl fun g hg => hp.removed g (h.Fi_of_mem (mem_filter.1 hg).1 (mem_filter.1 hg).2),
    sum_congr rfl fun e he => hp.added e (mem_filter.1 he).1]
  -- inner mass at `v`
  have h2 : ∑ u ∈ Bl M F (bk M F v), W s(v, u) =
      ∑ g ∈ F.filter (fun g => v ∈ g), W g + ∑ e ∈ (Ch M F (bk M F v)).filter (fun e => v ∈ e), W e := by
    rw [sum_inc, sum_inc, ← sum_union]
    · symm
      refine sum_subset (fun u hu => ?_) fun u hu hu' => ?_
      · rw [mem_Bl]
        rcases mem_union.1 hu with hu | hu
        · exact (mem_Fi.1 (h.Fi_of_mem (mem_filter.1 hu).2 (Sym2.mem_mk_left v u))).2 u (Sym2.mem_mk_right _ _)
        · exact (mem_Ch.1 (mem_filter.1 hu).2).2.2 u (Sym2.mem_mk_right _ _)
      · by_contra hne
        have h3 := h.weight.mem_of_ne hne
        refine hu' ?_
        by_cases h4 : s(v, u) ∈ F
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h4⟩)
        · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, mem_Ch.2 ⟨h3, h4, fun w hw => ?_⟩⟩)
          rcases Sym2.mem_iff.1 hw with rfl | rfl
          · rfl
          · exact mem_Bl.1 hu
    · rw [Finset.disjoint_left]
      intro u hu hu'
      exact (mem_Ch.1 (mem_filter.1 hu').2).2.1 (mem_filter.1 hu).2
  rw [wdeg_betw h, h2, h.dem, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have h3 : (ForestPieces.rr (M ∪ F) v : ℝ) = 2 - deg (M ∪ F) v := by
    have := h.forest.2.1 v
    unfold ForestPieces.rr; push_cast [Nat.cast_sub this]; ring
  rw [h3]
  unfold deg
  ring

end Mean

end Combined.Proofs.Pl
