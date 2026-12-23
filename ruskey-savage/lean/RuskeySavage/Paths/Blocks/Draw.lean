module

public import RuskeySavage.Paths.Blocks.State
public import RuskeySavage.Paths.Blocks.SpectralGap

@[expose] public section

/-!
# The proposition on paths and their ends, the independent draw of the states of the blocks

`lawB` is the product of the laws of the blocks, restricted to the states of positive probability. The
multiplier of a position is `elB v = β_v / deg v`, where `β_v = 2 - deg_P v` and `deg` is the degree of the
weight between blocks. The facts used by the choice theorem: means, balance, dependence of the balance of a region.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Pl

open Finset SimpleGraph RuskeySavage Mk

variable {n : ℕ}

noncomputable instance instFintypeBlk (M F : Finset (Sym2 (V n))) : Fintype (Blk M F) := by
  classical
  exact Fintype.ofSurjective (bk M F) fun κ => by
    induction κ using ConnectedComponent.ind with | h v => exact ⟨v, rfl⟩

/-- Independent states of the blocks. -/
@[reducible] noncomputable def lawB {M F : Finset (Sym2 (V n))} (p : Blk M F → BSt n → ℝ)
    (h1 : ∀ κ, ∑ x, p κ x = 1) (h0 : ∀ κ x, 0 ≤ p κ x) : FinProd :=
  { ι := Blk M F
    instFι := instFintypeBlk M F
    instDι := Classical.decEq _
    Ω := fun κ => {x : BSt n // 0 < p κ x}
    instFΩ := fun κ => by classical exact inferInstance
    instDΩ := fun κ => Classical.decEq _
    p := fun κ x => p κ x.1
    p_nonneg := fun κ x => x.2.le
    p_sum := fun κ => by
      classical
      rw [← h1 κ]
      exact sum_subtype_of_zero (P := fun x => 0 < p κ x) (f := p κ) fun x hx =>
        le_antisymm (not_lt.1 hx) (h0 κ x) }

section Data

variable {ε η : ℝ} {L N : ℕ} {M F : Finset (Sym2 (V n))} {W : Sym2 (V n) → ℝ} (h : BlkData ε η L M F W)
  {p : Blk M F → BSt n → ℝ} (hp : ∀ κ, BlockLaw ε N M F W κ (p κ))

/-- States of all the blocks in an outcome. -/
def stt {p : Blk M F → BSt n → ℝ} {h1 : ∀ κ, ∑ x, p κ x = 1} {h0 : ∀ κ x, 0 ≤ p κ x}
    (ω : (lawB p h1 h0).Outcome) (κ : Blk M F) : BSt n := (ω κ).1

/-- The product law of the block laws `hp`. -/
@[reducible] noncomputable def lawOf (hp : ∀ κ, BlockLaw ε N M F W κ (p κ)) : FinProd :=
  lawB p (fun κ => (hp κ).total) fun κ => (hp κ).nonneg

lemma stt_good (ω : (lawOf hp).Outcome) (κ : Blk M F) : GoodSt N M F κ (stt ω κ) :=
  (hp κ).good _ (ω κ).2.ne'

lemma expect_stt (κ : Blk M F) (f : BSt n → ℝ) :
    (lawOf hp).expect (fun ω => f (stt ω κ)) = ∑ y, p κ y * f y := by
  classical
  have h1 := Resampling.expect_coord (lawOf hp) κ fun x => f x.1
  refine h1.trans ?_
  exact sum_subtype_of_zero (P := fun x => 0 < p κ x) (f := fun y => p κ y * f y) fun y hy => by
    rw [le_antisymm (not_lt.1 hy) ((hp κ).nonneg y), zero_mul]

/-- Multiplier of the position `v`. -/
noncomputable def elB (hp : ∀ κ, BlockLaw ε N M F W κ (p κ)) (v : V n) (ω : (lawOf hp).Outcome) : ℝ :=
  bet M F v (stt ω (bk M F v)) / wdeg (betw M F W) v

lemma elB_dep (v : V n) : (lawOf hp).DependsOn (elB hp v) {bk M F v} := fun ω η' he => by
  unfold elB stt
  rw [he _ rfl]

include h

lemma betw_pos (v : V n) : 0 < wdeg (betw M F W) v := by
  linarith [betw_low h v, h.pos v]

/-- Demand after the draw: `deg · ℓ = 2 - deg_P`. -/
lemma dem_eq (ω : (lawOf hp).Outcome) (v : V n) :
    wdeg (betw M F W) v * elB hp v ω = 2 - deg (Pst M F (stt ω)) v := by
  unfold elB
  rw [mul_div_cancel₀ _ (betw_pos h v).ne', bet_eq h (stt_good hp ω)]

lemma elB_mean (v : V n) : (lawOf hp).expect (elB hp v) = 1 := by
  have h1 : ∀ ω : (lawOf hp).Outcome, elB hp v ω =
      1 / wdeg (betw M F W) v * bet M F v (stt ω (bk M F v)) := fun ω => by unfold elB; ring
  rw [FinProd.expect_congr _ h1, expect_smul, expect_stt hp, mean_bet h (hp _), one_div,
    inv_mul_cancel₀ (betw_pos h v).ne']

lemma dem_nat (ω : (lawOf hp).Outcome) (v : V n) : (2 : ℝ) - deg (Pst M F (stt ω)) v = 0 ∨
    1 ≤ (2 : ℝ) - deg (Pst M F (stt ω)) v := by
  have h1 := (Pst_forest h (stt_good hp ω)).2.1 v
  rcases Nat.lt_or_ge (deg (Pst M F (stt ω)) v) 2 with h2 | h2
  · right
    have : (deg (Pst M F (stt ω)) v : ℝ) ≤ 1 := by exact_mod_cast (by omega : deg (Pst M F (stt ω)) v ≤ 1)
    linarith
  · left
    rw [show deg (Pst M F (stt ω)) v = 2 by omega]; norm_num

lemma elB_nonneg (v : V n) (ω : (lawOf hp).Outcome) : 0 ≤ elB hp v ω := by
  have h1 := dem_eq h hp ω v
  have h2 := betw_pos h v
  by_contra hcon
  have h3 := mul_neg_of_pos_of_neg h2 (not_le.1 hcon)
  rcases dem_nat h hp ω v with h4 | h4 <;> linarith

/-- Positions of distinct blocks are independent. -/
lemma elB_indep {u v : V n} (huv : bk M F u ≠ bk M F v) :
    (lawOf hp).expect (fun ω => elB hp u ω * elB hp v ω) = 1 := by
  classical
  rw [(lawOf hp).expect_independent (S := {bk M F u}) (T := {bk M F v}) (by simpa using elB_dep hp u)
    (by simpa using elB_dep hp v) (by
      rw [Finset.disjoint_singleton]; exact huv), elB_mean h hp, elB_mean h hp, mul_one]

/-- Edges of `P` join opposite signs. -/
lemma Pst_sgn (ω : (lawOf hp).Outcome) (u v : V n) (he : s(u, v) ∈ Pst M F (stt ω)) : sgn u = -sgn v := by
  rcases mem_union.1 (Pst_sub h he) with h1 | h1
  · exact sgn_adj (h.maximal.1.1 _ h1)
  · exact sgn_adj (freeE_adj h1)

omit h in
/-- The two classes have the same size. -/
lemma sum_sgn (hn : 1 ≤ n) : ∑ v : V n, sgn v = 0 := by
  let i : Fin n := ⟨0, hn⟩
  have h1 : ∑ v : V n, sgn (fl i v) = ∑ v : V n, sgn v :=
    Fintype.sum_bijective (fl i) (Function.Involutive.bijective (fl_fl i)) _ _ fun _ => rfl
  simp only [sgn_fl, sum_neg_distrib] at h1
  linarith

/-- (iv) of the choice theorem: the demands are balanced. -/
lemma dem_bal (hn : 1 ≤ n) (ω : (lawOf hp).Outcome) :
    ∑ v, sgn v * (wdeg (betw M F W) v * elB hp v ω) = 0 := by
  classical
  have h1 := sum_signed_inner (H := indic (Pst M F (stt ω))) (E := Pst M F (stt ω))
    (fun e he => if_neg he) (Pst_sgn h hp ω) univ
  have h2 : ∀ v, sgn v * (wdeg (betw M F W) v * elB hp v ω) =
      2 * sgn v - sgn v * ∑ u, indic (Pst M F (stt ω)) s(v, u) := fun v => by
    rw [dem_eq h hp, ← wdeg_indic]; unfold wdeg; ring
  simp only [h2]
  rw [sum_sub_distrib, h1, ← mul_sum, sum_sgn hn]; ring

/-- Membership in `P` of an edge that is not prescribed reads only the state of its block. -/
lemma mem_Pst_iff {x : Blk M F → BSt n} (hx : ∀ κ, GoodSt N M F κ (x κ)) {e : Sym2 (V n)} {v : V n}
    (hv : v ∈ e) (he : e ∉ M) :
    e ∈ Pst M F x ↔ (e ∈ F ∧ e ∉ (x (bk M F v)).2) ∨ (x (bk M F v)).1 = some e := by
  classical
  unfold Pst
  rw [mem_union, mem_sdiff, mem_union, mem_remd hx hv, mem_addd hx hv]
  simp only [he, false_or]

/-- The balance of the region `false` reads only the blocks that contain an end of a vertical free edge. -/
lemma region_dep (s : Fin n) : (lawOf hp).DependsOn
    (fun ω => ∑ v ∈ univ.filter (fun v : V n => v s = false),
      sgn v * (wdeg (betw M F W) v * elB hp v ω))
    {κ | ∃ v : V n, v s = false ∧ s(v, fl s v) ∈ freeE M ∧ bk M F v = κ} := fun ω η' he => by
  classical
  set U := univ.filter fun v : V n => v s = false with hU
  have key : ∀ ω : (lawOf hp).Outcome, ∑ v ∈ U, sgn v * (wdeg (betw M F W) v * elB hp v ω) =
      ∑ v ∈ U, sgn v * (2 - indic (Pst M F (stt ω)) s(v, fl s v)) := fun ω => by
    have h1 := sum_signed_inner (H := indic (Pst M F (stt ω))) (E := Pst M F (stt ω))
      (fun e he => if_neg he) (Pst_sgn h hp ω) U
    rw [← sub_zero (∑ v ∈ U, sgn v * (2 - indic (Pst M F (stt ω)) s(v, fl s v))), ← h1, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have hv0 : v s = false := (mem_filter.1 hv).2
    have h2 : (deg (Pst M F (stt ω)) v : ℝ) = ∑ u ∈ U, indic (Pst M F (stt ω)) s(v, u) +
        indic (Pst M F (stt ω)) s(v, fl s v) := by
      rw [← wdeg_indic]; unfold wdeg
      rw [← sum_filter_add_sum_filter_not univ (fun u : V n => u s = false)]
      congr 1
      refine sum_eq_single (fl s v) (fun u hu hne => ?_) fun hcon => ?_
      · unfold indic
        refine if_neg fun hmem => hne ?_
        have hadj : (Q n).Adj v u := by
          rcases mem_union.1 (Pst_sub h hmem) with h3 | h3
          · exact h.maximal.1.1 _ h3
          · exact freeE_adj h3
        obtain ⟨i, hi⟩ := adj_iff_flip.1 hadj
        have hi' : u = fl i v := hi
        have hus := (mem_filter.1 hu).2
        have : s = i := by
          by_contra h4
          rw [hi', fl_other h4] at hus; exact hus hv0
        rw [hi', this]
      · exfalso; refine hcon (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [fl_same, hv0]; simp
    rw [dem_eq h hp, h2]; ring
  simp only [key]
  refine sum_congr rfl fun v hv => ?_
  have hv0 : v s = false := (mem_filter.1 hv).2
  congr 2
  unfold indic
  by_cases hM : s(v, fl s v) ∈ M
  · rw [if_pos (M_sub_Pst h (stt_good hp ω) hM), if_pos (M_sub_Pst h (stt_good hp η') hM)]
  · have h3 : stt ω (bk M F v) = stt η' (bk M F v) := by
      unfold stt
      rw [he (bk M F v) ⟨v, hv0, mem_freeE.2 ⟨fl_mem_edge s v, hM⟩, rfl⟩]
    have h4 : s(v, fl s v) ∈ Pst M F (stt ω) ↔ s(v, fl s v) ∈ Pst M F (stt η') := by
      rw [mem_Pst_iff h (stt_good hp ω) (Sym2.mem_mk_left _ _) hM,
        mem_Pst_iff h (stt_good hp η') (Sym2.mem_mk_left _ _) hM, h3]
    by_cases h5 : s(v, fl s v) ∈ Pst M F (stt ω)
    · rw [if_pos h5, if_pos (h4.1 h5)]
    · rw [if_neg h5, if_neg fun h6 => h5 (h4.2 h6)]

/-- Total demand of a block. -/
lemma dem_block (ω : (lawOf hp).Outcome) (κ : Blk M F) :
    ∑ v ∈ Bl M F κ, wdeg (betw M F W) v * elB hp v ω ≤ 2 + 2 * N := by
  classical
  have hx := stt_good hp ω
  have h1 : ∀ v ∈ Bl M F κ, wdeg (betw M F W) v * elB hp v ω ≤
      ForestPieces.rr (M ∪ F) v + deg ((stt ω κ).2) v := fun v hv => by
    have hvκ := mem_Bl.1 hv
    rw [dem_eq h hp, deg_Pst h hx]
    have h2 : deg (M ∪ F) v ≤ deg ((M ∪ F) \ remd M F (stt ω)) v + deg ((stt ω κ).2) v := by
      refine le_trans (card_le_card fun e he => ?_) (card_union_le _ _)
      obtain ⟨h3, h4⟩ := mem_filter.1 he
      by_cases h5 : e ∈ remd M F (stt ω)
      · refine mem_union_right _ (mem_filter.2 ⟨?_, h4⟩)
        have := (mem_remd hx h4).1 h5
        rwa [hvκ] at this
      · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨h3, h5⟩, h4⟩)
    have h3 := h.forest.2.1 v
    have h4 : 2 ≤ ForestPieces.rr (M ∪ F) v + deg ((stt ω κ).2) v +
        (deg ((M ∪ F) \ remd M F (stt ω)) v + deg (addd M F (stt ω)) v) := by unfold ForestPieces.rr; omega
    have h5 : (2 : ℝ) ≤ ForestPieces.rr (M ∪ F) v + deg ((stt ω κ).2) v +
        (deg ((M ∪ F) \ remd M F (stt ω)) v + deg (addd M F (stt ω)) v) := by exact_mod_cast h4
    push_cast; linarith
  have h2 : ∑ v ∈ Bl M F κ, ForestPieces.rr (M ∪ F) v ≤ 2 := by
    induction κ using ConnectedComponent.ind with
    | h u =>
      refine le_trans (le_of_eq ?_) (comp_rr_le h.forest.1 h.forest.2.1 u)
      refine sum_congr (ext fun v => ?_) fun _ _ => rfl
      rw [mem_Bl, mem_filter]
      exact ⟨fun hv => ⟨mem_univ _, (bk_eq.1 hv).symm'⟩, fun hv => bk_eq.2 hv.2.symm'⟩
  have h3 : ∑ v ∈ Bl M F κ, deg ((stt ω κ).2) v ≤ 2 * N := by
    calc _ ≤ ∑ v, deg ((stt ω κ).2) v := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * ((stt ω κ).2).card := ForestPieces.sum_deg_eq (h.forest.1.mono fun g hg =>
          mem_union_right _ (mem_Fi.1 ((hx κ).sub hg)).1)
      _ ≤ _ := Nat.mul_le_mul_left 2 (hx κ).card
  calc _ ≤ ∑ v ∈ Bl M F κ, ((ForestPieces.rr (M ∪ F) v : ℝ) + deg ((stt ω κ).2) v) := sum_le_sum h1
    _ = ((∑ v ∈ Bl M F κ, ForestPieces.rr (M ∪ F) v : ℕ) : ℝ) + ((∑ v ∈ Bl M F κ, deg ((stt ω κ).2) v : ℕ) : ℝ) := by
        rw [sum_add_distrib]; push_cast; rfl
    _ ≤ _ := by
        have h4 : ((∑ v ∈ Bl M F κ, ForestPieces.rr (M ∪ F) v : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h2
        have h5 : ((∑ v ∈ Bl M F κ, deg ((stt ω κ).2) v : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast h3
        linarith

omit hp in
/-- Size of a block. -/
lemma card_block (κ : Blk M F) : ((Bl M F κ).card : ℝ) * ε ≤ 2 + 2 * ε * L := by
  refine le_trans ?_ (h.mass_le κ)
  rw [← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun v _ => ?_
  have h1 := h.maximal.1.2 v
  have h2 := h.degH v
  rw [h.dem]
  rcases Nat.eq_zero_or_pos (deg F v) with h3 | h3
  · have : (1 : ℝ) ≤ ForestPieces.rr (M ∪ F) v := by
      exact_mod_cast (by unfold ForestPieces.rr; omega : 1 ≤ ForestPieces.rr (M ∪ F) v)
    rw [h3]; push_cast; linarith [h.eps1]
  · have h5 : (1 : ℝ) ≤ deg F v := by exact_mod_cast h3
    have h6 : (0 : ℝ) ≤ ForestPieces.rr (M ∪ F) v := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h5 h.eps0.le
    linarith

end Data

end Combined.Proofs.Pl
