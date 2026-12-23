module

public import RuskeySavage.Tools.StarNeighbors
public import RuskeySavage.Flow.Assembly

@[expose] public section

/-!
# The lemma on scattered vertices
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Filter Topology

variable {n : ℕ}

/-- A vertex of a matching has at least `n - 1` free neighbours. -/
lemma card_free_dirs {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1) (v : V n) :
    n - 1 ≤ (univ.filter fun i : Fin n => s(v, fl i v) ∈ freeE M).card := by
  classical
  have h1 : (univ.filter fun i : Fin n => s(v, fl i v) ∉ freeE M).card ≤ 1 := by
    refine card_le_one.2 fun i hi j hj => ?_
    have key : ∀ i : Fin n, s(v, fl i v) ∉ freeE M → s(v, fl i v) ∈ M.filter (fun e => v ∈ e) := by
      intro i h
      refine mem_filter.2 ⟨?_, Sym2.mem_mk_left _ _⟩
      by_contra hc
      exact h (mem_freeE.2 ⟨edge_flip_mem i v, hc⟩)
    have h := card_le_one.1 (hM v) _ (key i (mem_filter.1 hi).2) _ (key j (mem_filter.1 hj).2)
    exact fl_ne_of_ne v (Sym2.congr_right.1 h)
  have h2 := card_filter_add_card_filter_not (s := univ)
    (fun i : Fin n => s(v, fl i v) ∈ freeE M)
  rw [card_univ, Fintype.card_fin] at h2
  omega

/-- **The lemma on scattered vertices.** -/
theorem toolSparse : ToolSparse := by
  classical
  intro C hC
  obtain ⟨n₁, h₁⟩ := toolStars (1 / 2) C (by norm_num) hC
  have ev : ∀ᶠ n : ℕ in atTop, qP n ≤ 1 ∧ 2 ≤ (n : ℝ) ∧
      (qP n)⁻¹ + 2 ≤ 10 * deltaP n * ((n : ℝ) / 2 - 1) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 : ℝ),
      eventually_ge_atTop 1,
      eventually_rpow_le (c := 1 / 2) (α := 1 / 100000) (β := 1 - 6 / 1000) (by norm_num)
        (by norm_num)]
      with n h8 h1 h
    have hn0 : (0 : ℝ) < n := by linarith
    have hq0 := qP_pos n
    refine ⟨qP_le_one n, by linarith, ?_⟩
    have hq : (qP n)⁻¹ ≤ 2 * (n : ℝ) ^ (1 / 100000 : ℝ) := by
      have := (KP_bounds h1).2
      unfold qP; rw [one_div, inv_inv]; linarith
    have hge : 1 ≤ (n : ℝ) ^ (1 / 100000 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hδn : deltaP n * n = (n : ℝ) ^ (1 - 6 / 1000 : ℝ) := by
      rw [deltaP_eq, sub_eq_neg_add, Real.rpow_add hn0, Real.rpow_one]
    have hδ := deltaP_pos h1
    have h3 : 10 * deltaP n * ((n : ℝ) / 4) ≤ 10 * deltaP n * ((n : ℝ) / 2 - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 10 * deltaP n * ((n : ℝ) / 4) = 5 / 2 * (deltaP n * n) := by ring
    have h5 : 0 ≤ (n : ℝ) ^ (1 - 6 / 1000 : ℝ) := Real.rpow_nonneg hn0.le _
    linarith
  obtain ⟨n₂, h₂⟩ := exists_forall_ge ev
  refine ⟨max n₁ (max n₂ 1), fun n hn M d I A L' hM hd hloc hL' hnb hball => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3⟩ := hn
  obtain ⟨hq1, h2n, hqd⟩ := h₂ n hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ := deltaP_pos hn3
  set Al : V n → Finset (V n) := fun v => (A \ I).filter fun y => s(v, y) ∈ freeE M with hAl
  have hAlb : ∀ v ∈ L', (∀ u ∈ Al v, (Q n).Adj v u) ∧ 1 / 2 * (n : ℝ) ≤ (Al v).card := by
    intro v hv
    refine ⟨fun u hu => (mem_freeE.1 (mem_filter.1 hu).2).1, ?_⟩
    set N := (univ.filter fun i : Fin n => s(v, fl i v) ∈ freeE M).image (fun i => fl i v) with hN
    have hNc : n - 1 ≤ N.card := by
      rw [hN, card_image_of_injective _ (fun i j h => fl_ne_of_ne v h)]
      exact card_free_dirs hM.2 v
    have hNf : ∀ y ∈ N, s(v, y) ∈ freeE M := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 hi).2
    have hsub : N ⊆ Al v ∪ I.filter (fun y => s(v, y) ∈ freeE M) := by
      intro y hy
      have hf := hNf y hy
      have hyA := hnb v hv y hf
      by_cases hyI : y ∈ I
      · exact mem_union_right _ (mem_filter.2 ⟨hyI, hf⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hyA, hyI⟩, hf⟩)
    set J := I.filter (fun y => s(v, y) ∈ freeE M) with hJ
    have hJc : (J.card : ℝ) ≤ (n : ℝ) / 2 - 1 := by
      have h1 := card_nsmul_le_sum J d (10 * deltaP n) fun y _ => (hd y).1
      rw [nsmul_eq_mul] at h1
      have h2 := hloc v (mem_sdiff.1 (hL' hv)).1
      rw [← hJ] at h2
      have h3 := (h1.trans h2).trans hqd
      rw [mul_comm] at h3
      exact le_of_mul_le_mul_left h3 (by positivity)
    have h4 := (card_le_card hsub).trans (card_union_le _ _)
    have h5 : n ≤ (Al v).card + J.card + 1 := by omega
    have h6 : (n : ℝ) ≤ (Al v).card + J.card + 1 := by exact_mod_cast h5
    linarith
  obtain ⟨At, hAt, hload⟩ := h₁ n hn1 L' Al hAlb hball
  have h1 : ∀ v ∈ L', (n : ℝ) / 4 ≤ (((A \ I).bipartiteAbove (fun v u => u ∈ At v) v).card : ℝ) := by
    intro v hv
    have h2 := (hAt v hv).2
    have h3 : At v ⊆ (A \ I).bipartiteAbove (fun v u => u ∈ At v) v := fun u hu =>
      mem_filter.2 ⟨(mem_filter.1 ((hAt v hv).1 hu)).1, hu⟩
    have h4 : ((At v).card : ℝ) ≤ (((A \ I).bipartiteAbove (fun v u => u ∈ At v) v).card : ℝ) := by
      exact_mod_cast card_le_card h3
    linarith
  have h2 : ∀ u ∈ A \ I, ((L'.bipartiteBelow (fun v u => u ∈ At v) u).card : ℝ) ≤
      (n : ℝ) ^ (1 / 8 : ℝ) := fun u _ => (hload u).le
  have h3 := card_nsmul_le_sum L'
    (fun v => (((A \ I).bipartiteAbove (fun v u => u ∈ At v) v).card : ℝ)) _ h1
  have h4 := sum_le_card_nsmul (A \ I)
    (fun u => ((L'.bipartiteBelow (fun v u => u ∈ At v) u).card : ℝ)) _ h2
  rw [nsmul_eq_mul] at h3 h4
  have h5 : ∑ v ∈ L', (((A \ I).bipartiteAbove (fun v u => u ∈ At v) v).card : ℝ) =
      ∑ u ∈ A \ I, ((L'.bipartiteBelow (fun v u => u ∈ At v) u).card : ℝ) := by
    exact_mod_cast sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun v u => u ∈ At v) (s := L') (t := A \ I)
  have h6 := h3.trans (h5.le.trans h4)
  have e : (n : ℝ) ^ (1 / 8 : ℝ) = n * (n : ℝ) ^ (-(7 / 8) : ℝ) := by
    conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]; norm_num
  rw [e] at h6
  refine le_of_mul_le_mul_left (?_ : (n : ℝ) / 4 * L'.card ≤ n / 4 * _) (by positivity)
  linarith

end Combined.Flow
