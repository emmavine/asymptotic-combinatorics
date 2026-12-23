module

public import RuskeySavage.Grid.Main
public import Tests.UniformWeight

@[expose] public section

/-!
# The hypotheses of the grid theorem are satisfiable with `f ≠ 0`

`M` is a perfect matching of case (a). `f` is a small weight on one free edge `e₀`, and `Y` is the uniform
weight minus `f`. The degree of `f` at the ends of `e₀` is not a multiple of the mesh, so the rounding is
not trivial.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

/-- **Check for the grid theorem.** -/
theorem grid_example {n : ℕ} (hn : 25 ≤ n) {A ε q : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10)
    (hεA : (n : ℝ) ^ (-A) ≤ ε) (hq : 0 < q) (hq4 : q ≤ 1 / 4) :
    ∃ (M : Finset (Sym2 (V n))) (f Y : Sym2 (V n) → ℝ), IsMaximalMatchingOf (Q n) M ∧
      (∃ e, f e ≠ 0) ∧ GridData (1 / 2) A 2 ε q M none f Y ∅ := by
  classical
  obtain ⟨M, hM, hc⟩ := exists_perfect_inCase n (by omega)
  have hn25 : (25 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmax : IsMaximalMatchingOf (Q n) M := by
    refine ⟨hM.1, fun e he hne hM' => ?_⟩
    induction e using Sym2.ind with
    | h u v =>
      have h1 := hM'.2 u
      rw [deg_insert hne, if_pos (Sym2.mem_mk_left _ _), hM.2 u] at h1
      omega
  -- a free edge
  obtain ⟨a, b, he₀⟩ : ∃ a b, s(a, b) ∈ freeE M := by
    let x : V n := fun _ => false
    have h1 : 0 < deg (freeE M) x := by rw [deg_freeE_perfect hM]; omega
    obtain ⟨e, he, -⟩ := deg_pos_iff.1 h1
    induction e using Sym2.ind with | h a b => exact ⟨a, b, he⟩
  have hab : a ≠ b := (freeE_adj he₀).ne
  set c : ℝ := 1 / ((n : ℝ) - 1) with hcdef
  have hc0 : 0 < c := one_div_pos.2 (by linarith)
  have hc1 : c ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set f : Sym2 (V n) → ℝ := fun e => c / 2 * oneEdge s(a, b) e with hf
  have hone : ∀ e, 0 ≤ oneEdge s(a, b) e ∧ oneEdge s(a, b) e ≤ 1 := fun e => by
    unfold oneEdge; split_ifs <;> norm_num
  have hoff : ∀ e ∉ freeE M, oneEdge s(a, b) e = 0 := fun e he => by
    unfold oneEdge; exact if_neg fun h => he (by rw [h]; exact he₀)
  have hfd : ∀ v, 0 ≤ wdeg f v ∧ wdeg f v ≤ c / 2 := fun v => by
    have h1 : wdeg f v = c / 2 * wdeg (oneEdge s(a, b)) v := by
      unfold wdeg; simp only [hf]; rw [mul_sum]
    rw [h1, wdeg_oneEdge hab]
    have h2 : (0 : ℝ) ≤ (if v = a then 1 else 0) + (if v = b then 1 else 0) ∧
        (if v = a then (1 : ℝ) else 0) + (if v = b then 1 else 0) ≤ 1 := by
      by_cases h3 : v = a
      · rw [if_pos h3, if_neg fun h => hab (h3.symm.trans h)]; norm_num
      · rw [if_neg h3]; split_ifs <;> norm_num
    constructor <;> nlinarith [h2.1, h2.2]
  set Y : Sym2 (V n) → ℝ := fun e => unifW M e - f e with hY
  have hYd : ∀ v, wdeg Y v = 1 - wdeg f v := fun v => by
    have h1 := wdeg_unifW hM (by omega) v
    unfold wdeg at h1 ⊢
    simp only [hY]; rw [sum_sub_distrib, h1]
  have hYb : ∀ e ∈ freeE M, c / 2 ≤ Y e ∧ Y e ≤ c := fun e he => by
    simp only [hY, hf, unifW]
    rw [if_pos he, ← hcdef]
    constructor <;> nlinarith [(hone e).1, (hone e).2]
  have hYoff : ∀ e ∉ freeE M, Y e = 0 := fun e he => by
    simp only [hY, hf, unifW]; rw [if_neg he, hoff e he]; ring
  have hYlow : ∀ v, 1 / 2 ≤ wdeg Y v := fun v => by rw [hYd]; linarith [(hfd v).2]
  have hholes : holes M = ∅ := filter_eq_empty_iff.2 fun v _ h => by rw [hM.2 v] at h; omega
  refine ⟨M, f, Y, hmax, ⟨s(a, b), ?_⟩, ?_⟩
  · simp only [hf, oneEdge, if_true, mul_one]; positivity
  · refine ⟨hM.1.2, hc, ⟨fun e => mul_nonneg (by linarith) (hone e).1, fun e he => ?_⟩,
      ⟨fun e => ?_, hYoff⟩, ?_, fun v => ?_, fun v => ?_, fun e he => ?_, fun u v => ?_,
      fun v hv => ?_, fun v hv => absurd hv (notMem_empty v), hε, hε1, hεA, hq, hq4⟩
    · simp only [hf]; rw [hoff e he, mul_zero]
    · by_cases he : e ∈ freeE M
      · linarith [(hYb e he).1]
      · rw [hYoff e he]
    · -- the support of `f` is one edge
      intro T hT hTne
      have h1 : T = {s(a, b)} := by
        refine (subset_singleton_iff.1 fun e he => ?_).resolve_left hTne.ne_empty
        have h2 := mem_wsupp.1 (hT he)
        rw [mem_singleton]
        by_contra hne
        exact h2 (by simp only [hf, oneEdge]; rw [if_neg hne, mul_zero])
      refine ⟨a, ?_⟩
      rw [h1]; unfold deg
      rw [filter_singleton, if_pos (Sym2.mem_mk_left _ _), card_singleton]
    · rw [hYd]; unfold bdem; rw [hM.2 v]; norm_num
    · linarith [hYlow v]
    · refine le_trans ?_ (hYb e he).1
      have h1 : (n : ℝ) ^ (-(2 : ℝ)) = 1 / (n : ℝ) ^ 2 := by
        rw [Real.rpow_neg hn0.le, one_div]
        congr 1; exact_mod_cast Real.rpow_natCast (n : ℝ) 2
      rw [h1, hcdef, div_div]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    · -- quotient: `c ≤ n^{-1/2} / 4`
      set r := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hr
      have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
      have h1 : r * r * n = 1 := by
        rw [hr, ← Real.rpow_add hn0]; norm_num
        rw [Real.rpow_neg_one]; exact inv_mul_cancel₀ hn0.ne'
      have h2 : r ≤ 1 / 5 := by
        by_contra hcon
        have h3 : 1 / 25 < r * r := by nlinarith [not_le.1 hcon]
        nlinarith
      have h3 : c ≤ r * (1 / 2 * (1 / 2)) := by
        rw [hcdef, div_le_iff₀ (by linarith)]
        have h4 : 5 ≤ r * n := by
          by_contra hcon
          have : r * (r * n) < r * 5 := mul_lt_mul_of_pos_left (not_le.1 hcon) hr0
          nlinarith
        nlinarith
      have h4 : (1 / 2 : ℝ) * (1 / 2) ≤ wdeg Y u * wdeg Y v :=
        mul_le_mul (hYlow u) (hYlow v) (by norm_num) (by linarith [hYlow u])
      have h5 : Y s(u, v) ≤ c := by
        by_cases he : s(u, v) ∈ freeE M
        · exact (hYb _ he).2
        · rw [hYoff _ he]; exact hc0.le
      exact (h5.trans h3).trans (mul_le_mul_of_nonneg_left h4 hr0.le)
    · rw [hholes] at hv; exact absurd hv (notMem_empty v)

end Combined.Proofs
