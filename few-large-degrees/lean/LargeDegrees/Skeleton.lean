module

public import LargeDegrees.Hosts
public import MixedDegree.Main

@[expose] public section

/-!
# Theorem A of the article from the named statements

`theoremA_of` : theorem A follows from the counting theorem, the crude bound of § 3, the spectral tail bound for
random regular graphs, and the six cases of §§ 7 and 8. The main theorem of the previous article is used directly.
-/

namespace LargeDegrees

open Finset BoundedDegree Spectral Filter
open scoped Classical

noncomputable section

/-! ## Almost complete hosts (§ 8.2) -/

variable {N s : ℕ}

lemma card_neighbors {H : SimpleGraph (Fin N)} (hH : IsRegular H s) (u : Fin N) : (H.neighborFinset u).card = s := by
  rw [← hH u, Set.ncard_eq_toFinset_card']
  rfl

lemma quad_eq (H : SimpleGraph (Fin N)) (x : Fin N → ℝ) :
    quad H x = ∑ u, ∑ v, (if H.Adj u v then x u * x v else 0) := by
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : H.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, h]

lemma abs_quad_le {H : SimpleGraph (Fin N)} {k : ℕ} (hH : IsRegular H k) (x : Fin N → ℝ) :
    |quad H x| ≤ k * ∑ v, x v ^ 2 := by
  have row : ∀ u, ∑ v, H.adjMatrix ℝ u v = k := fun u => by
    simp only [SimpleGraph.adjMatrix_apply]
    rw [sum_boole, ← card_neighbors hH u, SimpleGraph.neighborFinset_eq_filter]
  have col : ∀ v, ∑ u, H.adjMatrix ℝ u v = k := fun v => by
    rw [← row v]
    exact sum_congr rfl fun u _ => by simp [SimpleGraph.adjMatrix_apply, H.adj_comm]
  have h : ∀ u v, |H.adjMatrix ℝ u v * (x u * x v)|
      ≤ H.adjMatrix ℝ u v * (x u ^ 2 / 2) + H.adjMatrix ℝ u v * (x v ^ 2 / 2) := by
    intro u v
    have h0 : 0 ≤ H.adjMatrix ℝ u v := by
      simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    rw [abs_mul, abs_of_nonneg h0, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x u - x v), sq_nonneg (x u + x v)]
  calc |quad H x| ≤ ∑ u, ∑ v, |H.adjMatrix ℝ u v * (x u * x v)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ u, ∑ v, (H.adjMatrix ℝ u v * (x u ^ 2 / 2) + H.adjMatrix ℝ u v * (x v ^ 2 / 2)) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => h u v
    _ = k * ∑ v, x v ^ 2 := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun u v => H.adjMatrix ℝ u v * (x v ^ 2 / 2))]
        simp only [← sum_mul, row, col]
        rw [← mul_sum, ← sum_div]; ring

/-- Spectral norm of a regular graph from the degree of its complement. -/
lemma specBound_of_dense {H : SimpleGraph (Fin N)} (hH : IsRegular H s) : SpecBound H (((N - 1 - s : ℕ) : ℝ) + 1) := by
  intro x hx
  have e : quad H x = -(∑ v, x v ^ 2) - quad Hᶜ x := by
    have h : quad H x + quad Hᶜ x = -(∑ v, x v ^ 2) := by
      have k : ∀ u v, (if H.Adj u v then x u * x v else 0) + (if Hᶜ.Adj u v then x u * x v else 0)
          = x u * x v - (if u = v then x u * x v else 0) := fun u v => by
        by_cases huv : u = v
        · subst huv; simp
        · by_cases ha : H.Adj u v <;> simp [huv, ha, SimpleGraph.compl_adj]
      rw [quad_eq, quad_eq, ← sum_add_distrib]
      simp only [← sum_add_distrib]
      trans ∑ u, ∑ v, (x u * x v - (if u = v then x u * x v else 0))
      · exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by convert k u v
      simp only [sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum, hx, mul_zero, sum_const_zero, zero_sub,
        pow_two]
      rw [sum_neg_distrib]
    linarith
  have h := abs_quad_le hH.compl x
  have h0 : 0 ≤ ∑ v, x v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_of_nonneg h0]
  linarith

theorem denseHost_of (himp : ImportedFactorCount) : DenseHostEstimate := by
  intro ω hω ε hε
  obtain ⟨N₁, h1⟩ := himp ω hω ε hε
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop N₁, eventually_sizes] with N n1 S
  intro s d hsN hNs hNd hd hsd H hH hsmall
  have hN := S.N1
  have N0 : (0 : ℝ) < N := by linarith
  have hreg := mem_regs.1 hH
  set t := N - 1 - s with ht
  have hsp : SpecBound H (specT N) := by
    refine (specBound_of_dense hreg).mono ?_
    rw [← ht]
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ Real.sqrt N := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by linarith)
    have h4 : Real.sqrt N * 2 ≤ Real.sqrt N * Real.log N :=
      mul_le_mul_of_nonneg_left (by linarith [S.L16]) (Real.sqrt_nonneg _)
    unfold specT; linarith
  exact h1 N n1 s d hsN hNs hNd hd hsd H hH hsp

/-! ## Assembly of the cases -/

/-- For `N` large a large degree exceeds `Δ`. -/
lemma delta_lt {ω : ℕ → ℝ} (hω : SlowFunction ω) (Δ : ℕ) : ∀ᶠ N : ℕ in atTop, (Δ : ℝ) < (N : ℝ) / ω N := by
  filter_upwards [eventually_sizes, eventually_omega_le hω 1 one_pos,
    eventually_log_rpow (1 / 2) (1 / (Δ + 1)) (by norm_num) (by positivity), eventually_rpow_ge (1 / 2) 2 (by norm_num)]
    with N S hw hL h2
  have N0 : (0 : ℝ) < N := by linarith [S.N1]
  have w0 : 0 < ω N := zero_lt_one.trans_le (hω.one_le N)
  rw [one_mul] at hw
  rw [lt_div_iff₀ w0]
  have h3 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = N := by
    rw [← Real.rpow_add N0]; norm_num
  have h4 : ω N * (Δ + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have := hw.trans hL
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
    exact this
  have h5 : (N : ℝ) ^ ((1 : ℝ) / 2) < N := by
    have := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg N0.le ((1 : ℝ) / 2))
    have := Real.rpow_pos_of_pos N0 ((1 : ℝ) / 2)
    linarith
  linarith

lemma ratio_of_bounds {R M ε : ℝ} (hM : 0 < M) (h1 : (1 - ε) * M ≤ R) (h2 : R ≤ (1 + ε) * M) : |R / M - 1| ≤ ε := by
  have a : 1 - ε ≤ R / M := (le_div_iff₀ hM).2 h1
  have b : R / M ≤ 1 + ε := (div_le_iff₀ hM).2 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Theorem A from the hypotheses.** -/
theorem theoremA_of (himp : ImportedFactorCount) (hcr : CrudeUpper) (htail : SpectralTail) (hlA : LowerA) (huA : UpperA) (hfew : FewB) (hlB : LowerB) (huB : UpperB) (hnone : NoneB) :
    TheoremA := by
  have hmean := hostMean_of himp hcr htail
  have hent := hostEntropy_of himp hcr htail
  intro Δ ω hω ε hε
  obtain ⟨N1, a1⟩ := hlA hmean Δ ω hω ε hε
  obtain ⟨N2, a2⟩ := huA hent (hlA hmean) Δ ω hω ε hε
  obtain ⟨N3, a3⟩ := hfew (denseHost_of himp) Δ ω hω ε hε
  obtain ⟨N4, a4⟩ := hlB hmean Δ ω hω ε hε
  obtain ⟨N5, a5⟩ := huB hent (hlB hmean) Δ ω hω ε hε
  obtain ⟨N6, a6⟩ := hnone Δ ω hω ε hε
  obtain ⟨N7, a7⟩ := MixedDegree.theoremMain Δ ε hε
  obtain ⟨N8, a8⟩ := eventually_atTop.1 (delta_lt hω Δ)
  refine ⟨max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) (max N7 N8)), fun N hN r d hd h => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨n1, n2⟩, n3, n4⟩, ⟨n5, n6⟩, n7, n8⟩ := hN
  have hM := mainTerm_pos N d
  have few : (univ.filter fun i => Δ < d i).card ≤ 2 → |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε :=
    fun h => a7 N n7 r d hd (Or.inl h)
  rcases h with hA | hB
  · by_cases h2 : (univ.filter fun i => Δ < d i).card ≤ 2
    · exact few h2
    have hc : CA N Δ ω d := ⟨hA, by omega⟩
    exact ratio_of_bounds hM (a1 N n1 r d hd hc) (a2 N n2 r d hd hc)
  · by_cases hE : (inter N Δ ω d).Nonempty
    swap
    · refine few (le_trans (card_le_card fun i hi => ?_) hB.1)
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      by_contra h
      exact hE ⟨i, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2, not_le.1 h⟩⟩
    have hc : CB N Δ ω d := ⟨condB_iff.1 hB, hE⟩
    by_cases hG : (large N ω d).Nonempty
    swap
    · exact a6 N n6 r d hd ⟨hc, not_nonempty_iff_eq_empty.1 hG⟩
    by_cases hs : (rest N ω d : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10)
    · exact a3 N n3 r d hd ⟨hc, hG, hs⟩
    have hc' : CMany N Δ ω d := ⟨hc, hG, not_le.1 hs⟩
    exact ratio_of_bounds hM (a4 N n4 r d hd hc') (a5 N n5 r d hd hc')

end

end LargeDegrees
