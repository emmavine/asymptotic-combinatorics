module

public import MixedDegree.Main
public import BoundedDegree.Statement

@[expose] public section

/-!
# Corollary C of the article

Fix `Δ` and a sequence `ε_N → 0`. Uniformly over the admissible lists with `r ≤ ε_N N` covered by Theorem A:
`R(d) = (1 + o(1)) Φ(d)`. Along any sequence of covered lists, `R/Φ → 1` iff `r/N → 0`.
-/

namespace MixedDegree

open Finset Filter Topology BoundedDegree

/-- The main theorem for covered lists. -/
lemma main_covered (Δ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → Covered N Δ d →
      |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε := by
  obtain ⟨N₀, h⟩ := theoremMain Δ ε hε
  refine ⟨N₀, fun N hN r d hd hc => h N hN r d hd ?_⟩
  rcases hc with hc | hc
  · exact Or.inl hc
  set S := univ.filter fun i => Δ < d i with hS
  rcases S.eq_empty_or_nonempty with h0 | hne
  · exact Or.inl (by rw [h0, card_empty]; omega)
  obtain ⟨i₀, hi₀, hmax⟩ := exists_mem_eq_sup S hne d
  refine Or.inr ⟨{i₀}, (card_singleton _).le, le_of_eq_of_le ?_ hc⟩
  have e := sum_sdiff (f := d) (singleton_subset_iff.2 hi₀)
  rw [sum_singleton] at e
  rw [hmax, ← e, Nat.add_sub_cancel]

/-- `-r/(4N) ≤ (1/N) ∑ u(d_i) ≤ -r/(6N)`. -/
lemma uu_sum_bounds (N : ℕ) {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) :
    -((r : ℝ) / N / 4) ≤ (∑ i, uu (d i)) / N ∧ (∑ i, uu (d i)) / N ≤ -((r : ℝ) / N / 6) := by
  have h : ∀ i, -(1 / 4 : ℝ) ≤ uu (d i) ∧ uu (d i) ≤ -(1 / 6) := by
    intro i
    have h1 : (1 : ℝ) ≤ d i := by exact_mod_cast hd i
    have h2 : 1 / (12 * (d i : ℝ)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h3 : 0 ≤ 1 / (12 * (d i : ℝ)) := by positivity
    unfold uu
    constructor <;> linarith
  have lo := sum_le_sum (s := univ) fun i _ => (h i).1
  have hi := sum_le_sum (s := univ) fun i _ => (h i).2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  constructor
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right lo N0)
    ring
  · refine (div_le_div_of_nonneg_right hi N0).trans (le_of_eq ?_)
    ring

lemma ratio_Phi (N : ℕ) {r : ℕ} (d : Fin r → ℕ) :
    (numFact N d : ℝ) / Phi N d = (numFact N d : ℝ) / mainTerm N d * Real.exp ((∑ i, uu (d i)) / N) := by
  have h := (mainTerm_pos N d).ne'
  unfold mainTerm at h ⊢
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  field_simp

/-- **Corollary C**, first part. -/
theorem corollaryC_main : CorollaryCMain := by
  intro Δ eps heps ε hε
  set η : ℝ := min ε 1 / 8 with hηdef
  have η0 : 0 < η := div_pos (lt_min hε one_pos) (by norm_num)
  have η1 : η ≤ 1 / 8 := by have := min_le_right ε 1; rw [hηdef]; linarith
  have ηε : 8 * η ≤ ε := by have := min_le_left ε 1; rw [hηdef]; linarith
  obtain ⟨N₁, h1⟩ := main_covered Δ η η0
  obtain ⟨N₂, h2⟩ := eventually_atTop.1 (heps.eventually (ge_mem_nhds η0))
  refine ⟨max (max N₁ N₂) 1, fun N hN r d hd hr hc => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have NR : (0 : ℝ) < N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have q := h1 N hN1 r d hd hc
  have rN : (r : ℝ) / N ≤ η := by
    rw [div_le_iff₀ NR]
    exact hr.trans (mul_le_mul_of_nonneg_right (h2 N hN2) NR.le)
  have rN0 : 0 ≤ (r : ℝ) / N := by positivity
  obtain ⟨lo, hi⟩ := uu_sum_bounds N (d := d) hd.pos
  set t : ℝ := (∑ i, uu (d i)) / N with ht
  have tη : |t| ≤ η := by rw [abs_le]; constructor <;> linarith
  have e := Real.abs_exp_sub_one_le (tη.trans (by linarith))
  have e' : |Real.exp t - 1| ≤ 2 * η := e.trans (by linarith)
  rw [ratio_Phi, ← ht]
  set x := (numFact N d : ℝ) / mainTerm N d with hx
  have id : x * Real.exp t - 1 = (x - 1) * Real.exp t + (Real.exp t - 1) := by ring
  have E : Real.exp t ≤ 1 + 2 * η := by linarith [(abs_le.1 e').2]
  rw [id]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos t)]
  have m := mul_le_mul q E (Real.exp_pos t).le η0.le
  have s : η * (1 + 2 * η) ≤ η * 2 := mul_le_mul_of_nonneg_left (by linarith) η0.le
  linarith

/-- **Corollary C**, "the hypothesis is sharp". -/
theorem corollaryC_main_sharp : CorollaryCMainSharp := by
  intro Δ N r d hN hd hc
  set q : ℕ → ℝ := fun n => (numFact (N n) (d n) : ℝ) / mainTerm (N n) (d n) with hq
  set t : ℕ → ℝ := fun n => (∑ i, uu (d n i)) / N n with ht
  have q1 : Tendsto q atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, h⟩ := main_covered Δ (ε / 2) (by positivity)
    obtain ⟨n₀, hn⟩ := eventually_atTop.1 (hN.eventually_ge_atTop N₀)
    refine ⟨n₀, fun n hn' => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h (N n) (hn n hn') (r n) (d n) (hd n) (hc n)) (by linarith)
  have e : (fun n => (numFact (N n) (d n) : ℝ) / Phi (N n) (d n)) = fun n => q n * Real.exp (t n) :=
    funext fun n => ratio_Phi (N n) (d n)
  have b := fun n => uu_sum_bounds (N n) (d := d n) (hd n).pos
  rw [e]
  constructor
  · intro h
    have h1 : Tendsto (fun n => Real.exp (t n)) atTop (𝓝 1) := by
      have h2 := h.div q1 one_ne_zero
      rw [div_one] at h2
      refine h2.congr' ?_
      filter_upwards [q1.eventually_ne one_ne_zero] with n hn
      change q n * Real.exp (t n) / q n = Real.exp (t n)
      rw [mul_div_cancel_left₀ _ hn]
    have h3 : Tendsto t atTop (𝓝 0) := by
      have := h1.log one_ne_zero
      simpa only [Real.log_exp, Real.log_one] using this
    have h4 : Tendsto (fun n => -6 * t n) atTop (𝓝 0) := by simpa using h3.const_mul (-6)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h4
    have := (b n).2
    change t n ≤ _ at this
    linarith
  · intro h
    have h1 : Tendsto t atTop (𝓝 0) := by
      have l : Tendsto (fun n => -((r n : ℝ) / N n / 4)) atTop (𝓝 0) := by simpa using (h.div_const 4).neg
      have u : Tendsto (fun n => -((r n : ℝ) / N n / 6)) atTop (𝓝 0) := by simpa using (h.div_const 6).neg
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le l u (fun n => (b n).1) fun n => (b n).2
    have h2 := q1.mul h1.rexp
    rw [Real.exp_zero, mul_one] at h2
    exact h2

/-- The form of the first version of the article (`BoundedDegree.CorollaryC`) follows. -/
theorem corollaryC_of_main (h : CorollaryCMain) : BoundedDegree.CorollaryC := by
  intro Δ eps heps ε hε
  obtain ⟨N₀, h⟩ := h Δ eps heps ε hε
  refine ⟨N₀, fun N hN r d hd hr L hL _ hsmall _ => h N hN r d hd hr (Or.inl (le_trans (card_le_card ?_) hL))⟩
  intro i hi
  by_contra hiL
  exact absurd (hsmall i hiL) (not_le.2 (mem_filter.1 hi).2)

/-- So does `BoundedDegree.CorollaryCSharp`. -/
theorem corollaryCSharp_of_main (h : CorollaryCMainSharp) : BoundedDegree.CorollaryCSharp := by
  intro Δ N r d hN hd hL
  refine h Δ N r d hN hd fun n => ?_
  obtain ⟨L, hL, _, hsmall⟩ := hL n
  refine Or.inl (le_trans (card_le_card fun i hi => ?_) hL)
  by_contra hiL
  exact absurd (hsmall i hiL) (not_le.2 (mem_filter.1 hi).2)

end MixedDegree
