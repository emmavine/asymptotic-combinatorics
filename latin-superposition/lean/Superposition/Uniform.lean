module

public import Superposition.Theorem

/-!
# The normal law uniformly in `t`, and Theorem A in one statement

`theoremNormal` gives the convergence of the distribution function at every point, uniformly in the two squares. The limit
being continuous, the convergence is uniform on the real line. `theoremA` gathers the exact mean, the variance with the
error `O(n)` and this uniform normal law.
-/

@[expose] public section

namespace Superposition

open Finset Equiv ProbabilityTheory Filter Topology

variable {n : ℕ}

/-- **The normal law, uniformly also in `t`**. -/
def NormalUniform : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J K : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare J →
    LatinSeq.IsLatinSquare K → ∀ t : ℝ, |cdfR J K t - (gaussianReal 0 1).real (Set.Iic t)| ≤ ε

/-- **Theorem A**: the exact mean, the variance with the error `O(n)` and the uniform normal law. -/
def TheoremA : Prop := TheoremMean ∧ VarianceRate ∧ NormalUniform

theorem average_one (c : ℝ) : average (fun _ _ : Perm (Fin n) => c) = c := by
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  unfold average
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem cdfR_mono (J K : Fin n → Perm (Fin n)) {s t : ℝ} (h : s ≤ t) : cdfR J K s ≤ cdfR J K t := by
  classical
  unfold cdfR average
  gcongr with U _ V _
  beta_reduce
  split_ifs with a b
  · exact le_rfl
  · exact absurd (a.trans h) b
  · exact zero_le_one
  · exact le_rfl

theorem cdfR_mem (J K : Fin n → Perm (Fin n)) (t : ℝ) : 0 ≤ cdfR J K t ∧ cdfR J K t ≤ 1 := by
  classical
  constructor
  · unfold cdfR average
    refine div_nonneg (sum_nonneg fun U _ => sum_nonneg fun V _ => ?_) (by positivity)
    beta_reduce; split_ifs <;> norm_num
  · rw [← average_one (n := n) 1]
    unfold cdfR average
    gcongr with U _ V _
    beta_reduce; split_ifs <;> norm_num

/-- The distribution function of the standard normal law. -/
noncomputable def Phi (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic t)

theorem Phi_eq : Phi = cdf (gaussianReal 0 1) := by funext t; rw [cdf_eq_real]; rfl

theorem Phi_bot : Tendsto Phi atBot (𝓝 0) := by rw [Phi_eq]; exact tendsto_cdf_atBot _
theorem Phi_top : Tendsto Phi atTop (𝓝 1) := by rw [Phi_eq]; exact tendsto_cdf_atTop _

theorem Phi_cont : Continuous Phi := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Phi_eq, continuous_iff_continuousAt]
  intro x
  refine (monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim.2 ?_
  rw [StieltjesFunction.rightLim_eq]
  have h : (cdf (gaussianReal 0 1)).measure {x} = 0 := by rw [measure_cdf]; exact MeasureTheory.measure_singleton x
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h
  exact le_antisymm ((monotone_cdf _).leftLim_le le_rfl) (by linarith)

/-- The convergence is uniform on the real line. -/
theorem normal_uniform : NormalUniform := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have m0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm' : 1 / (m : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ m0]; rw [div_lt_iff₀ hε] at hm; linarith
  have mono : Monotone Phi := by rw [Phi_eq]; exact monotone_cdf _
  have grid : ∀ i : ℕ, ∃ x : ℝ, 0 < i → i < m → Phi x = i / m := by
    intro i
    by_cases h : 0 < i ∧ i < m
    · have a : (0 : ℝ) < i / m := div_pos (by exact_mod_cast h.1) m0
      have b : (i : ℝ) / m < 1 := (div_lt_one m0).2 (by exact_mod_cast h.2)
      obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge Phi_cont
        (Phi_bot.eventually (Iic_mem_nhds a)).exists
        (Phi_top.eventually (Ici_mem_nhds b)).exists
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun p q => absurd ⟨p, q⟩ h⟩
  choose x hx using grid
  choose N hN using fun i : ℕ => theoremNormal (x i) (ε / 2) (by positivity)
  refine ⟨(range m).sup N, fun n hn J K hJ hK t => ?_⟩
  have near : ∀ i, 0 < i → i < m → |cdfR J K (x i) - i / m| ≤ ε / 2 := fun i p q => by
    have h := hN i n ((le_sup (mem_range.2 q)).trans hn) J K hJ hK
    change |cdfR J K (x i) - Phi (x i)| ≤ _ at h
    rwa [hx i p q] at h
  change |cdfR J K t - Phi t| ≤ ε
  have P0 : 0 ≤ Phi t := MeasureTheory.measureReal_nonneg
  have P1 : Phi t ≤ 1 := MeasureTheory.measureReal_le_one
  obtain ⟨F0, F1⟩ := cdfR_mem J K t
  -- `i = ⌈m Φ(t)⌉ - 1` and `j = ⌊m Φ(t)⌋ + 1`
  have lower : Phi t - ε ≤ cdfR J K t := by
    rcases Nat.lt_or_ge ⌈(m : ℝ) * Phi t⌉₊ 2 with c | c
    · have : (m : ℝ) * Phi t ≤ 1 := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(m : ℝ) * Phi t⌉₊ ≤ 1))
      have : Phi t ≤ 1 / m := by rw [le_div_iff₀ m0]; linarith
      linarith
    · obtain ⟨i, hi⟩ : ∃ i, ⌈(m : ℝ) * Phi t⌉₊ = i + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      have up : (m : ℝ) * Phi t ≤ i + 1 := by have := Nat.le_ceil ((m : ℝ) * Phi t); rw [hi] at this; exact_mod_cast this
      have lo : (i : ℝ) < m * Phi t := Nat.lt_ceil.1 (by omega)
      have im : i < m := by
        have : (i : ℝ) < m := lo.trans_le (by nlinarith)
        exact_mod_cast this
      have q := near i (by omega) im
      have xt : x i ≤ t := by
        by_contra h
        have := mono (not_le.1 h).le
        rw [hx i (by omega) im, le_div_iff₀ m0] at this
        linarith
      have := cdfR_mono J K xt
      have r : Phi t ≤ i / m + 1 / m := by rw [← add_div, le_div_iff₀ m0]; linarith
      have := (abs_le.1 q).1
      linarith
  have upper : cdfR J K t ≤ Phi t + ε := by
    set j := ⌊(m : ℝ) * Phi t⌋₊ + 1 with hj
    have lo : (m : ℝ) * Phi t < j := by rw [hj]; push_cast; exact Nat.lt_floor_add_one _
    have up : (j : ℝ) ≤ m * Phi t + 1 := by rw [hj]; push_cast; linarith [Nat.floor_le (mul_nonneg m0.le P0)]
    have r : (j : ℝ) / m ≤ Phi t + 1 / m := by rw [div_le_iff₀ m0]; field_simp; linarith
    rcases Nat.lt_or_ge j m with c | c
    · have q := near j (by omega) c
      have xt : t ≤ x j := by
        by_contra h
        have := mono (not_le.1 h).le
        rw [hx j (by omega) c, div_le_iff₀ m0] at this
        linarith
      have := cdfR_mono J K xt
      have := (abs_le.1 q).2
      linarith
    · have : 1 ≤ (j : ℝ) / m := by rw [le_div_iff₀ m0]; rw [one_mul]; exact_mod_cast c
      linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Theorem A.** -/
theorem theoremA : TheoremA := ⟨theoremMean, varianceRate, normal_uniform⟩

end Superposition
