module

public import DesignCount.MainResult
public import DesignCount.CorrectionSize

@[expose] public section

/-!
# Triple systems

The explicit formula for triple systems follows from the main theorem and from the values of the first
two corrections (`triple_of_corrections`). These two values are stated here as `FirstCorrection` and
`SecondCorrection`, and proved in `DesignCount.Wick.Values`.
-/

namespace DesignCount

open Filter Topology

noncomputable section

/-- The first correction for triples. -/
def FirstCorrection : Prop := ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ, 0 < lam → lam < topIndex 2 3 n →
  |correction 2 3 n lam 1 - (-(3 * ((n : ℝ) + 1) / 8) -
    (1 - 4 * variance 2 3 n lam) * (n + 3) / (24 * variance 2 3 n lam))| ≤
      C / (n * variance 2 3 n lam)

/-- The second correction for triples. -/
def SecondCorrection : Prop := ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ, 0 < lam →
  lam < topIndex 2 3 n →
  |correction 2 3 n lam 2 - (1 / (12 * variance 2 3 n lam) - 2 / 3)| ≤
      C / (n * variance 2 3 n lam ^ 2)

theorem topIndex_triples {n : ℕ} (hn : 2 ≤ n) : (topIndex 2 3 n : ℝ) = n - 2 := by
  rw [topIndex]; simp [Nat.cast_sub hn]

/-- The main factor for triples. -/
theorem tripleMain_eq {n lam : ℕ} (hn : 6 ≤ n) (h₀ : 0 < lam) (h₁ : lam < topIndex 2 3 n) :
    tripleMain n lam = gaussFactor 2 3 n lam * Real.exp (-(((5 + 1 / variance 2 3 n lam) * n + 13 +
      1 / variance 2 3 n lam) / 24)) := by
  have hv := variance_pos h₀ h₁
  have hd := topIndex_triples (n := n) (by omega)
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (lam : ℝ) / (n - 2) = density 2 3 n lam := by rw [density, hd]
  have hv' : (lam : ℝ) / (n - 2) * (1 - lam / (n - 2)) = variance 2 3 n lam := by rw [hp, variance]
  have hN : n ≤ n.choose 2 := by
    have h₂ := Nat.choose_two_right n
    have h₃ : n * 2 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  set v := variance 2 3 n lam with hvdef
  set N := n.choose 2 with hNdef
  have m₀ : mult n 0 = 1 := by simp [mult]
  have m₁ : mult n 1 = n - 1 := by simp [mult]
  have m₂ : mult n 2 = N - n := by simp [mult, hNdef]
  have c₀ : ((n - 2 - 0).choose (3 - 2) : ℝ) = n - 2 := by
    simp [Nat.cast_sub (show 2 ≤ n by omega)]
  have c₁ : ((n - 2 - 1).choose (3 - 2) : ℝ) = n - 3 := by
    have : n - 2 - 1 = n - 3 := by omega
    rw [this]; simp [Nat.cast_sub (show 3 ≤ n by omega)]
  have c₂ : ((n - 2 - 2).choose (3 - 2) : ℝ) = n - 4 := by
    have : n - 2 - 2 = n - 4 := by omega
    rw [this]; simp [Nat.cast_sub (show 4 ≤ n by omega)]
  have x₀ : (0 : ℝ) < n - 2 := by linarith
  have x₁ : (0 : ℝ) < n - 3 := by linarith
  have x₂ : (0 : ℝ) < n - 4 := by linarith
  set X : ℝ := (3 / (n - 2)) * (2 / (n - 3)) ^ (n - 1) * (1 / (n - 4)) ^ (N - n) with hX
  have hX0 : 0 < X := by positivity
  have hprod : ∏ i ∈ Finset.range (2 + 1),
      (((3 - i).choose (2 - i) : ℝ) / ((n - 2 - i).choose (3 - 2) : ℝ)) ^ ((mult n i : ℝ) / 2) =
      Real.sqrt X := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, c₀, c₁, c₂, m₀, m₁, m₂,
      Real.sqrt_eq_rpow, hX, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 / ((n : ℝ) - 3)),
      ← Real.rpow_natCast (1 / ((n : ℝ) - 4)), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    norm_num [Nat.choose]
    ring_nf
  have hsq : 3 * (2 : ℝ) ^ (n - 1) / Real.sqrt (3 * ((n : ℝ) - 2) * (2 * ((n : ℝ) - 3)) ^ (n - 1) *
      ((n : ℝ) - 4) ^ (N - n)) = Real.sqrt X := by
    have hD : 0 < 3 * ((n : ℝ) - 2) * (2 * ((n : ℝ) - 3)) ^ (n - 1) * ((n : ℝ) - 4) ^ (N - n) := by
      positivity
    rw [div_eq_iff (Real.sqrt_pos.mpr hD).ne', ← Real.sqrt_mul hX0.le]
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), hX, div_pow, div_pow, one_pow,
      mul_pow]
    field_simp
  rw [gaussFactor, hprod, ← hsq, tripleMain]
  have hdd : density 2 3 n lam * (1 - density 2 3 n lam) = v := rfl
  have hes : ∀ A B : ℝ, Real.exp (A - B) = Real.exp A * Real.exp (-B) := fun A B => by
    rw [sub_eq_add_neg, Real.exp_add]
  simp only [hp, hdd]
  rw [hes, neg_div, Real.rpow_neg (by positivity), ← hvdef]
  ring

/-- **The formula for triples, from the values of two corrections.** -/
theorem triple_of_corrections (h₁ : FirstCorrection) (h₂ : SecondCorrection) : TripleTheorem := by
  obtain ⟨A₁, N₁, H₁⟩ := h₁
  obtain ⟨A₂, N₂, H₂⟩ := h₂
  intro ε hε
  set η := min ε (1 / 6) with hη
  have hη0 : 0 < η := lt_min hε (by norm_num)
  have hη1 : η ≤ 1 / 6 := min_le_right _ _
  set α : ℝ := 2 / 3 + η with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by linarith
  obtain ⟨C₀, N₀, H₀⟩ := main_result 2 3 (by norm_num) (by norm_num) α hα0 hα1 1 one_pos 5 (by
    rw [div_lt_iff₀ hα0]; push_cast; linarith)
  obtain ⟨B₃, N₃, H₃⟩ := correction_size 2 3 (by norm_num) (by norm_num) α hα0 hα1 3 (by norm_num)
  obtain ⟨B₄, N₄, H₄⟩ := correction_size 2 3 (by norm_num) (by norm_num) α hα0 hα1 4 (by norm_num)
  obtain ⟨B₅, N₅, H₅⟩ := correction_size 2 3 (by norm_num) (by norm_num) α hα0 hα1 5 (by norm_num)
  set D : ℝ := 2 * |A₁| + 4 * |A₂| + |B₃| + |B₄| + |B₅| with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨N₆, H₆⟩ := eventually_atTop.mp
    ((power_tendsto (show 0 < 3 * η by positivity)).eventually_ge_atTop (D + 1))
  refine ⟨3 * |C₀| + 2 * D, N₀ + N₁ + N₂ + N₃ + N₄ + N₅ + N₆ + 6,
    fun n hn lam hdiv2 hdiv3 hl₀ hl₁ => ?_⟩
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hd := topIndex_triples (n := n) (by omega)
  have hpow : (n : ℝ) ^ α ≤ (n : ℝ) ^ (2 / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hα]; linarith [min_le_left ε (1 / 6)])
  have r₀ : (n : ℝ) ^ α ≤ lam := hpow.trans hl₀
  have r₁ : (n : ℝ) ^ α ≤ (topIndex 2 3 n : ℝ) - lam := by rw [hd]; exact hpow.trans hl₁
  obtain ⟨hl, hl'⟩ := index_range (by omega) r₀ r₁
  have hdiv : Divisible 2 3 n lam := (divisible_triples n lam).mpr ⟨hdiv3, hdiv2⟩
  have key := H₀ n (by omega) lam hdiv r₀ r₁
  have b₃ := H₃ n (by omega) lam r₀ r₁
  have b₄ := H₄ n (by omega) lam r₀ r₁
  have b₅ := H₅ n (by omega) lam r₀ r₁
  have a₁ := H₁ n (by omega) lam hl hl'
  have a₂ := H₂ n (by omega) lam hl hl'
  have hbig := H₆ n (by omega)
  rw [hd] at b₃ b₄ b₅
  set μ : ℝ := min (lam : ℝ) ((n : ℝ) - 2 - lam) with hμ
  have hμα : (n : ℝ) ^ α ≤ μ := le_min r₀ (by rwa [hd] at r₁)
  have hμ1 : 1 ≤ μ := (Real.one_le_rpow hn1 hα0.le).trans hμα
  have hμ0 : 0 < μ := by linarith
  have hμn : μ ≤ n := by
    have e₁ := min_le_left (lam : ℝ) ((n : ℝ) - 2 - lam)
    have e₂ := min_le_right (lam : ℝ) ((n : ℝ) - 2 - lam)
    linarith
  set v := variance 2 3 n lam with hv
  have hv0 : 0 < v := variance_pos hl hl'
  have hvμ : μ / 2 ≤ v * n := by
    have h := variance_lower (t := 2) (q := 3) (m := μ) hl hl' (min_le_left _ _)
      (by rw [hd]; exact min_le_right _ _)
    rw [hd] at h
    have : v * ((n : ℝ) - 2) ≤ v * n := by gcongr; linarith
    linarith
  -- all errors are at most a multiple of `W`
  set W : ℝ := (n : ℝ) ^ 2 / μ ^ 3 with hW
  have hW0 : 0 < W := by positivity
  have hN : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := choose_le_pow_real n 2
  have hNW : ∀ i, 3 ≤ i → (n.choose 2 : ℝ) / μ ^ i ≤ W := by
    intro i hi
    rw [hW]
    have : μ ^ 3 ≤ μ ^ i := pow_le_pow_right₀ hμ1 hi
    gcongr
  have w₁ : 1 / (n * v) ≤ 2 * W := by
    have h : 1 / (n * v) ≤ 2 / μ := by
      rw [div_le_div_iff₀ (by positivity) hμ0]; linarith
    have h' : 1 / μ ≤ W := by
      rw [hW, div_le_div_iff₀ hμ0 (by positivity)]
      calc 1 * μ ^ 3 = μ ^ 2 * μ := by ring
        _ ≤ (n : ℝ) ^ 2 * μ := by gcongr
    calc _ ≤ 2 / μ := h
      _ = 2 * (1 / μ) := by ring
      _ ≤ _ := by gcongr
  have w₂ : 1 / (n * v ^ 2) ≤ 4 * W := by
    rw [hW, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h : μ ^ 2 ≤ 4 * (v * n) ^ 2 := by nlinarith
    calc 1 * μ ^ 3 = μ ^ 2 * μ := by ring
      _ ≤ 4 * (v * n) ^ 2 * n := by gcongr
      _ = _ := by ring
  have w₃ : (n : ℝ) ^ (-(1 : ℝ)) ≤ W := by
    rw [Real.rpow_neg_one, ← one_div, hW, div_le_div_iff₀ hn0 (by positivity)]
    calc 1 * μ ^ 3 ≤ (n : ℝ) ^ 3 := by rw [one_mul]; gcongr
      _ = _ := by ring
  have hDW : D * W ≤ 1 := by
    have h : (D + 1) * (n : ℝ) ^ 2 ≤ μ ^ 3 := by
      calc (D + 1) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 * η) * (n : ℝ) ^ 2 := by gcongr
        _ = ((n : ℝ) ^ α) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hn0,
              ← Real.rpow_mul hn0.le]
            congr 1; rw [hα]; push_cast; ring
        _ ≤ _ := by gcongr
    rw [hW, mul_div_assoc', div_le_one (by positivity)]
    have : 0 ≤ (n : ℝ) ^ 2 := by positivity
    linarith
  -- the sum of the corrections
  set Γ := ∑ j ∈ Finset.Icc 1 5, correction 2 3 n lam j with hΓ
  set E : ℝ := -(((5 + 1 / v) * n + 13 + 1 / v) / 24) with hE
  have hsum : |Γ - E| ≤ D * W := by
    have e₁ : Γ = correction 2 3 n lam 1 + correction 2 3 n lam 2 + correction 2 3 n lam 3 +
        correction 2 3 n lam 4 + correction 2 3 n lam 5 := by
      rw [hΓ, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
      simp; ring
    have e₂ : E = (-(3 * ((n : ℝ) + 1) / 8) - (1 - 4 * v) * (n + 3) / (24 * v)) +
        (1 / (12 * v) - 2 / 3) := by rw [hE]; field_simp; ring
    have c₁ : |correction 2 3 n lam 1 - (-(3 * ((n : ℝ) + 1) / 8) -
        (1 - 4 * v) * (n + 3) / (24 * v))| ≤ |A₁| * (2 * W) := by
      refine a₁.trans ?_
      calc A₁ / (n * v) ≤ |A₁| / (n * v) := by gcongr; exact le_abs_self _
        _ = |A₁| * (1 / (n * v)) := by ring
        _ ≤ _ := by gcongr
    have c₂ : |correction 2 3 n lam 2 - (1 / (12 * v) - 2 / 3)| ≤ |A₂| * (4 * W) := by
      refine a₂.trans ?_
      calc A₂ / (n * v ^ 2) ≤ |A₂| / (n * v ^ 2) := by gcongr; exact le_abs_self _
        _ = |A₂| * (1 / (n * v ^ 2)) := by ring
        _ ≤ _ := by gcongr
    have c : ∀ (B : ℝ) (i : ℕ), 3 ≤ i → |correction 2 3 n lam i| ≤ B * n.choose 2 / μ ^ i →
        |correction 2 3 n lam i| ≤ |B| * W := by
      intro B i hi h
      refine h.trans ?_
      calc B * n.choose 2 / μ ^ i ≤ |B| * n.choose 2 / μ ^ i := by gcongr; exact le_abs_self _
        _ = |B| * (n.choose 2 / μ ^ i) := by ring
        _ ≤ _ := by gcongr; exact hNW i hi
    have c₃ := c B₃ 3 le_rfl b₃
    have c₄ := c B₄ 4 (by norm_num) b₄
    have c₅ := c B₅ 5 (by norm_num) b₅
    rw [e₁, e₂, hD, abs_le]
    rw [abs_le] at c₁ c₂ c₃ c₄ c₅
    constructor <;> linarith [c₁.1, c₁.2, c₂.1, c₂.2, c₃.1, c₃.2, c₄.1, c₄.2, c₅.1, c₅.2]
  rw [tripleMain_eq (by omega) hl hl', ← hE]
  have hG : 0 < gaussFactor 2 3 n lam := by
    have hX : ∀ i ∈ Finset.range (2 + 1), (0 : ℝ) < (((3 - i).choose (2 - i) : ℝ) /
        ((n - 2 - i).choose (3 - 2) : ℝ)) ^ ((mult n i : ℝ) / 2) := fun i hi => by
      have := Finset.mem_range.mp hi
      have h₁ : 0 < (3 - i).choose (2 - i) := Nat.choose_pos (by omega)
      have h₂ : 0 < (n - 2 - i).choose (3 - 2) := Nat.choose_pos (by omega)
      have h₁' : (0 : ℝ) < ((3 - i).choose (2 - i) : ℕ) := by exact_mod_cast h₁
      have h₂' : (0 : ℝ) < ((n - 2 - i).choose (3 - 2) : ℕ) := by exact_mod_cast h₂
      positivity
    unfold gaussFactor
    have := Finset.prod_pos hX
    positivity
  have hexp := Real.abs_exp_sub_one_le (hsum.trans hDW)
  set R := (count 2 3 n lam : ℝ) / (gaussFactor 2 3 n lam * Real.exp Γ) with hR
  have e₃ : (count 2 3 n lam : ℝ) / (gaussFactor 2 3 n lam * Real.exp E) = R * Real.exp (Γ - E) := by
    rw [hR, Real.exp_sub]; field_simp
  rw [e₃]
  have k₁ : |R - 1| ≤ |C₀| * W := by
    refine key.trans ?_
    calc C₀ * (n : ℝ) ^ (-(1 : ℝ)) ≤ |C₀| * (n : ℝ) ^ (-(1 : ℝ)) := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  have k₂ : Real.exp (Γ - E) ≤ 3 := by
    have := (abs_le.mp (hsum.trans hDW)).2
    exact (Real.exp_le_exp.mpr this).trans (by linarith [Real.exp_one_lt_d9])
  have e₄ : R * Real.exp (Γ - E) - 1 = (R - 1) * Real.exp (Γ - E) + (Real.exp (Γ - E) - 1) := by ring
  rw [e₄]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have e₅ : (3 * |C₀| + 2 * D) * (n : ℝ) ^ 2 / μ ^ 3 = |C₀| * W * 3 + 2 * (D * W) := by rw [hW]; ring
  rw [e₅]
  refine add_le_add ?_ (hexp.trans (by gcongr))
  exact mul_le_mul k₁ k₂ (Real.exp_pos _).le (by positivity)

end

end DesignCount
