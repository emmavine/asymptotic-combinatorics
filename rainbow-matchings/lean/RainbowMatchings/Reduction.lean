module

public import RainbowMatchings.Coefficients

@[expose] public section

/-! A common truncation and the two independent accuracy levels. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- The two factors remove the odd vertex positions and the colour positions. -/
def D (n j : ℕ) : ℝ :=
  ∏ i ∈ range j, ((1 - (2*(i:ℝ)+1)/n)⁻¹ * (1 - (i:ℝ)/((n:ℝ)-1))⁻¹)

def window {n : ℕ} (s : Fin n) (χ : Coloring n) (d : ℕ) : ℝ :=
  ∑ j ∈ range (n / d + 1), D n j * b s χ j

def GlobalEstimate : Prop :=
  ∀ d : ℕ, 16 ≤ d → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m →
    ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      |ratio s χ m - window s χ d| ≤ 1 / (n:ℝ)^2

def target {n : ℕ} (refined : Bool) (χ : Coloring n) : ℝ :=
  Real.exp (-1/4) * (1 + if refined then (-1/3 + gamma χ) / n else 0)

def WindowEstimate (refined : Bool) : Prop :=
  ∃ d : ℕ, 16 ≤ d ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (s : Fin n) (χ : Coloring n), Factorization s χ →
      |window s χ d - target refined χ| ≤ C / (n:ℝ)^(if refined then 2 else 1 : ℕ)

def Assembly : Prop :=
  ∀ refined, LocalEstimate refined → WindowEstimate refined

theorem leading_of_estimates (hg : GlobalEstimate) (hw : WindowEstimate false) : Leading := by
  obtain ⟨d,hd,C,hC,N,hN⟩ := hw
  obtain ⟨M,hM⟩ := hg d hd
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt ((C+1)/ε)
  refine ⟨max (max N M) (max 1 K), ?_⟩
  intro n hn m hm s χ hχ
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have ht := hN n (by omega) s χ hχ
  simp only [Bool.false_eq_true, if_false, pow_one, target,add_zero,mul_one] at ht
  have hk : (C+1)/ε < (n:ℝ) :=
    hK.trans_le (Nat.cast_le.mpr (by omega))
  apply (abs_sub_le _ (window s χ d) _).trans
  refine (add_le_add (hM n (by omega) m hm s χ hχ) ht).trans ?_
  calc
    _ ≤ 1/(n:ℝ) + C/n := by
      gcongr
      nlinarith
    _ = (C+1)/n := by ring
    _ ≤ ε := (div_le_iff₀ hn0).mpr (by nlinarith [(div_lt_iff₀ he).mp hk])

theorem corrected_of_estimates (hg : GlobalEstimate) (hw : WindowEstimate true) : Corrected := by
  obtain ⟨d,hd,C,hC,N,hN⟩ := hw
  obtain ⟨M,hM⟩ := hg d hd
  refine ⟨1+C, by linarith, max N M, ?_⟩
  intro n hn m hm s χ hχ
  rw [add_div 1 C]
  exact (abs_sub_le _ (window s χ d) _).trans
    (add_le_add (hM n (by omega) m hm s χ hχ) (hN n (by omega) s χ hχ))

theorem both (hg : GlobalEstimate) (ha : Assembly)
    (h₀ : LocalEstimate false) (h₁ : LocalEstimate true) : Leading ∧ Corrected :=
  ⟨leading_of_estimates hg (ha false h₀), corrected_of_estimates hg (ha true h₁)⟩

end

end RainbowMatchings
