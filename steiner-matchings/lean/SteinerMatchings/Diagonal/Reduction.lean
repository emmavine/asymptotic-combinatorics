module

public import SteinerMatchings.Diagonal
public import SteinerMatchings.Reading.Conclusion

@[expose] public section

/-! A finite uniform estimate suffices for the diagonal asymptotic. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

/-- No lower bound on the amplitudes is needed. -/
structure Control (v : Vec (Fin n)) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  centered : Laws.linear v = 0
  upper : ∀ i, amplitude v i ≤ 2
  total : (∑ i, Words.defect (Directions.scaled v i)) ≤ K

/-- Here the index set consists of the coordinates still available. -/
def readOn (S : Finset (Fin n)) (G : Vec (Fin n) → ℂ) : ℂ :=
  Localization.bracket S.card G (Laws.test Sᶜ)

def fourth (v : Vec (Fin n)) : ℝ := (∑ i, amplitude v i ^ 4) / n

def correction (v : Vec (Fin n)) (i : Fin n) : ℂ :=
  conj (Directions.scaled v i) * ((2 * (amplitude v i ^ 2 - 1) - (fourth v - 1) : ℝ) : ℂ)

def tilted (v z : Vec (Fin n)) : ℂ := herm v z + Reading.linearForm (correction v) z

def mixed (v : Vec (Fin n)) (S : Finset (Fin n)) (k : ℕ) : ℂ :=
  readOn S (fun z => tilted v z ^ k * Laws.linear z ^ 2 * herm v z ^ (S.card - (k+2)))

def product (v : Vec (Fin n)) (S : Finset (Fin n)) : ℂ :=
  ∏ x ∈ S, conj (Directions.scaled v x)

def squareSum (v : Vec (Fin n)) (S : Finset (Fin n)) : ℂ :=
  ∑ x ∈ S, Directions.phase v x ^ 2

def target (v : Vec (Fin n)) (S : Finset (Fin n)) : ℂ :=
  product v S * (squareSum v univ / (n:ℂ))

def losses (J : ℕ) (K : ℝ) : ℝ :=
  ((K+J)^2 + J) * Real.exp K +
    K * ((K+J+1) * Real.exp K + (2*K+J+1) * Real.exp K)

def bound (J : ℕ) (K : ℝ) : ℕ → ℝ
  | 0 => 4 * (losses J K + (2*J+1) * Real.exp K)
  | k+1 => bound J K k + 2 * (14*K) * (bound J K k + Real.exp K)

def Transform : Prop :=
  ∀ {n j : ℕ}, 2*j+2 ≤ n → ∀ v : Vec (Fin n), moment j v = mixed v univ j

def Uniform : Prop :=
  ∀ (J : ℕ) {n : ℕ}, 2*J+2 ≤ n → ∀ {v : Vec (Fin n)} {K : ℝ}, Control v K →
    ∀ (k : ℕ) (S : Finset (Fin n)), Sᶜ.card + k ≤ J →
      (n:ℝ) * ‖(n:ℂ) * mixed v S k + target v S‖ ≤ bound J K k

theorem asymptotic_of (ht : Transform) (hu : Uniform) : Asymptotic := by
  intro j K hK e he
  obtain ⟨N, hN⟩ := exists_nat_gt (bound j K j / e)
  refine ⟨max (2*j+2) N, le_max_left _ _, ?_⟩
  intro n hn v _hv h0 ha hb
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : Control v K := ⟨hK, h0, ha, hb⟩
  rw [ht hn₁]
  apply le_of_mul_le_mul_left _ hn'
  exact (hu j hn₁ hc j univ (by simp)).trans
    ((div_le_iff₀ he).mp (hN.le.trans (by exact_mod_cast hn₂)))

end

end SteinerMatchings.Diagonal
