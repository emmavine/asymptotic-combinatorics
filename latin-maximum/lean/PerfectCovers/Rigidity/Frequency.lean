module

public import PerfectCovers.Rigidity.Weights

@[expose] public section

/-! Histogram identities for a family of three marked subsets of the square. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

abbrev Marks (n : ℕ) := Fin 3 → Finset (Cell n)

def frequency (L : Square n) (b : Coord n → G) (S : Marks n) (h : G) : ℝ :=
  (∑ i, (((S i).filter fun p => defect L b p = h).card:ℝ)) / n

def chooseCells (S : Marks n) (P : Cell n → Prop) : Marks n :=
  fun i => (S i).filter P

theorem frequency_nonneg (L : Square n) (b : Coord n → G) (S : Marks n) (h : G) :
    0 ≤ frequency L b S h := by unfold frequency; positivity

theorem frequency_zero {S : Marks n} (hs : ∀ i, ∀ p ∈ S i, defect L b p ≠ 0) :
    frequency L b S 0 = 0 := by
  have he (i) : (S i).filter (fun p => defect L b p = 0) = ∅ := by
    exact filter_eq_empty_iff.mpr (hs i)
  simp [frequency,he]

theorem frequency_split (L : Square n) (b : Coord n → G) (S : Marks n)
    (P : Cell n → Prop) (h : G) :
    frequency L b (chooseCells S P) h + frequency L b (chooseCells S (fun p => ¬ P p)) h =
      frequency L b S h := by
  unfold frequency chooseCells
  rw [← add_div,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [filter_comm,filter_comm (fun p => ¬ P p),← Nat.cast_add,card_filter_add_card_filter_not]

theorem frequency_sum (L : Square n) (b : Coord n → G) (S : Marks n) (F : G → ℝ) :
    ∑ h, frequency L b S h * F h = (∑ i, ∑ p ∈ S i, F (defect L b p)) / n := by
  simp only [frequency,div_mul_eq_mul_div,← sum_div,sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [← nsmul_eq_mul,← sum_const,sum_filter]
  rw [sum_comm]
  simp

theorem frequency_total (L : Square n) (b : Coord n → G) (S : Marks n) :
    ∑ h, frequency L b S h = (∑ i, ((S i).card:ℝ)) / n := by
  simpa using frequency_sum L b S (fun _ => 1)

theorem frequency_le {S : Marks n} {h : G} {r : ℝ} (hn : 0 < n)
    (hs : ∀ i, (((S i).filter fun p => defect L b p = h).card:ℝ) ≤ r*n) :
    frequency L b S h ≤ 3*r := by
  rw [frequency,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  refine (sum_le_sum (s := univ) (fun i _ => hs i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end

end PerfectCovers.Rigidity
