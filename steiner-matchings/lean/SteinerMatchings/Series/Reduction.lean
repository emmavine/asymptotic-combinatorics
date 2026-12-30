module

public import SteinerMatchings.Series

@[expose] public section

/-! Splitting any partial sum into a finite head and a uniformly small tail. -/

namespace SteinerMatchings.Series

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Directions Rows
open Real

variable {d n r k j : ℕ} {B e K δ : ℝ} {S : Finset ℕ}
variable {w : Laws.Table (r+2) n} {v : Vec (Fin n)}

/-- A finite exceptional set for the summable envelope, with a damped bound on it. -/
structure Cutoff (d : ℕ) (B e : ℝ) (S : Finset ℕ) (K δ : ℝ) : Prop where
  nonneg : 0 ≤ K
  positive : 0 < δ
  tail : ∀ T : Finset ℕ, Disjoint T S → (∑ j ∈ T, major d B j) ≤ e/2
  small : S.card * δ ≤ e/2
  large : ∀ z : ℝ, K < z → (∑ j ∈ S, major d B j) * exp (-z/(8*d)) ≤ e/2

def Selection : Prop :=
  ∀ (d : ℕ) (B e : ℝ), 4 ≤ d → 0 < B → 0 < e →
    ∃ (S : Finset ℕ) (K δ : ℝ), Cutoff d B e S K δ

theorem major_nonneg (d : ℕ) (hB : 0 < B) (j : ℕ) : 0 ≤ major d B j := by
  unfold major
  positivity

theorem Cutoff.sum_tail (h : Cutoff d B e S K δ) (hB : 0 < B) (x : ℕ → ℂ) (z : ℝ) (hz : 0 ≤ z)
    (hx : ∀ j ≤ k, ‖x j‖ ≤ major d B j * exp (-z/(8*d))) :
    ∑ j ∈ range (k+1) \ S, ‖x j‖ ≤ e/2 := by
  apply le_trans _ (h.tail (range (k+1) \ S) (by
    exact disjoint_left.mpr fun _ hj hs => (mem_sdiff.mp hj).2 hs))
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp (mem_sdiff.mp hj).1
  apply (hx j (by omega)).trans
  exact mul_le_of_le_one_right (major_nonneg _ hB _)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

theorem Cutoff.sum_head (h : Cutoff d B e S K δ) (hB : 0 < B) (x : ℕ → ℂ) (z : ℝ)
    (hx : ∀ j ≤ k, ‖x j‖ ≤ major d B j * exp (-z/(8*d)))
    (hs : z ≤ K → ∀ j ≤ k, j ≤ S.sup id → ‖x j‖ ≤ δ) :
    ∑ j ∈ range (k+1) ∩ S, ‖x j‖ ≤ e/2 := by
  by_cases hz : z ≤ K
  · have hh (j : ℕ) (hj : j ∈ range (k+1) ∩ S) : ‖x j‖ ≤ δ := by
      obtain ⟨hj, hj'⟩ := mem_inter.mp hj
      rw [mem_range] at hj
      exact hs hz j (by omega) (le_sup (f := id) hj')
    apply (sum_le_sum hh).trans
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card inter_subset_right)) h.positive.le).trans h.small
  · apply le_trans _ (h.large z (lt_of_not_ge hz))
    rw [sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (s := range (k+1) ∩ S) (f := fun i => major d B i * exp (-z/(8*d))) inter_subset_right
      (fun j _ _ => mul_nonneg (major_nonneg _ hB _) (exp_pos _).le))
    exact sum_le_sum fun j hj => hx j (Nat.le_of_lt_succ (mem_range.mp (mem_inter.mp hj).1))

theorem convergence_of (hc : Selection) : Convergence := by
  intro d B e hd hB he
  obtain ⟨S,K,δ,h⟩ := hc d B e hd hB he
  refine ⟨S.sup id,K,δ,h.nonneg,h.positive,?_⟩
  intro k x z hz hx hs
  apply (norm_sum_le _ _).trans
  rw [← sum_inter_add_sum_sdiff (range (k+1)) S]
  exact (add_le_add (h.sum_head hB x z hx hs) (h.sum_tail hB x z hz hx)).trans_eq (by ring)

end

end SteinerMatchings.Series
