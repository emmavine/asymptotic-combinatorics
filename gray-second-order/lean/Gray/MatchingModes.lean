module

public import Gray.MatchingConcavity

/-!
# The activity at which a given matching size is the most likely
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

structure InitialCoeffs (A : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ A i
  down : ∀ {i j}, 0 < A j → i ≤ j → 0 < A i
  concave : ConcaveCoeffs A

variable {A : ℕ → ℝ} {i j k : ℕ}

lemma InitialCoeffs.cross (h : InitialCoeffs A) (hle : i ≤ j) :
    A i * A (j+1) ≤ A (i+1) * A j := by
  induction j, hle using Nat.le_induction with
  | base => exact (mul_comm _ _).le
  | succ j _ ih =>
    by_cases hp : 0 < A (j+1)
    · apply (mul_le_mul_iff_left₀ hp).mp
      calc
        _ = (A i * A (j+1)) * A (j+2) := by ring
        _ ≤ (A (i+1) * A j) * A (j+2) := mul_le_mul_of_nonneg_right ih (h.nonneg _)
        _ = A (i+1) * (A j * A (j+2)) := mul_assoc _ _ _
        _ ≤ A (i+1) * A (j+1)^2 := mul_le_mul_of_nonneg_left (h.concave j) (h.nonneg _)
        _ = _ := by rw [sq,mul_assoc]
    · have h0 : A (j+2) = 0 := (le_of_not_gt fun h' => hp (h.down h' (by omega))).antisymm
        (h.nonneg _)
      rw [h0,mul_zero]
      exact mul_nonneg (h.nonneg _) (h.nonneg _)

def Mode (A : ℕ → ℝ) (t : ℝ) (k : ℕ) := ∀ j, A j * t^j ≤ A k * t^k

theorem InitialCoeffs.mode (h : InitialCoeffs A) (hp : 0 < A (k+1)) :
    ∃ t : ℝ, 0 < t ∧ Mode A t (k+1) := by
  let t := A k / A (k+1)
  have ht : 0 < t := div_pos (h.down hp (Nat.le_succ _)) hp
  have up : MonotoneOn (fun i : ℕ => A i * t^i) (Set.Iic (k+1)) := by
    intro i _ j hj hij
    change j ≤ k+1 at hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      apply (ih (by omega)).trans
      have hh : A j ≤ A (j+1) * t := by
        unfold t
        rw [← mul_div_assoc,le_div_iff₀ hp]
        exact h.cross (by omega)
      simpa only [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_right hh (pow_nonneg ht.le j)
  refine ⟨t,ht,fun j => ?_⟩
  rcases le_total j (k+1) with hj | hj
  · exact up hj (Set.mem_Iic.mpr le_rfl) hj
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply le_trans _ ih
    have hh : A (j+1) * t ≤ A j := by
      unfold t
      rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm,mul_comm (A j)]
      exact h.cross (by omega)
    simpa only [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_right hh (pow_nonneg ht.le j)

def weightSum (A : ℕ → ℝ) (m : ℕ) (t : ℝ) := ∑ j ∈ range (m+1), A j * t^j

theorem Mode.bound {t : ℝ} (h : Mode A t k) (m : ℕ) :
    weightSum A m t ≤ (m+1 : ℝ) * (A k * t^k) := by
  unfold weightSum
  simpa only [card_range,nsmul_eq_mul,Nat.cast_succ] using
    sum_le_card_nsmul (range (m+1)) (fun j => A j * t^j) _ (fun j _ => h j)

lemma term_le_weightSum (h : ∀ i, 0 ≤ A i) {t : ℝ} (ht : 0 ≤ t) (hk : k ≤ j) :
    A k * t^k ≤ weightSum A j t :=
  single_le_sum (f := fun i => A i * t^i) (fun i _ => mul_nonneg (h i) (pow_nonneg ht _))
    (mem_range.mpr (Nat.lt_succ_iff.mpr hk))

variable {α : Type} [Fintype α] [DecidableEq α] {w : Sym2 α → ℝ}

lemma coef_initial (G : SimpleGraph α) (hw : ∀ e, 0 ≤ w e) :
    InitialCoeffs (coef G w) :=
  ⟨coef_nonneg hw _,fun h h' => coef_pos_down hw h h',matching_log_concave _ hw⟩

def weighted (G : SimpleGraph α) (w : Sym2 α → ℝ) (t : ℝ) :=
  ∑ M ∈ matchings G, (∏ e ∈ M, w e) * t^M.card

theorem weighted_series (G : SimpleGraph α) (w : Sym2 α → ℝ) (t : ℝ) :
    weighted G w t = weightSum (coef G w) (Fintype.card α / 2) t := by
  have hh (M : Finset (Sym2 α)) (hm : M ∈ matchings G) :
      M.card ∈ range (Fintype.card α / 2 + 1) := by
    have := matching_bound hm
    rw [mem_range]
    omega
  unfold weighted weightSum
  rw [← sum_fiberwise_of_maps_to (g := fun M : Finset (Sym2 α) => M.card) hh]
  refine sum_congr rfl fun j _ => ?_
  rw [coef,sized,sum_mul]
  exact sum_congr rfl fun M hm => by rw [show M.card = j from (mem_filter.mp hm).2]

theorem weighted_one (G : SimpleGraph α) (t : ℝ) :
    weighted G (fun _ => 1) t = partition G t := by simp [weighted,partition]

end Gray3.DegreeModel
