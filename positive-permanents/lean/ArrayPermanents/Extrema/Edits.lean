module

public import ArrayPermanents.Extrema.Correction

@[expose] public section

/-! Stability of integer histograms under shifts at a finite set of letters. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {m : ℕ} {D : ℝ}

theorem changed_letters (E : Finset (Coord d n)) (i : Fin d) :
    (univ.filter fun t => (i,t) ∈ E).card ≤ E.card :=
  card_le_card_of_injOn (fun t => (i,t)) (fun _ ht => (mem_filter.mp ht).2)
    (fun _ _ _ _ h => (Prod.mk.inj h).2)

theorem one_change (u v : G) :
    ∑ y, |(if u = y then (1:ℝ) else 0) - (if v = y then 1 else 0)| ≤ 2 := by
  calc
    _ ≤ ∑ y, (|(if u = y then (1:ℝ) else 0)| + |(if v = y then (1:ℝ) else 0)|) :=
      sum_le_sum fun _ _ => abs_sub _ _
    _ = _ := by simp [sum_add_distrib,apply_ite abs]; norm_num

theorem Shifts.histogram (hs : Shifts w a E μ α) (ha : NearlyRegular a m D) :
    NearlyRegular (corrected a μ) m (D+2*E.card) := by
  intro i
  let b := corrected a μ
  have he (f : Labels d n G) (y : G) : (fibre f i y:ℝ) =
      ∑ t, if f i t = y then 1 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hu : ∑ y, |(fibre b i y:ℝ)-fibre a i y| ≤ 2*E.card := by
    simp only [he,← sum_sub_distrib]
    refine (sum_le_sum (fun y _ => abs_sum_le_sum_abs _ _)).trans ?_
    rw [sum_comm]
    calc
      _ ≤ ∑ t, if (i,t) ∈ E then (2:ℝ) else 0 := by
        refine sum_le_sum fun t _ => ?_
        by_cases ht : (i,t) ∈ E
        · rw [if_pos ht]
          exact one_change _ _
        simp [b,corrected,hs.fixed _ ht,ht]
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (changed_letters E i)) (by norm_num)
  refine le_trans ?_ (add_le_add (ha i) hu)
  unfold discrepancy
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ => by
    rw [add_comm]
    exact abs_sub_le _ _ _

theorem Shifts.concentrated (hs : Shifts w a E μ α) (hd : 3 ≤ d) (hn : 0 < n)
    (hw : Polystochastic w) (hα : 3/4 ≤ α) :
    cost w (corrected a μ) ≤ 2*(1-law w a E) + (E.card:ℝ)^2/n := by
  refine (hs.cost_le hd hn hw).trans (add_le_add ?_ le_rfl)
  have he : 0 ≤ excess w a μ (ordinary E) E :=
    add_nonneg (sum_nonneg fun x _ => mul_nonneg (toss_nonneg hw x) (outside_nonneg _ _))
      (sum_nonneg fun _ _ => sum_nonneg fun x _ =>
        mul_nonneg (toss_nonneg hw x) (by split <;> norm_num))
  linarith [hs.penalty,mul_le_mul_of_nonneg_right hα he]

end

end ArrayPermanents.Extrema
