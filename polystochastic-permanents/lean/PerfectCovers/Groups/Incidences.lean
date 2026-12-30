module

public import PerfectCovers.Groups.Skeleton
public import PerfectCovers.Holes.Estimate

@[expose] public section

/-! Counting the visits and ordered pairs of visits to a prescribed set of cells. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ}

def hits (L : Square n) (D : Finset (Cell n)) : ℝ :=
  ∑ T ∈ transversals L n, if (D ∩ T).card = 0 then (0:ℝ) else 1

def visits (L : Square n) (D : Finset (Cell n)) : ℝ := ∑ c ∈ D, (throughOne L c : ℝ)

def pairs (L : Square n) (D : Finset (Cell n)) : ℝ :=
  ∑ c ∈ D, ∑ e ∈ D.erase c, (through L c e : ℝ)

theorem weighted_visits (D T : Finset (Cell n)) (x : ℝ) :
    ∑ c ∈ D, (if c ∈ T then x else 0) = ((D ∩ T).card:ℝ) * x := by
  have he : D.filter (· ∈ T) = D ∩ T := by ext; simp
  rw [← sum_filter,he,sum_const,nsmul_eq_mul]

theorem ordered_pairs (D T : Finset (Cell n)) :
    ∑ c ∈ D, ∑ e ∈ D.erase c, (if c ∈ T ∧ e ∈ T then (1:ℝ) else 0) =
      ((D ∩ T).card:ℝ) * (((D ∩ T).card:ℝ) - 1) := by
  rw [← weighted_visits]
  refine sum_congr rfl ?_
  intro c hc
  by_cases ht : c ∈ T
  · have he : D.erase c ∩ T = (D ∩ T).erase c := by ext; simp [and_assoc]
    have hm := mem_inter.mpr ⟨hc,ht⟩
    simp only [ht,true_and,if_true]
    rw [weighted_visits,he,mul_one,card_erase_of_mem hm,Nat.cast_sub (card_pos.mpr ⟨c,hm⟩),
      Nat.cast_one]
  · simp [ht]

theorem visit_sum (L : Square n) (D : Finset (Cell n)) :
    visits L D = ∑ T ∈ transversals L n, ((D ∩ T).card:ℝ) := by
  calc
    _ = ∑ c ∈ D, ∑ T ∈ transversals L n, if c ∈ T then (1:ℝ) else 0 := by
      exact sum_congr rfl fun c _ => by rw [← sum_filter]; simp [throughOne]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun T _ => by rw [weighted_visits,mul_one]

theorem pair_sum (L : Square n) (D : Finset (Cell n)) :
    pairs L D = ∑ T ∈ transversals L n,
      ((D ∩ T).card:ℝ) * (((D ∩ T).card:ℝ) - 1) := by
  simp_rw [← ordered_pairs]
  rw [sum_comm (s := transversals L n)]
  unfold pairs
  refine sum_congr rfl ?_
  intro c hc
  rw [sum_comm (s := transversals L n)]
  exact sum_congr rfl fun e _ => by rw [← sum_filter]; simp [through]

theorem hits_nonneg (L : Square n) (D : Finset (Cell n)) : 0 ≤ hits L D :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem hits_le (L : Square n) (D : Finset (Cell n)) : hits L D ≤ visits L D := by
  rw [visit_sum]
  refine sum_le_sum ?_
  intro T ht
  split
  · positivity
  · exact_mod_cast Nat.pos_of_ne_zero ‹_›

theorem visits_le (L : Square n) (D : Finset (Cell n)) :
    visits L D ≤ hits L D + pairs L D := by
  rw [visit_sum,pair_sum,hits,← sum_add_distrib]
  refine sum_le_sum ?_
  intro T ht
  split
  · simp [‹(D ∩ T).card = 0›]
  · nlinarith [sq_nonneg (((D ∩ T).card:ℝ)-1)]

theorem hits_le_pairs (L : Square n) (D : Finset (Cell n))
    (h : ∀ T ∈ transversals L n, (D ∩ T).card ≠ 1) :
    hits L D ≤ pairs L D := by
  rw [pair_sum]
  refine sum_le_sum ?_
  intro T ht
  split
  · simp [‹(D ∩ T).card = 0›]
  · have hk : (2:ℝ) ≤ (D ∩ T).card := by
      exact_mod_cast (show 2 ≤ (D ∩ T).card from by have := h T ht; omega)
    nlinarith

end

end PerfectCovers.Groups
