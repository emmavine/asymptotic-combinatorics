module

public import PerfectCovers.Groups.Incidences
public import PerfectCovers.Groups.Defects

@[expose] public section

/-! The unchanged transversals, one-cell and two-cell contributions, and absolute variation. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ} {L M : Square n} {T : Finset (Cell n)} {C : ℝ}

theorem top_pos (hn : 0 < n) : 0 < latinTop n := by
  have hf := Nat.factorial_pos n
  unfold latinTop latinFactor NearTransversals.falling
  rw [Nat.descFactorial_self]
  positivity

theorem untouched (L : Square n) (D : Finset (Cell n)) :
    (count L n:ℝ) - hits L D =
      ((transversals L n).filter fun T => (D ∩ T).card = 0).card := by
  calc
    _ = ∑ T ∈ transversals L n,
        (1 - (if (D ∩ T).card = 0 then (0:ℝ) else 1)) := by
      rw [sum_sub_distrib]
      simp [count,hits]
    _ = ∑ T ∈ transversals L n, if (D ∩ T).card = 0 then (1:ℝ) else 0 := by
      exact sum_congr rfl fun T _ => by split <;> norm_num
    _ = _ := by rw [← sum_filter]; simp

theorem same_untouched (L M : Square n) :
    ((transversals L n).filter fun T => (editSet L M ∩ T).card = 0) =
      ((transversals M n).filter fun T => (editSet L M ∩ T).card = 0) := by
  ext T
  rw [mem_filter,mem_filter]
  by_cases h : (editSet L M ∩ T).card = 0
  · have he : T.image (fun p => L p.1 p.2) = T.image (fun p => M p.1 p.2) := by
      refine image_congr ?_
      intro p hp
      by_contra hne
      have hh := mem_inter.mpr ⟨mem_editSet.mpr hne,hp⟩
      rw [card_eq_zero.mp h] at hh
      exact notMem_empty _ hh
    simp only [mem_transversals,IsPartialTransversal,Compatible,he]
  · simp [h]

theorem change_eq (L M : Square n) :
    (count L n:ℝ) - (count M n:ℝ) = hits L (editSet L M) - hits M (editSet L M) := by
  have h := untouched L (editSet L M)
  rw [same_untouched] at h
  linarith only [h,untouched M (editSet L M)]

theorem visits_bound (D : Finset (Cell n))
    (h : ∀ c, (throughOne L c : ℝ) ≤ C / n * latinTop n) :
    visits L D ≤ C * D.card / n * latinTop n := by
  calc
    _ ≤ ∑ _c ∈ D, C / n * latinTop n := sum_le_sum fun c _ => h c
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem pairs_bound (hC : 0 < C) (hn : 0 < n) (D : Finset (Cell n))
    (h : ∀ c e, c ≠ e → (through L c e : ℝ) ≤ C / (n:ℝ)^2 * latinTop n) :
    pairs L D ≤ C * ((D.card:ℝ)/n)^2 * latinTop n := by
  have hp := top_pos hn
  calc
    _ ≤ ∑ _c ∈ D, (D.card:ℝ) * (C / (n:ℝ)^2 * latinTop n) := by
      refine sum_le_sum ?_
      intro c hc
      calc
        _ ≤ ∑ _e ∈ D.erase c, C / (n:ℝ)^2 * latinTop n :=
          sum_le_sum fun e he => h c e (mem_erase.mp he).1.symm
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem edit_bound : EditBound := by
  obtain ⟨K,hK,N,hN,h⟩ := through_top
  refine ⟨K,hK,N,by omega,?_⟩
  intro n hn L M hL hM
  let D := editSet L M
  have hl := (hits_le L D).trans (visits_bound D (h n hn L hL).1)
  have hm := (hits_le M D).trans (visits_bound D (h n hn M hM).1)
  rw [change_eq,editDistance]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hits_nonneg M D)).trans hl,
    (sub_le_self _ (hits_nonneg L D)).trans hm⟩

end

end PerfectCovers.Groups
