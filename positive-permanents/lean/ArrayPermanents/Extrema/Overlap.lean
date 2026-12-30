module

public import ArrayPermanents.Extrema.LocalNorms

@[expose] public section

/-! Ordinary cells and the total mass of multiple incidences. Adapted from PerfectCovers.LocalLaw.Overlap. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {v : Point d n} {E : Finset (Coord d n)} {p : Coord d n}

def ordinary (E : Finset (Coord d n)) : Finset (Cell d n) :=
  univ.filter (fun x => ∀ p ∈ E, x ∉ star p)

theorem mem_ordinary (E : Finset (Coord d n)) (x : Cell d n) :
    x ∈ ordinary E ↔ ∀ p ∈ E, x ∉ star p := by simp [ordinary]

theorem ordinary_add (E : Finset (Coord d n)) (p : Coord d n) :
    ordinary (insert p E) = ordinary E \ star p := by
  ext x
  simp [mem_ordinary,and_comm]

theorem outside_star {x : Cell d n} (hx : x ∉ ordinary E) :
    ∃ p ∈ E, x ∈ star p := by
  rw [mem_ordinary] at hx
  push Not at hx
  exact hx

theorem union_bound {X I : Type*} [DecidableEq X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (S : Finset X) (T : Finset I) (F : I → Finset X)
    (hs : ∀ x ∈ S, ∃ i ∈ T, x ∈ F i) :
    ∑ x ∈ S, f x ≤ ∑ i ∈ T, ∑ x ∈ F i, f x := by
  calc
    _ ≤ ∑ x ∈ S, ∑ i ∈ T, (if x ∈ F i then f x else 0) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨i,hi,hx'⟩ := hs x hx
      refine le_trans ?_ (single_le_sum (f:=fun i => if x ∈ F i then f x else 0)
        (fun j _ => by split; exact hf _; exact le_rfl) hi)
      rw [if_pos hx']
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2) (fun x _ _ => hf x)

theorem conflicts (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (p : Coord d n) (E : Finset (Coord d n)) :
    ∑ x ∈ star p \ ordinary (E.erase p), toss w x ≤ E.card / (n:ℝ) := by
  have he (x : Cell d n) (hx : x ∈ star p \ ordinary (E.erase p)) :
      ∃ q ∈ E.erase p, x ∈ star p ∩ star q := by
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
    obtain ⟨q,hq,hq'⟩ := outside_star hv
    exact ⟨q,hq,mem_inter.mpr ⟨hu,hq'⟩⟩
  refine (union_bound _ (toss_nonneg hw) _ _ _ he).trans ?_
  refine (sum_le_sum fun q hq => stars_pair hd hn hw (mem_erase.mp hq).1.symm).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) (by positivity)

namespace Local

theorem overlap_bound (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hv : flat v) (E : Finset (Coord d n)) :
    ‖moment w univ (drift v) - ∑ p ∈ E, center w v p - moment w (ordinary E) (drift v)‖ ≤
      2*(E.card:ℝ)^2/n := by
  induction E using Finset.induction_on with
  | empty => simp [ordinary]
  | @insert p E hp ih =>
    let S := star p
    let T := ordinary E
    let f := fun x => (toss w x:ℂ)*drift v x
    have hh : (∑ x ∈ S, f x) + (∑ x ∈ T \ S, f x) =
        (∑ x ∈ T, f x) + ∑ x ∈ S \ T, f x := by
      have ha : S ∪ (T \ S) = T ∪ (S \ T) := by
        ext x
        simp only [mem_union,mem_sdiff]
        tauto
      rw [← sum_union (by exact disjoint_sdiff_self_right : Disjoint S (T \ S)),
        ← sum_union (by exact disjoint_sdiff_self_right : Disjoint T (S \ T)), ha]
    have hs : ‖∑ x ∈ S \ T, f x‖ ≤ 2*((E.card:ℝ)/n) := by
      have hc := conflicts hd hn hw p E
      rw [erase_eq_of_notMem hp] at hc
      refine (moment_bound hw (S \ T) (drift v)).trans (le_trans ?_
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)))
      rw [mul_sum]
      exact sum_le_sum fun x _ => by
        rw [mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_left (drift_norm hv x) (toss_nonneg hw x)
    rw [sum_insert hp,ordinary_add,card_insert_of_notMem hp,Nat.cast_succ]
    have he (a b : ℂ) :
        a - ((∑ x ∈ S, f x) + b) - (∑ x ∈ T \ S, f x) =
          (a-b-(∑ x ∈ T, f x)) - ∑ x ∈ S \ T, f x := by linear_combination -hh
    change ‖moment w univ (drift v) - ((∑ x ∈ S, f x) + ∑ p ∈ E, center w v p) -
      ∑ x ∈ T \ S, f x‖ ≤ _
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add ih hs).trans ?_)
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) E.card]

end Local

end

end ArrayPermanents.Extrema
