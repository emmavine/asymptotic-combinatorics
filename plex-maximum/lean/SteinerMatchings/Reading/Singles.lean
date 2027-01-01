module

public import SteinerMatchings.Reading.Expansion

@[expose] public section

/-! Comparison of singleton defects before and after the additional slots. -/

namespace SteinerMatchings.Reading

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour Sectors
open scoped Real

variable {n M : ℕ} {β : ℝ} {D T : Finset (Fin n)} {v : Vec (Fin n)} {ι : Type}

theorem old_hist (s : Finset ι) (f : ι → Fin n) (T : Finset (Fin n)) (x : Fin n)
    (hx : x ∉ T) :
    Words.hist (s.disjSum T) (combined f) x = Words.hist s f x := by
  rw [Words.hist, Words.hist, Finset.card_filter, Finset.card_filter, Finset.sum_disjSum]
  change (∑ i ∈ s, if f i = x then 1 else 0) + (∑ i ∈ T, if i = x then 1 else 0) =
    (∑ i ∈ s, if f i = x then 1 else 0 : ℕ)
  rw [sum_ite_eq', if_neg hx, add_zero]

theorem defect_nonneg (u : ℂ) : 0 ≤ Words.defect u := abs_nonneg _

theorem deviation_nonneg (D : Finset (Fin n)) (v : Vec (Fin n)) (x : Fin n) :
    0 ≤ deviation D v x := by
  unfold deviation
  exact add_nonneg (defect_nonneg _) (by split <;> norm_num)

theorem weight_nonneg (h : SmallScale n M β) (D : Finset (Fin n)) (v : Vec (Fin n))
    (s : Finset ι) (f : ι → Fin n) : 0 ≤ weight β D v s f :=
  prod_nonneg fun _ _ => add_nonneg h.pos.le (deviation_nonneg _ _ _)

theorem isolated_factor (h : SmallScale n M β) (ha : ∀ i, Directions.amplitude v i ≤ 2)
    (s : Finset ι) (f : ι → Fin n) (ht : T ⊆ D) (x : Fin n) :
    (if Words.hist (s.disjSum T) (combined f) x = 1 then
      β + Words.defect (Directions.scaled v x) else 1) ≤
      (if x ∈ T then (4 : ℝ) else 1) *
      (if Words.hist s f x = 1 then β + deviation D v x else 1) := by
  by_cases hx : x ∈ T
  · rw [if_pos hx]
    have hl : 1 ≤ β + deviation D v x := by
      rw [deviation, if_pos (ht hx)]
      linarith [h.pos, defect_nonneg (Directions.scaled v x)]
    have hu : β + Words.defect (Directions.scaled v x) ≤ 4 := by
      have hh := Words.defect_le (show ‖Directions.scaled v x‖ ≤ 2 from ha x)
      linarith [h.unit]
    split_ifs <;> linarith
  · rw [if_neg hx, one_mul, old_hist s f T x hx]
    split
    · unfold deviation
      split <;> linarith
    · exact le_rfl

theorem isolated_product (h : SmallScale n M β) (ha : ∀ i, Directions.amplitude v i ≤ 2)
    (s : Finset ι) (f : ι → Fin n) (ht : T ⊆ D) :
    (∏ x ∈ Words.singles (Words.hist (s.disjSum T) (combined f)),
      (β + Words.defect (Directions.scaled v x))) ≤
      4^T.card * weight β D v s f := by
  have he := prod_le_prod₀ (s := univ)
    (f := fun x => if Words.hist (s.disjSum T) (combined f) x = 1 then
      β + Words.defect (Directions.scaled v x) else 1)
    (fun x _ => by split; exact add_nonneg h.pos.le (defect_nonneg _); exact zero_le_one)
    (fun x _ => isolated_factor h ha s f ht x)
  rw [prod_mul_distrib, ← prod_filter, ← prod_filter, ← prod_filter] at he
  rw [show univ.filter (fun x => x ∈ T) = T by ext; simp, prod_const] at he
  exact he

theorem amplitude (hv : energy v = 1) (ha : ∀ i, Directions.amplitude v i ≤ 2) :
    Words.Amplitude (Directions.scaled v) := by
  refine ⟨?_, ha⟩
  rw [Fintype.card_fin]
  exact Saturation.sum_amplitude_sq hv

theorem augmented_bound (h : SmallScale n M β) (hv : energy v = 1)
    (ha : ∀ i, Directions.amplitude v i ≤ 2) (s : Finset ι) (f : ι → Fin n)
    (hs : s.card + D.card ≤ 3 * M) (ht : T ⊆ D) :
    ‖reading (augmented v s f T)‖ ≤ 32^(s.card + T.card) *
      (4^T.card * weight β D v s f) := by
  have he := card_le_card ht
  have hc : s.card + T.card ≤ 3 * M := by omega
  have hh : Words.length (Words.hist (s.disjSum T) (combined f)) = s.card + T.card := by
    rw [Words.hist_length, card_disjSum]
  rw [augmented_read v s f T (by have := h.cube; omega)]
  apply ((amplitude hv ha).proxy h (hh.trans_le hc)).trans
  rw [hh]
  exact mul_le_mul_of_nonneg_left (isolated_product h ha s f ht) (by positivity)

end

end SteinerMatchings.Reading
