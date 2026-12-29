module

public import NearTransversals.SupportControl
public import NearTransversals.PrincipalComparison
public import NearTransversals.TaggedLaw
public import NearTransversals.Assembly

@[expose] public section

/-! The component laws of a three-dimensional polystochastic array. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

open Reveal

variable {n : ℕ} {w : Array3 n}

def tableMeasure (w : Array3 n) := push (probability w) (tagged univ)

theorem tagged_injective : Function.Injective (tagged (n := n) univ) := by
  intro u v huv
  funext i
  have hh : (i,v i) ∈ tagged univ u := huv.symm ▸ (by simp : (i,v i) ∈ tagged univ v)
  exact (mem_tagged.mp hh).2

theorem measure_tagged (w : Array3 n) (v : Box n) :
    tableMeasure w (tagged univ v) = probability w v := by
  simp [tableMeasure,push,tagged_injective.eq_iff]

theorem Polystochastic.measure_le (hw : Polystochastic w) (S : Finset (Coord n)) :
    tableMeasure w S ≤ 6/(n:ℝ)^2 := by
  by_cases he : tableMeasure w S = 0
  · rw [he]; positivity
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero (show
    (∑ v, if tagged univ v = S then probability w v else 0) ≠ 0 from he)
  split at hv
  · subst S
    rw [measure_tagged,probability]
    exact div_le_div_of_nonneg_right ((hw.raw_le v).trans (by norm_num)) (sq_nonneg _)
  · contradiction

theorem table_diagonal (w : Array3 n) : ∑ S, diagWeight (tableMeasure w) S = 0 := by
  rw [tableMeasure,diagonal_mass]
  simp [flag]

theorem table_paired (w : Array3 n) :
    ∑ S, pairWeight (tableMeasure w) S = kappa w / (n:ℝ)^2 := by
  rw [tableMeasure,paired_mass]
  change (∑ v, probability w v * (tableMeasure w (tagged univ v) * flag ((tagged univ v).card = 3))) = _
  simp only [measure_tagged,tagged_card,card_univ,Fintype.card_fin,
    flag_pos (p := True) trivial,mul_one]
  rw [box_sum 0,kappa]
  simp only [probability,div_mul_div_comm,← sum_div,div_div,← sq,div_pow]
  rfl

theorem Polystochastic.table_law (hw : Polystochastic w) (hn : 0 < n) {R : ℝ} (hr : 0 < R) :
    Law n R 3 (tableMeasure w) := by
  simpa only [tableMeasure,card_univ,Fintype.card_fin] using
    (hw.lineLaw hn).tagged_law (S := univ) univ_nonempty hr (by simp)

theorem Polystochastic.table_source (hw : Polystochastic w) (hn : 0 < n) :
    RowSource n (probability w) (tagged univ) 0 (kappa w) := by
  have h := hw.table_law hn zero_lt_one
  have hd : (∑ S, diagWeight (tableMeasure w) S) = 0/(n:ℝ) := by rw [table_diagonal,zero_div]
  refine ⟨by simp,by simp,hw.prob_nonneg,fun _ hr => hw.table_law hn hr,h.nonneg,
    h.controlled_single hn le_rfl (by norm_num) hd,?_,hd⟩
  refine h.controlled_double hn (by unfold kappa; positivity)
    ((hw.kappa_le_one hn).trans (by norm_num)) (fun S _ => hw.measure_le S) (table_paired w).le ?_
  rw [table_paired,sub_self]; positivity

end

end NearTransversals
