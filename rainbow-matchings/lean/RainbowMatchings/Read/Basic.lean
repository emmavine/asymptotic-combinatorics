module

public import RainbowMatchings.Model.Means
public import NearTransversals.AxisRead

@[expose] public section

/-! Square-free reading with and without a distinguished symbol. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model NearTransversals.Moments

namespace Reading

variable {n j m : ℕ} {s : Fin n}

def p (n : ℕ) : ℂ := n / ((n:ℂ)-1)

theorem p_ne (hn : 2 ≤ n) : p n ≠ 0 :=
  div_ne_zero (by exact_mod_cast show n ≠ 0 by omega)
    (sub_ne_zero.mpr (by exact_mod_cast show n ≠ 1 by omega))

@[simp] theorem conj_p (n : ℕ) : conj (p n) = p n := by simp [p]

def axis (s : Fin n) (c : Fin n) : ℂ := if c = s then 0 else p n

theorem plain (hn : 0 < n) (x : Plane n) :
    axial (fun _ => 1) x = Laws.linear x := by
  rw [axial,Laws.linear]
  have hr := Laws.root_ne hn
  refine sum_congr rfl fun i _ => ?_
  rw [map_one,letter,← Laws.root_sq n]
  field_simp

theorem axis_eq (s : Fin n) (w : Plane n) :
    axial (axis s) w = alt s w := by
  have hn := Fin.pos s
  have hr := Laws.root_ne hn
  have hd : ∀ i, conj (axis s i) / n * letter w i =
      p n * (w i / (Real.sqrt n : ℂ)) -
        if i = s then p n * (w i / (Real.sqrt n : ℂ)) else 0 := by
    intro i
    by_cases hi : i = s
    · simp [axis,hi]
    rw [axis,if_neg hi,if_neg hi,conj_p,sub_zero,letter,← Laws.root_sq n]
    field_simp
  rw [axial]
  simp_rw [hd]
  rw [sum_sub_distrib,← mul_sum,alt,Laws.linear,mul_sub]
  simp [p]

theorem split_linear (hn : 2 ≤ n) (s : Fin n) (w : Plane n) :
    Laws.linear w = 1/(n:ℂ) * letter w s + (p n)⁻¹ * alt s w := by
  have hr := Laws.root_ne (Fin.pos s)
  have he : 1/(n:ℂ) * letter w s = w s / (Real.sqrt n : ℂ) := by
    rw [letter,← Laws.root_sq n]
    field_simp
  rw [he,alt,show (n:ℂ)/((n:ℂ)-1) = p n from rfl,inv_mul_cancel_left₀ (p_ne hn)]
  ring

theorem plain_read {ι : Type} [Fintype ι] (hn : 0 < n) (f : ι → Fin n)
    (hj : Fintype.card ι ≤ n) :
    reading (fun w => (∏ i, letter w (f i)) * Laws.linear w^(n - Fintype.card ι)) =
      if Function.Injective f then weight n (Fintype.card ι) else 0 := by
  have h := read_retained (fun _ => (1:ℂ)) univ f (by simpa using hj)
  simpa only [plain hn,card_univ,coe_univ,Set.injOn_univ,map_one,prod_const_one,mul_one] using h

end Reading

end

end RainbowMatchings
