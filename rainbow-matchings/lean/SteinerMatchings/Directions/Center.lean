module

public import SteinerMatchings.Directions.Stationary

@[expose] public section

/-! The constant direction and exact mean zero away from it. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}

theorem center_herm (u : Vec (Fin n)) :
    herm (Laws.center n) u = Laws.linear u := by
  simp only [herm,Laws.center,Laws.linear,map_div₀,map_inv₀,map_mul,one_mul,map_one,Complex.conj_ofReal,one_div,
    div_eq_mul_inv]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem center_eval {w : Table d n} (h : Laws.Balanced w) (hn : 0 < n) (hd : 2 ≤ d) :
    Laws.form w (Laws.center n) = 1 := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+1 := ⟨d-1, by omega⟩
  rw [← same _ 0,atPlace,h.at_center hn (by omega),← center_herm,herm_self,Laws.center_energy hn,
    Complex.ofReal_one]

theorem center_peak {w : Table d n} (h : Laws.Balanced w) (hs : Laws.Symmetric w)
    (hn : 0 < n) (hd : 2 ≤ d) (he : 0 ≤ ε) :
    Peak w ε (Laws.center n) := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+1 := ⟨d-1, by omega⟩
  have hh : value w (Laws.center n) = 1 := by
    rw [value,center_eval h hn hd,Complex.one_re]
  refine ⟨Laws.center_energy hn,by rw [hh]; linarith,
    by rw [hh,center_eval h hn hd,Complex.ofReal_one],?_⟩
  intro i x
  rw [interchange hs i 0,atPlace,h.at_center hn (by omega),hh,Complex.ofReal_one,
    one_mul,center_herm]

theorem in_center {w : Table (r+1) n} (h : Laws.Balanced w) (hn : 0 < n)
    (v : Vec (Fin n)) :
    atPlace w 0 (Laws.center n) v = Laws.linear v ^ r := by
  rw [cons_eval,Laws.sum_cons,sum_comm,Laws.linear,← sum_div,div_pow]
  have hu : (∑ i, v i)^r = ∑ y : Word r n, ∏ j, v (y j) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (Fintype.prod_sum (fun (_ : Fin r) i => v i))
  rw [hu,sum_div]
  refine sum_congr rfl ?_
  intro y _
  simp only [coefficient,Laws.center,cons_succ,← sum_mul,← sum_div,← Complex.ofReal_sum,h.head hn,
    Complex.ofReal_natCast,Complex.ofReal_pow]
  have h0 := root_ne hn
  rw [pow_succ,← root_sq n]
  field_simp

theorem Peak.zero_mean {w : Table d n} (hv : Peak w ε v)
    (h : Laws.Balanced w) (hn : 0 < n) (hd : 3 ≤ d) (he : ε < 1/2)
    (ha : ‖herm (Laws.center n) v‖ ≤ 1/2) : Laws.linear v = 0 := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+1 := ⟨d-1, by omega⟩
  have hp : 1/2 < value w v := by linarith [hv.high]
  have hx := congrArg norm (hv.stationary 0 (Laws.center n))
  rw [in_center h hn,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < value w v),herm_swap,Complex.norm_conj,center_herm] at hx
  rw [center_herm] at ha
  by_contra hv'
  have hu := norm_pos_iff.mpr hv'
  have h₁ := pow_le_pow_of_le_one hu.le (by linarith : ‖Laws.linear v‖ ≤ 1)
    (show 2 ≤ r by omega)
  nlinarith [mul_lt_mul_of_pos_right hp hu,mul_le_mul_of_nonneg_right ha hu.le]

end Directions

end

end SteinerMatchings
