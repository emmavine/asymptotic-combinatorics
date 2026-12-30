module

public import SteinerMatchings.Laws.Slot

@[expose] public section

/-! Transport in all block sizes, for complete and free factors. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Laws

variable {d n r : ℕ}
variable {w : Table (r+2) n}

theorem Symmetric.form_move (hs : Symmetric w) (h : Balanced w) (hn : 0 < n) (hr : 0 < r) :
    Localization.Transport (controller w) ((r+2 : ℕ) : ℝ) (r+2) (form w) := by
  intro x y R u hx hy hu hw
  have hR := (norm_nonneg _).trans hx
  let z := fun s : Finset (Fin (r+2)) => switch s (readVec x) (readVec y)
  have he (s : Finset (Fin (r+2))) :
      ‖evaluate w (z s) - form w (readVec y)‖ ≤ (s.card:ℝ) * (u * R^(r+1)) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : z ∅ = fun _ => readVec y := funext fun _ => by simp [z,switch]
      simp [form,he]
    | @insert i s hi ih =>
      let Z := z (insert i s)
      have hd : ∀ j, j ≠ i → Z j = z s j := fun j hj => by simp [Z,z,switch,hj]
      have hv : Z i - z s i = readVec (x-y) := by simp [Z,z,switch,hi]
      have h₁ : ‖evaluate w Z - evaluate w (z s)‖ ≤ u*R^(r+1) := by
        rw [difference _ i _ _ hd,hv]
        refine hs.at_slot h hn hr _ i hu hR ?_ ?_
        · intro j hj
          rw [Function.update_of_ne hj]
          simp only [Z,z,switch]
          split <;> simpa only [write_read]
        · simpa only [Function.update_self,write_read]
      rw [← sub_add_sub_cancel _ (evaluate w (z s)),card_insert_of_notMem hi,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul,add_comm ((s.card : ℝ)*_)]
      exact (norm_add_le _ _).trans (add_le_add h₁ ih)
  have hh := he univ
  have he' : z univ = fun _ => readVec x := funext fun _ => by simp [z,switch]
  rw [card_univ,Fintype.card_fin,he'] at hh
  rw [mul_assoc,show r+2-1 = r+1 by omega]
  exact hh

theorem center_energy (hn : 0 < n) : energy (center n) = 1 := by
  simp only [energy,center,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem center_norm (hn : 0 < n) : ‖writeVec (center n)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_write_sq,center_energy hn,one_pow]

theorem root_sq (n : ℕ) : ((√(n:ℝ) : ℝ):ℂ)^2 = (n:ℂ) := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

theorem root_ne (hn : 0 < n) : ((√(n:ℝ) : ℝ):ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

theorem Balanced.at_center {w : Table (d+1) n} (h : Balanced w) (hn : 0 < n)
    (hd : 0 < d) (z : Vec (Fin n)) :
    evaluate w (Function.update (fun _ => center n) 0 z) = linear z := by
  rw [evaluate,sum_cons,linear]
  refine sum_congr rfl ?_
  intro i _
  simp only [coefficient,Fin.prod_univ_succ,Function.update_self,cons_zero,
    Function.update_of_ne (Fin.succ_ne_zero _),center, prod_const,card_univ,Fintype.card_fin,
    ← sum_mul,← sum_div,← Complex.ofReal_sum,h.tail_sum hd]
  rw [Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_natCast,← root_sq n]
  have h0 := root_ne hn
  rw [pow_succ _ d,← pow_mul,Nat.mul_comm,pow_mul,div_pow,one_pow]
  field_simp

theorem Balanced.linear_move (h : Balanced w) (hn : 0 < n) (hr : 0 < r) :
    Localization.Transport (controller w) ((r+2 : ℕ) : ℝ) 1 linear := by
  intro x y R u hx hy hu hw
  have he : linear (readVec x) - linear (readVec y) = linear (readVec (x-y)) := by
    simp only [linear,← sum_sub_distrib,← sub_div,map_sub,Pi.sub_apply]
  rw [he,← h.at_center hn (by omega)]
  have hh : ‖evaluate w (Function.update (fun _ => center n) 0 (readVec (x-y)))‖ ≤
      u * (1:ℝ)^(r+1) := by
    apply h.first hn hr _ hu zero_le_one
    · intro i hi
      rw [Function.update_of_ne hi,center_norm hn]
    · simpa only [Function.update_self,write_read]
  refine hh.trans ?_
  simp only [one_pow,mul_one,Nat.sub_self,pow_zero]
  exact le_mul_of_one_le_left hu (by norm_cast; omega)

end Laws

end

end SteinerMatchings
