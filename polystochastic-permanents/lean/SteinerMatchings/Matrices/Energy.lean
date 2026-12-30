module

public import SteinerMatchings.Exposure.Mixed
public import SteinerMatchings.Diagonal

@[expose] public section

/-! Contracting the last d-2 slots and removing the axial rank-one matrix. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions

namespace Matrices

variable {r n : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)} {t : ℝ}

def raw (w : Table (r+2) n) (v : Vec (Fin n)) (i j : Fin n) : ℂ :=
  ∑ y, pieces w i j y * copies r v y

def axis (v : Vec (Fin n)) : Vec (Fin n × Fin n) :=
  fun p => conj (v p.1) * conj (v p.2)

def reduced (w : Table (r+2) n) (v : Vec (Fin n)) (i j : Fin n) :=
  raw w v i j - (value w v : ℂ) * axis v (i,j)

theorem raw_apply (w : Table (r+2) n) (v z : Vec (Fin n)) :
    evaluate w (Fin.cons z (Fin.cons z (fun _ => v))) =
      ∑ i, ∑ j, raw w v i j * z i * z j := by
  rw [evaluate_split,Slices.triple_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [raw,sum_mul,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fin.cons_zero,Fin.cons_succ,writeVec_apply,copies,Laws.lift]
  ring

theorem raw_diag (w : Table (r+2) n) (v : Vec (Fin n)) :
    Laws.form w v = ∑ i, ∑ j, raw w v i j * v i * v j := by
  have he : Fin.cons v (Fin.cons v (fun _ : Fin r => v)) = (fun _ : Fin (r+2) => v) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases <;> simp
  rw [Laws.form,← he,raw_apply]

theorem raw_energy (hw : Balanced w) (hn : 0 < n) (hr : 0 < r) (hv : energy v = 1) :
    energy (fun p : Fin n × Fin n => raw w v p.1 p.2) ≤ 1 := by
  rw [energy,Fintype.sum_prod_type]
  refine ((hw.flat hn hr).third (copies r v)).trans_eq ?_
  change energy (copies r v) = _
  rw [copies_energy,hv,one_pow]

theorem axis_energy (hv : energy v = 1) : energy (axis v) = 1 := by
  have he : ∑ i, ‖v i‖^2 = 1 := hv
  simp only [energy,Fintype.sum_prod_type,axis,norm_mul,Complex.norm_conj,mul_pow,← mul_sum,
    he,mul_one]

theorem reduced_energy (hw : Balanced w) (hn : 0 < n) (hr : 0 < r)
    (hv : Peak w t v) :
    ∑ i, ∑ j, ‖reduced w v i j‖^2 ≤ 2*(1-value w v) := by
  let X := fun p : Fin n × Fin n => raw w v p.1 p.2
  let Y := (value w v:ℂ) • axis v
  have hx : energy X ≤ 1 := raw_energy hw hn hr hv.unit
  have hy : energy Y = (value w v)^2 := by
    unfold Y
    rw [energy_smul,axis_energy hv.unit,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,mul_one]
  have hi : ∑ p, writeVec X p * conj (writeVec Y p) = (value w v:ℂ) * Laws.form w v := by
    rw [Fintype.sum_prod_type,raw_diag,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [X,Y,writeVec_apply,Pi.smul_apply,smul_eq_mul,axis,map_mul,
      Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  have he : ∑ i, ∑ j, ‖reduced w v i j‖^2 = ‖writeVec Y - writeVec X‖^2 := by
    rw [norm_sub_rev,← map_sub,norm_write_sq,energy,Fintype.sum_prod_type]
    rfl
  rw [he,norm_sub_sq_real,inner_coord,norm_write_sq,norm_write_sq,hy,hi,hv.real,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  nlinarith [sq_nonneg (1-value w v)]

end Matrices

end

end SteinerMatchings
