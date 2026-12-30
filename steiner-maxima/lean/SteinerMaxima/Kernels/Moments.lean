module

public import SteinerMaxima.Kernels.Raw
public import SteinerMaxima.Profiles.Stationary

@[expose] public section

/-! From words to the ordered tensor notation, including the pointwise contraction. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

open Profiles

theorem moment_next (w : Laws.Table (d+1) n) (X : Phase n) :
    moment w X = ∑ x, X x * moment (fun y : Word d n => w (Laws.cons x y)) X := by
  rw [moment,Laws.sum_cons]
  apply sum_congr rfl
  intro x _
  rw [moment,mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [Fin.prod_univ_succ,Laws.cons_zero,Laws.cons_succ]
  ring

theorem moment_zero (w : Laws.Table 0 n) (X : Phase n) :
    moment w X = (w ![] : ℂ) := by
  rw [moment,sum_eq_single ![]]
  · simp
  · intro y _ h
    exact (h (Subsingleton.elim _ _)).elim
  · exact fun h => (h (mem_univ _)).elim

theorem moment_one (w : Laws.Table 1 n) (X : Phase n) :
    moment w X = T1 (fun i => (w ![i]:ℂ)) X := by
  rw [moment_next,T1]
  apply sum_congr rfl
  intro i _
  rw [moment_zero,smul_eq_mul,mul_comm]
  rfl

theorem moment_two (w : Laws.Table 2 n) (X : Phase n) :
    moment w X = T2 (fun i j => (w ![i,j]:ℂ)) X := by
  rw [moment_next,T2]
  exact sum_congr rfl fun i _ => congrArg (X i * ·) (moment_one _ X)

theorem moment_three (w : Laws.Table 3 n) (X : Phase n) :
    moment w X = T3 (fun i j k => (w ![i,j,k]:ℂ)) X := by
  rw [moment_next,T3]
  exact sum_congr rfl fun i _ => congrArg (X i * ·) (moment_two _ X)

theorem moment_four (w : Laws.Table 4 n) (X : Phase n) :
    moment w X = T4 (fun i j k l => (w ![i,j,k,l]:ℂ)) X := by
  rw [moment_next,T4]
  exact sum_congr rfl fun i _ => congrArg (X i * ·) (moment_three _ X)

theorem formula3 (hn : 0 < n) (E : System n) (z : Vec (Fin n)) :
    Laws.form (Laws.completion 3 E) z = T3 (raw3 E) (Directions.scaled z) / (n:ℂ)^3 := by
  rw [form_moment hn,moment_three]
  rfl

theorem formula4 (hn : 0 < n) (E : System n) (z : Vec (Fin n)) :
    Laws.form (Laws.completion 4 E) z = T4 (raw4 E) (Directions.scaled z) / (n:ℂ)^4 := by
  rw [form_moment hn,moment_four]
  rfl

theorem fixed_moment (hn : 0 < n) (hv : Peak (Laws.completion (d+1) E) ε v)
    (x : Fin n) : moment (Profiles.fixed E x d) (Directions.scaled v) =
    (n:ℂ)^d * value (Laws.completion (d+1) E) v * conj (Directions.scaled v x) := by
  have he := hv.stationary 0 (SteinerMatchings.Saturation.spike x)
  rw [SteinerMatchings.Saturation.spike_evaluation hn,SteinerMatchings.Saturation.spike_herm,
    form_moment hn] at he
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact ((div_eq_iff (pow_ne_zero _ hne)).mp he).trans (by ring)

end

end SteinerMaxima.Kernels
