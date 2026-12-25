module

public import BoundedDegree.Blocks.Data

@[expose] public section

/-!
# Laplace's method for one block: upper bound (Proposition XI.4)

`per Y(x)` is a permanent of size `s = kσ`, so the bounds of degree one (`OneFactorizations.GaussEstimate`) apply to
it. The new points are the quadratic form `Qf (Y z)` on `k × k` matrices and its determinant.
-/

namespace BoundedDegree.Blocks

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

local notation "sqF" => OneFactorizations.GaussEstimate.sq

variable {N k σ : ℕ}

/-! ## Sums over the places -/

lemma sum_cl (f : Fin k → ℝ) : ∑ a : Fin (k * σ), f ((pe k σ).symm a).1 = σ * ∑ i, f i := by
  rw [Equiv.sum_comp (pe k σ).symm (fun p => f p.1), Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun i _ => by simp

lemma Yx_apply (x : Mat k) (a b : Fin (k * σ)) :
    Yx σ x (a, b) = x (((pe k σ).symm a).1, ((pe k σ).symm b).1) := rfl

lemma rsum_Yx (x : Mat k) (a : Fin (k * σ)) : rsum (Yx σ x) a = σ * rsum x ((pe k σ).symm a).1 := by
  unfold rsum
  exact sum_cl fun j => x (((pe k σ).symm a).1, j)

lemma csum_Yx (x : Mat k) (b : Fin (k * σ)) : csum (Yx σ x) b = σ * csum x ((pe k σ).symm b).1 := by
  unfold csum
  exact sum_cl fun i => x (i, ((pe k σ).symm b).1)

lemma tot_Yx (x : Mat k) : tot (Yx σ x) = (σ : ℝ) ^ 2 * tot x := by
  rw [tot_eq_rsum, tot_eq_rsum, sum_congr rfl fun a _ => rsum_Yx x a, sum_cl fun i => (σ : ℝ) * rsum x i, ← mul_sum]
  ring

lemma R2_Yx (x : Mat k) : R2 (Yx σ x) = (σ : ℝ) ^ 3 * R2 x := by
  unfold R2
  rw [sum_congr rfl fun a _ => by rw [rsum_Yx x a], sum_cl fun i => ((σ : ℝ) * rsum x i) ^ 2]
  simp only [mul_pow]
  rw [← mul_sum]
  ring

lemma C2_Yx (x : Mat k) : C2 (Yx σ x) = (σ : ℝ) ^ 3 * C2 x := by
  unfold C2
  rw [sum_congr rfl fun a _ => by rw [csum_Yx x a], sum_cl fun i => ((σ : ℝ) * csum x i) ^ 2]
  simp only [mul_pow]
  rw [← mul_sum]
  ring

/-! ## The quadratic form on `k × k` matrices -/

/-- A square root of `z ↦ Qf (Y z)`. -/
def Tb (k σ : ℕ) : Mat k →ₗ[ℝ] Mat k :=
  (σ * Real.sqrt (hh (k * σ))) • LinearMap.id
    + (σ * (Real.sqrt (2 / (k * σ : ℕ)) - Real.sqrt (hh (k * σ)))) • proj k

lemma sq_Tb (hk : 0 < k) (hσ : 0 < σ) (hs : 3 ≤ k * σ) (z : Mat k) : sqF (Tb k σ z) = Qf (Yx σ z) := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  have sR : (3 : ℝ) ≤ (k : ℝ) * σ := by exact_mod_cast hs
  have s1 : (k : ℝ) * σ - 1 ≠ 0 := by linarith
  set h := hh (k * σ) with hh'
  set α : ℝ := σ * Real.sqrt h with hα
  set β : ℝ := σ * (Real.sqrt (2 / (k * σ : ℕ)) - Real.sqrt h) with hβ
  have e : sqF (Tb k σ z) = α ^ 2 * sqF z + 2 * α * β * ∑ p, z p * proj k z p + β ^ 2 * sqF (proj k z) := by
    unfold OneFactorizations.GaussEstimate.sq
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have : Tb k σ z p = α * z p + β * proj k z p := rfl
    rw [this]; ring
  have a2 : α ^ 2 = σ ^ 2 * h := by rw [hα, mul_pow, Real.sq_sqrt (hh_pos hs).le]
  have ab : (α + β) ^ 2 = σ ^ 2 * (2 / (k * σ : ℕ)) := by
    have : α + β = σ * Real.sqrt (2 / (k * σ : ℕ)) := by rw [hα, hβ]; ring
    rw [this, mul_pow, Real.sq_sqrt (by positivity)]
  have c : 2 * α * β + β ^ 2 = σ ^ 2 * (2 / (k * σ : ℕ)) - σ ^ 2 * h := by
    rw [← ab, ← a2]; ring
  rw [e, inner_proj_self hk, a2,
    show (σ : ℝ) ^ 2 * h * sqF z + 2 * α * β * sqF (proj k z) + β ^ 2 * sqF (proj k z)
      = σ ^ 2 * h * sqF z + (2 * α * β + β ^ 2) * sqF (proj k z) by ring, c, sq_proj hk]
  unfold Qf
  rw [sq_Yx, tot_Yx, R2_Yx, C2_Yx, hh']
  unfold hh
  push_cast
  have s2 : -1 + (k : ℝ) * σ ≠ 0 := fun h => s1 (by linarith)
  have s3 : (k : ℝ) * σ ≠ 0 := (mul_pos kR σR).ne'
  have e1 : (k : ℝ) * σ - 1 = -1 + k * σ := by ring
  rw [e1]
  generalize hw : (-1 + (k : ℝ) * σ)⁻¹ = w
  have hw1 : w * ((k : ℝ) * σ - 1) = 1 := by rw [← hw, e1, inv_mul_cancel₀ s2]
  have kne := kR.ne'
  have σne := σR.ne'
  simp only [div_eq_mul_inv, mul_inv, hw]
  field_simp
  linear_combination (((k : ℝ) * σ + 2) * tot z ^ 2 - 2 * k * R2 z - 2 * k * C2 z + k ^ 2 * sqF z) * hw1

/-- The determinant of `α id + (β) proj`. -/
lemma det_id_proj (hk : 0 < k) (α β : ℝ) :
    LinearMap.det (α • LinearMap.id + β • proj k : Mat k →ₗ[ℝ] Mat k)
      = (α + β) ^ (2 * k - 1) * α ^ ((k - 1) * (k - 1)) := by
  have hp : LinearMap.IsProj (LinearMap.range (proj k)) (proj k) :=
    ⟨fun x => LinearMap.mem_range_self _ x, fun x ⟨y, hy⟩ => by rw [← hy, proj_idem hk]⟩
  have r : Module.finrank ℝ (LinearMap.range (proj k)) = 2 * k - 1 := by
    have h := hp.trace
    rw [trace_proj hk] at h
    have h' : (Module.finrank ℝ (LinearMap.range (proj k)) : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by
      rw [← h, Nat.cast_sub (by omega)]
      simp
    exact_mod_cast h'
  have z : Module.finrank ℝ (LinearMap.ker (proj k)) = (k - 1) * (k - 1) := by
    have h := LinearMap.finrank_range_add_finrank_ker (proj k)
    rw [r, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at h
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    simp only [Nat.add_sub_cancel]
    omega
  set e := (LinearMap.range (proj k)).prodEquivOfIsCompl (LinearMap.ker (proj k)) hp.isCompl with he
  have T : (α • LinearMap.id + β • proj k : Mat k →ₗ[ℝ] Mat k)
      = e.conj (LinearMap.prodMap ((α + β) • LinearMap.id) (α • LinearMap.id)) := by
    have P := hp.eq_conj_prodMap
    rw [← he] at P
    have : LinearMap.prodMap ((α + β) • (LinearMap.id : LinearMap.range (proj k) →ₗ[ℝ] _))
          (α • (LinearMap.id : LinearMap.ker (proj k) →ₗ[ℝ] _))
        = α • LinearMap.id + β • LinearMap.prodMap LinearMap.id 0 := by
      refine LinearMap.ext fun x => Prod.ext ?_ ?_
      · simp [add_smul]
      · simp
    rw [this, map_add, map_smul, map_smul, ← P, LinearEquiv.conj_id]
  rw [T, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, r, z, mul_one, mul_one]

lemma det_Tb (hk : 0 < k) : LinearMap.det (Tb k σ)
    = (σ * Real.sqrt (2 / (k * σ : ℕ))) ^ (2 * k - 1) * (σ * Real.sqrt (hh (k * σ))) ^ ((k - 1) * (k - 1)) := by
  unfold Tb
  rw [det_id_proj hk]
  congr 2
  ring

lemma det_Tb_pos (hk : 0 < k) (hσ : 0 < σ) (hs : 3 ≤ k * σ) : 0 < LinearMap.det (Tb k σ) := by
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  have sR : (0 : ℝ) < ((k * σ : ℕ) : ℝ) := by exact_mod_cast (show 0 < k * σ by omega)
  rw [det_Tb hk]
  have h1 : 0 < Real.sqrt (2 / (k * σ : ℕ)) := Real.sqrt_pos.2 (div_pos two_pos sR)
  have h2 : 0 < Real.sqrt (hh (k * σ)) := Real.sqrt_pos.2 (hh_pos hs)
  positivity

lemma det_Tb_le (hk : 0 < k) (hσ : 0 < σ) (hs : 3 ≤ k * σ) : LinearMap.det (Tb k σ) ≤ (σ : ℝ) ^ (k * k) := by
  have sR : (3 : ℝ) ≤ ((k * σ : ℕ) : ℝ) := by exact_mod_cast hs
  have h1 : Real.sqrt (2 / (k * σ : ℕ)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  have h2 : Real.sqrt (hh (k * σ)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hh_le_one hs
  have e : k * k = (2 * k - 1) + (k - 1) * (k - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [this, Nat.add_sub_cancel]; ring
  rw [det_Tb hk, e, pow_add]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) (pow_le_pow_left₀ (by positivity) ?_ _)
    (by positivity) (by positivity)
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _) h2

/-- The main term of `∫ exp (N F)` for one sign pattern. -/
def Gb (N k σ : ℕ) : ℝ := (LinearMap.det (Tb k σ))⁻¹ * Real.sqrt (2 * Real.pi / N) ^ (k * k)

lemma integral_Tb (hk : 0 < k) (hσ : 0 < σ) (hs : 3 ≤ k * σ) (hN : 0 < N) :
    Integrable (fun z : Mat k => Real.exp (-(N / 2 : ℝ) * sqF (Tb k σ z))) ∧
      ∫ z : Mat k, Real.exp (-(N / 2 : ℝ) * sqF (Tb k σ z)) = Gb N k σ := by
  have d0 := det_Tb_pos hk hσ hs
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi d0.ne'
  have m : Measurable (Tb k σ) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have c2 : Continuous fun x : Mat k => Real.exp (-(N / 2 : ℝ) * sqF x) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_sq)
  have e := integral_map (μ := volume) m.aemeasurable
    (f := fun x : Mat k => Real.exp (-(N / 2 : ℝ) * sqF x)) c2.aestronglyMeasurable
  rw [h, integral_smul_measure, integral_exp_sq,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 d0), smul_eq_mul] at e
  have e2 : Real.pi / (N / 2) = 2 * Real.pi / N := by ring
  rw [e2] at e
  refine ⟨?_, e.symm⟩
  by_contra hni
  have : ∫ z : Mat k, Real.exp (-(N / 2 : ℝ) * sqF (Tb k σ z)) = 0 := integral_undef hni
  rw [this] at e
  have p : 0 < (LinearMap.det (Tb k σ))⁻¹ * Real.sqrt (2 * Real.pi / N) ^ (k * k) :=
    mul_pos (inv_pos.2 d0) (pow_pos (Real.sqrt_pos.2 (div_pos (by positivity) NR)) _)
  exact p.ne' e

/-! ## The function to integrate -/

/-- `exp (N F)` of the block. -/
def Ws (N σ : ℕ) (x : Mat k) : ℝ := wt N (Yx σ x)

lemma continuous_Ws : Continuous (Ws (k := k) N σ) := continuous_wt.comp continuous_Yx

/-- The dominating function far from the sign patterns. -/
def Dom (N σ : ℕ) (ρ : ℝ) (x : Mat k) : ℝ := restDom N (k * σ) ρ (Yx σ x)

lemma Dom_eq (ρ : ℝ) (x : Mat k) : Dom N σ ρ x
    = Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (256 * (k * σ : ℕ))) + (k * σ : ℕ) / 2)
      * Real.exp (-((σ : ℝ) ^ 2 / (4 * (k * σ : ℕ))) * sqF x) := by
  unfold Dom restDom
  rw [sq_Yx]
  congr 2
  ring

lemma integrable_Dom (hk : 0 < k) (hσ : 0 < σ) (ρ : ℝ) : Integrable (Dom (k := k) N σ ρ) := by
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  have sR : (0 : ℝ) < ((k * σ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hσ
  have e : Dom (k := k) N σ ρ = _ := funext fun x => Dom_eq ρ x
  rw [e]
  exact (integrable_exp_sq (k := k) (b := (σ : ℝ) ^ 2 / (4 * (k * σ : ℕ))) (by positivity)).const_mul _

lemma integral_Dom (ρ : ℝ) : ∫ x : Mat k, Dom N σ ρ x
    = Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (256 * (k * σ : ℕ))) + (k * σ : ℕ) / 2)
      * Real.sqrt (Real.pi / ((σ : ℝ) ^ 2 / (4 * (k * σ : ℕ)))) ^ (k * k) := by
  have e : Dom (k := k) N σ ρ = _ := funext fun x => Dom_eq ρ x
  rw [e, integral_const_mul, integral_exp_sq]

lemma Dom_nonneg (ρ : ℝ) (x : Mat k) : 0 ≤ Dom N σ ρ x := by
  unfold Dom restDom; positivity

/-- A version of `wt_le_restDom` without parity. -/
lemma abs_wt_le_restDom {n : ℕ} (hn : 3 ≤ n) (hN0 : 0 < N) {ρ : ℝ} {x : Mat n}
    (h : |per x| ≤ n ! * Real.exp ((sqF x - n ^ 2) / (2 * n) - ρ ^ 2 / (256 * n)))
    (q : |per x| ≤ n ! * Real.exp (sqF x / (4 * n))) : |wt N x| ≤ restDom N n ρ x := by
  have h2 := wt_le_restDom (N := 2 * N) (k := n) hn (even_two_mul N) (by omega) h q
  -- compare through the square
  have e : |wt N x| ^ 2 = wt (2 * N) x := by
    rw [sq_abs]
    unfold wt
    rw [mul_pow, ← pow_mul, mul_comm N 2, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  have kR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have F0 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set A := (sqF x - (n : ℝ) ^ 2) / (2 * n) with hA
  have h1 : |per x| / n ! ≤ Real.exp (A - ρ ^ 2 / (256 * n)) := by
    rw [div_le_iff₀ F0, mul_comm]; exact h
  have q1 : |per x| / n ! ≤ Real.exp (sqF x / (4 * n)) := by
    rw [div_le_iff₀ F0, mul_comm]; exact q
  unfold wt restDom
  rw [abs_mul, abs_pow, abs_div, Nat.abs_cast, Real.abs_exp]
  have p0 : 0 ≤ |per x| / n ! := div_nonneg (abs_nonneg _) F0.le
  have hp : (|per x| / n !) ^ (M + 1) ≤ Real.exp (M * (A - ρ ^ 2 / (256 * n)) + sqF x / (4 * n)) := by
    rw [pow_succ, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ p0 h1 M) q1 p0 (pow_nonneg (Real.exp_nonneg _) _)
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  rw [hA]
  push_cast
  field_simp
  ring

/-- Far from all sign patterns for `Y x`, `exp (N F)` is dominated. -/
lemma abs_Ws_le (hs : 3 ≤ k * σ) (hN0 : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (h : 640 * ((k * σ : ℕ) : ℝ) ^ 3 * ρ ≤ 1) {x : Mat k}
    (hx : ∀ e d : Fin (k * σ) → Bool, Yx σ x ∉ box ρ (pat e d)) : |Ws N σ x| ≤ Dom N σ ρ x := by
  refine abs_wt_le_restDom hs hN0 (rest_per hs hρ h hx) ?_
  have q := per_le_quarter (k := k * σ) hs (x := fun p => |Yx σ x p|) (fun p => abs_nonneg _)
  rw [sq_abs'] at q
  exact (abs_per_le _).trans q

/-! ## The sign patterns -/

/-- The union of the balls around the sign patterns of rank one, of radius `ρ / σ`. -/
abbrev Good (m σ : ℕ) (ρ : ℝ) : Set (Mat (m + 1)) := goodSet m (ρ / σ)

lemma pat_mem_good {m : ℕ} (e d : Fin (m + 1) → Bool) : pat e d ∈ good m := by
  refine mem_image.2 ⟨(fun i => e i == d 0, fun j => d j.succ == d 0), mem_univ _, ?_⟩
  have dd : ∀ j : Fin (m + 1), (Fin.cons true (fun j : Fin m => d j.succ == d 0) :
      Fin (m + 1) → Bool) j = (d j == d 0) := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · rw [Fin.cons_succ]
  funext ⟨i, j⟩
  simp only [pat, dd]
  cases e i <;> cases d j <;> cases d 0 <;> rfl

lemma sg_pat_cl (e d : Fin k → Bool) :
    sg (pat (fun a : Fin (k * σ) => e ((pe k σ).symm a).1) (fun a => d ((pe k σ).symm a).1))
      = Yx σ (sg (pat e d)) := rfl

lemma not_box_Yx {m : ℕ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {x : Mat (m + 1)}
    (hx : x ∉ Good m σ ρ) (e d : Fin ((m + 1) * σ) → Bool) : Yx σ x ∉ box ρ (pat e d) := by
  intro hc
  apply hx
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  set rep : Fin (m + 1) → Fin ((m + 1) * σ) := fun i => pe (m + 1) σ (i, ⟨0, hσ⟩) with hrep
  set e' : Fin (m + 1) → Bool := fun i => e (rep i) with he'
  set d' : Fin (m + 1) → Bool := fun i => d (rep i) with hd'
  have cl_rep : ∀ i, ((pe (m + 1) σ).symm (rep i)).1 = i := fun i => by simp [hrep]
  have near : ∀ a b, |Yx σ x (a, b) - sg (pat e d) (a, b)| < 1 := by
    intro a b
    have h1 : (Yx σ x - sg (pat e d)) (a, b) ^ 2 ≤ sqF (Yx σ x - sg (pat e d)) :=
      single_le_sum (f := fun p => (Yx σ x - sg (pat e d)) p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    have h2 : (Yx σ x (a, b) - sg (pat e d) (a, b)) ^ 2 < 1 ^ 2 := by
      refine lt_of_le_of_lt h1 (lt_of_lt_of_le hc ?_)
      exact pow_le_pow_left₀ hρ.le hρ1 2
    exact abs_lt_of_sq_lt_sq h2 zero_le_one
  have key : ∀ a b, sg (pat e d) (a, b)
      = sg (pat e' d') (((pe (m + 1) σ).symm a).1, ((pe (m + 1) σ).symm b).1) := by
    intro a b
    have n1 := near a b
    have n2 := near (rep ((pe (m + 1) σ).symm a).1) (rep ((pe (m + 1) σ).symm b).1)
    have ex : Yx σ x (rep ((pe (m + 1) σ).symm a).1, rep ((pe (m + 1) σ).symm b).1) = Yx σ x (a, b) := by
      rw [Yx_apply, Yx_apply, cl_rep, cl_rep]
    rw [ex] at n2
    have v : sg (pat e' d') (((pe (m + 1) σ).symm a).1, ((pe (m + 1) σ).symm b).1)
        = sg (pat e d) (rep ((pe (m + 1) σ).symm a).1, rep ((pe (m + 1) σ).symm b).1) := rfl
    rw [v]
    set c1 := pat e d (a, b)
    set y := Yx σ x (a, b)
    have pm : ∀ p, sg (pat e d) p = 1 ∨ sg (pat e d) p = -1 := fun p => by
      unfold sg; split_ifs <;> simp
    rcases pm (a, b) with u | u <;>
      rcases pm (rep ((pe (m + 1) σ).symm a).1, rep ((pe (m + 1) σ).symm b).1) with w | w <;>
      rw [u] at n1 <;> rw [w] at n2 <;> rw [u, w] <;>
      rw [abs_lt] at n1 n2 <;> linarith [n1.1, n1.2, n2.1, n2.2]
  have e1 : sg (pat e d) = Yx σ (sg (pat e' d')) := by
    funext ⟨a, b⟩
    exact key a b
  refine Set.mem_iUnion₂.2 ⟨pat e' d', pat_mem_good _ _, ?_⟩
  change sqF (x - sg (pat e' d')) < (ρ / σ) ^ 2
  have e2 : Yx σ x - sg (pat e d) = Yx σ (x - sg (pat e' d')) := by rw [e1]; rfl
  have h : sqF (Yx σ x - sg (pat e d)) < ρ ^ 2 := hc
  rw [e2, sq_Yx] at h
  rw [div_pow, lt_div_iff₀ (by positivity), mul_comm]
  exact h

/-- On a good ball `Ws` only depends on the absolute values. -/
lemma Ws_abs {m : ℕ} (hN : Even (N * σ)) {r : ℝ} (hr1 : r ≤ 1) (hr : 0 ≤ r) (e d : Fin (m + 1) → Bool)
    {x : Mat (m + 1)} (hx : x ∈ box r (pat e d)) : Ws N σ x = Ws N σ (fun p => |x p|) := by
  have h1 : sg (pat e d) * x ∈ box1 (m + 1) r := by
    have := sq_flip (pat e d) (sg (pat e d) * x)
    have e1 : sg (pat e d) * (sg (pat e d) * x) = x := (flipE (pat e d)).left_inv x
    rw [e1] at this
    change sqF (sg (pat e d) * x - 1) < r ^ 2
    rw [← this]; exact hx
  have e2 : (fun p => |x p|) = sg (pat e d) * x := by
    funext p
    have := pos_of_box1 hr1 hr h1 p
    rw [← abs_of_pos this, Pi.mul_apply, abs_mul, abs_sg, one_mul]
  set ε : ℝ := (∏ i, if e i = true then (1 : ℝ) else -1) * (∏ j, if d j = true then (1 : ℝ) else -1) with hε
  have hper : pY σ (sg (pat e d) * x) = ε ^ σ * pY σ x := by
    unfold pY
    rw [mul_sum]
    refine sum_congr rfl fun π _ => ?_
    have s : ∀ a b : Bool, (if (a == b) = true then (1 : ℝ) else -1)
        = (if a = true then 1 else -1) * (if b = true then 1 else -1) := by
      intro a b; cases a <;> cases b <;> norm_num
    have t : ∀ p : Fin (m + 1) × Fin σ, (sg (pat e d) * x) (p.1, (π p).1)
        = (if e p.1 = true then (1 : ℝ) else -1) * (if d (π p).1 = true then (1 : ℝ) else -1)
          * x (p.1, (π p).1) := fun p => by
      rw [Pi.mul_apply, ← s]; rfl
    have pw : ∀ f : Fin (m + 1) → ℝ, ∏ p : Fin (m + 1) × Fin σ, f p.1 = (∏ i, f i) ^ σ := by
      intro f
      rw [Fintype.prod_prod_type, ← prod_pow]
      exact prod_congr rfl fun i _ => by simp
    rw [prod_congr rfl fun p _ => t p, prod_mul_distrib, prod_mul_distrib,
      Equiv.prod_comp π (fun p => if d p.1 = true then (1 : ℝ) else -1),
      pw fun i => if e i = true then (1 : ℝ) else -1, pw fun j => if d j = true then (1 : ℝ) else -1,
      hε, mul_pow]
  have hε2 : ε = 1 ∨ ε = -1 := by
    have a : ∀ b : Fin (m + 1) → Bool, |∏ i, if b i = true then (1 : ℝ) else -1| = 1 := by
      intro b
      rw [abs_prod]
      exact prod_eq_one fun i _ => by split_ifs <;> norm_num
    have : |ε| = 1 := by rw [hε, abs_mul, a, a, one_mul]
    exact (abs_eq zero_le_one).1 this
  have hεN : (ε ^ σ) ^ N = 1 := by
    rw [← pow_mul, mul_comm]
    rcases hε2 with h | h
    · rw [h, one_pow]
    · rw [h, hN.neg_one_pow]
  have hsq : sqF (Yx σ (fun p => |x p|)) = sqF (Yx σ x) := by
    rw [sq_Yx, sq_Yx, sq_abs']
  unfold Ws wt
  rw [hsq, per_Yx, per_Yx, e2, hper, div_pow, div_pow, mul_pow (ε ^ σ), hεN, one_mul]

/-- **Upper bound of Laplace's method**, with explicit errors. -/
lemma integral_Ws_le {m : ℕ} (hσ : 0 < σ) (hs : 3 ≤ (m + 1) * σ) (hN : Even (N * σ)) (hN0 : 0 < N) {ρ : ℝ}
    (hρ : 0 < ρ) (h : 640 * (((m + 1) * σ : ℕ) : ℝ) ^ 3 * ρ ≤ 1) :
    Integrable (Ws (k := m + 1) N σ) ∧
      ∫ x : Mat (m + 1), Ws N σ x
        ≤ 2 ^ (2 * m + 1) * (Real.exp (N * (40 * (Real.sqrt ((m + 1) * σ : ℕ) * ρ) ^ 3)) * Gb N (m + 1) σ)
          + ∫ x : Mat (m + 1), Dom N σ ρ x := by
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  have σ1 : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have ρ1 : ρ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 640 * (((m + 1) * σ : ℕ) : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (((m + 1) * σ : ℕ) : ℝ) ^ 3 :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ (m + 1) * σ by omega))
      linarith
    exact (le_mul_of_one_le_left hρ.le h1).trans h
  set r : ℝ := ρ / σ with hr
  have r0 : 0 < r := div_pos hρ σR
  have r1 : r ≤ 1 := by rw [hr, div_le_one σR]; linarith
  have ms : MeasurableSet (box1 (m + 1) r) :=
    (isOpen_lt (continuous_sq.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have mg : MeasurableSet (goodSet m r) := measurableSet_goodSet m r
  have di := integrable_Dom (N := N) (k := m + 1) (σ := σ) (by omega) hσ ρ
  -- far from the patterns
  have far : ∀ x : Mat (m + 1), x ∉ goodSet m r → |Ws N σ x| ≤ Dom N σ ρ x := fun x hx =>
    abs_Ws_le hs hN0 hρ h fun e d => not_box_Yx hσ hρ ρ1 hx e d
  -- near one
  obtain ⟨ti, tv⟩ := integral_Tb (N := N) (k := m + 1) (σ := σ) (by omega) hσ hs hN0
  set g : Mat (m + 1) → ℝ := fun z => Real.exp (-(N / 2 : ℝ) * sqF (Tb (m + 1) σ z)) with hg
  set η : ℝ := N * (40 * (Real.sqrt ((m + 1) * σ : ℕ) * ρ) ^ 3) with hη
  have pt : ∀ x ∈ box1 (m + 1) r, 0 ≤ Ws N σ x ∧ Ws N σ x ≤ Real.exp η * g (x - 1) := by
    intro x hx
    have e1 : Yx σ x - 1 = Yx σ (x - 1) := rfl
    have hsq : sqF (Yx σ x - 1) ≤ ρ ^ 2 := by
      rw [e1, sq_Yx]
      have hx' : sqF (x - 1) < r ^ 2 := hx
      have := mul_le_mul_of_nonneg_left hx'.le (sq_nonneg (σ : ℝ))
      refine this.trans_eq ?_
      rw [hr]; field_simp
    obtain ⟨p, e⟩ := near_one hs hρ.le h hsq
    have F0 : (0 : ℝ) < ((m + 1) * σ)! := by exact_mod_cast Nat.factorial_pos _
    have q0 := div_pos p F0
    have w : Ws N σ x = Real.exp (N * Real.log (per (Yx σ x) / ((m + 1) * σ)!)
        + -(N : ℝ) * ((sqF (Yx σ x) - ((m + 1) * σ : ℕ) ^ 2) / (2 * ((m + 1) * σ : ℕ)))) := by
      unfold Ws wt
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log q0]
    refine ⟨by rw [w]; exact Real.exp_nonneg _, ?_⟩
    have e2 := mul_le_mul_of_nonneg_left (abs_le.1 e).2 (Nat.cast_nonneg (α := ℝ) N)
    rw [e1, ← sq_Tb (by omega) hσ hs] at e2
    rw [w, hg, hη]
    simp only
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have gi' : Integrable fun x : Mat (m + 1) => Real.exp η * g (x - 1) := (ti.comp_sub_right 1).const_mul _
  have wbox : IntegrableOn (Ws (k := m + 1) N σ) (box1 (m + 1) r) := by
    refine Integrable.mono' gi'.integrableOn continuous_Ws.aestronglyMeasurable ?_
    refine (ae_restrict_iff' ms).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pt x hx).1]
    exact (pt x hx).2
  have box_le : ∫ x in box1 (m + 1) r, Ws N σ x ≤ Real.exp η * Gb N (m + 1) σ := by
    refine (setIntegral_mono_on wbox gi'.integrableOn ms fun x hx => (pt x hx).2).trans ?_
    refine (setIntegral_le_integral gi' (Filter.Eventually.of_forall fun x =>
      mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).trans_eq ?_
    rw [integral_const_mul, integral_sub_right_eq_self g (1 : Mat (m + 1)), tv]
  -- integrability on the good boxes
  have onbox : ∀ e d : Fin (m + 1) → Bool,
      IntegrableOn (Ws (k := m + 1) N σ) (box r (pat e d)) ∧
        ∫ x in box r (pat e d), Ws N σ x = ∫ x in box1 (m + 1) r, Ws N σ x := by
    intro e d
    have eq : ∫ x in box r (pat e d), Ws N σ x = ∫ x in box r (pat e d), Ws N σ (fun p => |x p|) :=
      setIntegral_congr_fun (measurableSet_box _ _) fun x hx => Ws_abs hN r1 r0.le e d hx
    refine ⟨?_, by rw [eq]; exact setIntegral_box r1 r0.le (pat e d) (Ws N σ)⟩
    have mp := measurePreserving_flip (pat e d)
    have pre : (fun x : Mat (m + 1) => sg (pat e d) * x) ⁻¹' box1 (m + 1) r = box r (pat e d) := by
      ext x
      have := sq_flip (pat e d) (sg (pat e d) * x)
      have e1 : sg (pat e d) * (sg (pat e d) * x) = x := (flipE (pat e d)).left_inv x
      rw [e1] at this
      change sqF (sg (pat e d) * x - 1) < r ^ 2 ↔ sqF (x - sg (pat e d)) < r ^ 2
      rw [this]
    have h1 := (mp.integrableOn_comp_preimage (flipE (pat e d)).measurableEmbedding
      (f := Ws N σ) (s := box1 (m + 1) r)).2 wbox
    rw [pre] at h1
    refine h1.congr_fun (fun x hx => ?_) (measurableSet_box _ _)
    have hx1 : sg (pat e d) * x ∈ box1 (m + 1) r := by rw [← pre] at hx; exact hx
    have e3 : (fun p => |x p|) = sg (pat e d) * x := by
      funext p
      have := pos_of_box1 r1 r0.le hx1 p
      rw [← abs_of_pos this, Pi.mul_apply, abs_mul, abs_sg, one_mul]
    simp only [Function.comp_apply]
    rw [Ws_abs hN r1 r0.le e d hx, e3]
  have gint : IntegrableOn (Ws (k := m + 1) N σ) (goodSet m r) := by
    unfold goodSet
    refine integrableOn_finset_iUnion.2 fun τ hτ => ?_
    obtain ⟨q, -, rfl⟩ := mem_image.1 hτ
    exact (onbox _ _).1
  have gval : ∫ x in goodSet m r, Ws N σ x = 2 ^ (2 * m + 1) * ∫ x in box1 (m + 1) r, Ws N σ x := by
    unfold goodSet at gint ⊢
    rw [integral_biUnion_finset (good m) (fun τ _ => measurableSet_box r τ)
      (fun a _ b _ hab => box_disjoint r1 r0.le hab) (fun τ hτ => by
        obtain ⟨q, -, rfl⟩ := mem_image.1 hτ
        exact (onbox _ _).1)]
    have : ∀ τ ∈ good m, ∫ x in box r τ, Ws N σ x = ∫ x in box1 (m + 1) r, Ws N σ x := by
      intro τ hτ
      obtain ⟨q, -, rfl⟩ := mem_image.1 hτ
      exact (onbox _ _).2
    rw [sum_congr rfl this, sum_const, card_good, nsmul_eq_mul]
    push_cast
    ring
  have cint : IntegrableOn (Ws (k := m + 1) N σ) (goodSet m r)ᶜ := by
    refine Integrable.mono' di.integrableOn continuous_Ws.aestronglyMeasurable ?_
    refine (ae_restrict_iff' mg.compl).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs]
    exact far x hx
  have wi : Integrable (Ws (k := m + 1) N σ) := by
    have := gint.union cint
    rwa [Set.union_compl_self, integrableOn_univ] at this
  refine ⟨wi, ?_⟩
  rw [← integral_add_compl mg wi, gval]
  refine add_le_add (mul_le_mul_of_nonneg_left box_le (by positivity)) ?_
  refine (setIntegral_mono_on cint di.integrableOn mg.compl fun x hx =>
    (le_abs_self _).trans (far x hx)).trans ?_
  exact setIntegral_le_integral di (Filter.Eventually.of_forall fun x => Dom_nonneg _ _)

/-! ## Scaling -/

/-- The factor between the Gaussian moment and `∫ exp (N F)`. -/
def Kf (N k σ : ℕ) : ℝ :=
  (σ * Real.sqrt (N / (k * σ : ℕ))) ^ (k * k + k * σ * N) / Real.sqrt (2 * Real.pi) ^ (k * k)
    * (k * σ)! ^ N * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2))

lemma Kf_pos (hk : 0 < k) (hσ : 0 < σ) (hN : 0 < N) : 0 < Kf N k σ := by
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have sR : (0 : ℝ) < ((k * σ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hσ
  have h1 : 0 < Real.sqrt (N / (k * σ : ℕ)) := Real.sqrt_pos.2 (div_pos NR sR)
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h3 : (0 : ℝ) < (k * σ)! := by exact_mod_cast Nat.factorial_pos _
  unfold Kf
  positivity

lemma scale (hk : 0 < k) (hσ : 0 < σ) (hN : 0 < N) :
    ∫ x : Mat k, pY σ x ^ N * gw x = Real.sqrt (2 * Real.pi) ^ (k * k) * (Kf N k σ * ∫ x : Mat k, Ws N σ x) := by
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have sR : (0 : ℝ) < ((k * σ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hσ
  set c : ℝ := σ * Real.sqrt (N / (k * σ : ℕ)) with hc
  have c0 : 0 < c := mul_pos σR (Real.sqrt_pos.2 (div_pos NR sR))
  have c2 : c ^ 2 = σ ^ 2 * N / (k * σ : ℕ) := by
    rw [hc, mul_pow, Real.sq_sqrt (div_pos NR sR).le]; ring
  have h := Measure.integral_comp_smul (volume : Measure (Mat k)) (fun x => pY σ x ^ N * gw x) c
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
    abs_of_pos (inv_pos.2 (pow_pos c0 _)), smul_eq_mul] at h
  have h' : ∫ x : Mat k, pY σ x ^ N * gw x = c ^ (k * k) * ∫ x : Mat k, pY σ (c • x) ^ N * gw (c • x) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_pos c0 _).ne', one_mul]
  have p : ∀ x : Mat k, pY σ (c • x) ^ N * gw (c • x)
      = c ^ (k * σ * N) * (k * σ)! ^ N * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2)) * Ws N σ x := by
    intro x
    have F0 : (((k * σ)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have ex : gw (c • x) = Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2))
        * Real.exp (-(N : ℝ) * ((sqF (Yx σ x) - (k * σ : ℕ) ^ 2) / (2 * (k * σ : ℕ)))) := by
      unfold gw
      rw [sq_smul, c2, sq_Yx, ← Real.exp_add]
      congr 1
      have : ((k * σ : ℕ) : ℝ) ≠ 0 := sR.ne'
      field_simp
      ring
    unfold Ws wt
    rw [per_Yx, pY_smul, mul_pow, ← pow_mul, ex, div_pow]
    field_simp
  rw [h', funext p, integral_const_mul]
  unfold Kf
  rw [← hc, pow_add]
  have s2 : Real.sqrt (2 * Real.pi) ^ (k * k) ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

/-- The number of configurations of one block in terms of `∫ exp (N F)`. -/
lemma sum_w1_eq (hk : 0 < k) (hσ : 0 < σ) (hN : 0 < N) :
    ∑ ρ : Fin N → Perm (Fin k × Fin σ), w1 ρ = Kf N k σ * ∫ x : Mat k, Ws N σ x := by
  have h := sum_w1 N k σ
  rw [scale hk hσ hN] at h
  have s2 : Real.sqrt (2 * Real.pi) ^ (k * k) ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'
  exact (mul_left_cancel₀ s2 h).symm

end

end BoundedDegree.Blocks
