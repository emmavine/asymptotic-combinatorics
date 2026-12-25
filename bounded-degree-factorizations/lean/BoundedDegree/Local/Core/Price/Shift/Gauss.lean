module

public import BoundedDegree.Local.Polymers.Theorem

@[expose] public section

/-!
# A Gaussian identity for complex symmetric matrices, by complex translation
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open Finset Complex MeasureTheory Filter Matrix
open scoped Real Topology

noncomputable section

variable {N : ℕ}

abbrev piG (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => γ

lemma one_d (a c : ℂ) (h : 0 < (1 + a).re) :
    ∫ y : ℝ, cexp (-(a / 2) * (y:ℂ) ^ 2 + c * y) ∂γ
      = ((√(2 * π))⁻¹ : ℝ) * ((π / -(-((1 + a) / 2))) ^ (1 / 2 : ℂ)) * cexp (c ^ 2 / (2 * (1 + a))) := by
  have w0 : 1 + a ≠ 0 := fun e => by rw [e] at h; simp at h
  have hb : (-((1 + a) / 2)).re < 0 := by
    rw [Complex.neg_re, show (1 + a) / 2 = ((1/2 : ℝ) : ℂ) * (1 + a) by push_cast; ring,
      Complex.re_ofReal_mul]
    linarith
  have e : ∀ y : ℝ, cexp (-(y : ℂ) ^ 2 / 2) * cexp (-(a / 2) * (y:ℂ) ^ 2 + c * y)
      = cexp (-((1 + a) / 2) * (y : ℂ) ^ 2 + c * y + 0) := by
    intro y
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [integral_γ_density]
  simp only [e]
  rw [integral_cexp_quadratic hb, mul_assoc]
  congr 3
  field_simp
  ring

/-- The bilinear form. -/
def bf (A : Fin N → Fin N → ℂ) (x y : Fin N → ℂ) : ℂ := ∑ u, ∑ v, A u v * x u * y v

def Mv (A : Fin N → Fin N → ℂ) (m : Fin N → ℂ) (u : Fin N) : ℂ := m u + ∑ v, A u v * m v

def Eg (A : Fin N → Fin N → ℂ) (m : Fin N → ℂ) (z : Fin N → ℝ) : ℂ :=
  -(bf A (fun u => (z u : ℂ)) (fun u => (z u : ℂ))) / 2 + ∑ u, (z u : ℂ) * Mv A m u
    - (∑ u, m u * Mv A m u) / 2

variable {A : Fin N → Fin N → ℂ} {δ : ℝ} (δ0 : 0 ≤ δ) (δ4 : δ ≤ 1 / 4) (hA : Op δ A)
  (hs : ∀ u v, A u v = A v u)

lemma cont_Eg (A : Fin N → Fin N → ℂ) (m : Fin N → ℂ) : Continuous (Eg A m) := by
  have c : ∀ u : Fin N, Continuous fun z : Fin N → ℝ => (z u : ℂ) :=
    fun u => Complex.continuous_ofReal.comp (continuous_apply u)
  unfold Eg bf
  exact Continuous.sub (Continuous.add (Continuous.div_const (Continuous.neg
    (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
      (continuous_const.mul (c u)).mul (c v))) _)
    (continuous_finsetSum _ fun u _ => (c u).mul continuous_const)) continuous_const

include δ0 δ4 hA in
lemma int_Eg (m : Fin N → ℂ) : Integrable (fun z => cexp (Eg A m z)) (piG N) := by
  set c : Fin N → ℝ := fun u => ‖Mv A m u‖ with hc
  set K : ℝ := (∑ u, 2 * c u ^ 2) + ‖(∑ u, m u * Mv A m u) / 2‖ with hK
  have i : Integrable (fun z : Fin N → ℝ => Real.exp K * ∏ u, Real.exp (1 / 4 * z u ^ 2)) (piG N) :=
    (Integrable.fintype_prod (μ := fun _ : Fin N => γ) (f := fun _ y => Real.exp (1 / 4 * y ^ 2))
      fun _ => (int_exp_sq le_rfl).1).const_mul _
  refine i.mono' (Complex.continuous_exp.comp (cont_Eg A m)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [← Real.exp_sum, ← Real.exp_add, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  have q : ‖bf A (fun u => (z u : ℂ)) (fun u => (z u : ℂ))‖ ≤ δ * ∑ u, z u ^ 2 := by
    have := quad_le δ0 hA univ fun u => (z u : ℂ)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    exact this
  have l : ‖∑ u, (z u : ℂ) * Mv A m u‖ ≤ ∑ u, (1 / 8 * z u ^ 2 + 2 * c u ^ 2) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := sq_nonneg (|z u| - 4 * c u)
    have e := sq_abs (z u)
    simp only [hc] at this ⊢
    nlinarith
  have s0 : 0 ≤ ∑ u, z u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have d := mul_le_mul_of_nonneg_right δ4 s0
  unfold Eg
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_div, norm_neg, show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [sum_add_distrib, ← mul_sum] at l
  have e4 : ∑ u, 1 / 4 * z u ^ 2 = 1 / 4 * ∑ u, z u ^ 2 := (mul_sum _ _ _).symm
  rw [hK, e4]
  linarith

include δ0 δ4 hA hs in
/-- Shifting one coordinate by a complex number. -/
lemma shift_one (m : Fin N → ℂ) (k : Fin N) (s : ℂ) :
    ∫ z, cexp (Eg A (m + Pi.single k s) z) ∂(piG N) = ∫ z, cexp (Eg A m z) ∂(piG N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := k.pos; omega⟩
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => γ) k).symm
  have re : ∀ m' : Fin (n+1) → ℂ, ∫ z, cexp (Eg A m' z) ∂(piG (n+1))
      = ∫ w : Fin n → ℝ, (∫ y : ℝ, cexp (Eg A m' (k.insertNth y w)) ∂γ) ∂(piG n) := by
    intro m'
    have i := int_Eg δ0 δ4 hA m'
    have e := mp.integral_comp' (fun z => cexp (Eg A m' z))
    have i2 := mp.integrable_comp_of_integrable i
    rw [← e]
    exact integral_prod_symm _ i2
  rw [re, re]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  set z0 : Fin (n+1) → ℂ := fun u => ((k.insertNth (α := fun _ => ℝ) 0 w u : ℝ) : ℂ) with hz0
  set e : Fin (n+1) → ℂ := Pi.single k 1 with he
  set a : ℂ := A k k with ha
  have ak : ‖a‖ ≤ 1 / 4 := by
    have h := hA e
    have h2 : ‖∑ v, A k v * e v‖ ^ 2 ≤ ∑ u, ‖∑ v, A u v * e v‖ ^ 2 :=
      single_le_sum (f := fun u => ‖∑ v, A u v * e v‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)
    have v1 : ∀ u, ∑ v, A u v * e v = A u k := by
      intro u
      simp [he, Pi.single_apply]
    have v2 : ∑ v, ‖e v‖ ^ 2 = 1 := by
      simp [he, Pi.single_apply, apply_ite norm, ite_pow]
    rw [v1] at h2
    rw [v2, mul_one] at h
    have := h2.trans h
    exact ((sq_le_sq₀ (norm_nonneg _) δ0).1 this).trans δ4
  have are : 0 < (1 + a).re := by
    have := (Complex.abs_re_le_norm a).trans ak
    rw [abs_le] at this
    rw [Complex.add_re, Complex.one_re]
    linarith [this.1]
  have z0k : z0 k = 0 := by simp [hz0]
  have split : ∀ y : ℝ, (fun u => ((k.insertNth (α := fun _ => ℝ) y w u : ℝ) : ℂ))
      = fun u => z0 u + (y:ℂ) * e u := by
    intro y
    funext u
    rcases eq_or_ne u k with rfl | h
    · simp [hz0, he]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
      simp [hz0, he, Pi.single_eq_of_ne h]
  have se : ∀ (x : Fin (n+1) → ℂ), ∑ u, x u * e u = x k := by
    intro x
    simp [he, Pi.single_apply]
  have Ae : ∀ u, ∑ v, A u v * e v = A u k := fun u => by simp [he, Pi.single_apply]
  set c : (Fin (n+1) → ℂ) → ℂ := fun m' => Mv A m' k - ∑ v, A k v * z0 v with hc
  set d : (Fin (n+1) → ℂ) → ℂ := fun m' =>
    -(bf A z0 z0) / 2 + ∑ u, z0 u * Mv A m' u - (∑ u, m' u * Mv A m' u) / 2 with hd
  have form : ∀ (m' : Fin (n+1) → ℂ) (y : ℝ), Eg A m' (k.insertNth y w)
      = d m' + (-(a / 2) * (y:ℂ) ^ 2 + c m' * y) := by
    intro m' y
    have b : bf A (fun u => z0 u + (y:ℂ) * e u) (fun u => z0 u + (y:ℂ) * e u)
        = bf A z0 z0 + 2 * (y:ℂ) * (∑ v, A k v * z0 v) + a * (y:ℂ) ^ 2 := by
      have e1 : ∀ u v, A u v * (z0 u + (y:ℂ) * e u) * (z0 v + (y:ℂ) * e v)
          = A u v * z0 u * z0 v + (y:ℂ) * (A u v * z0 u * e v) + (y:ℂ) * (A u v * e u * z0 v)
            + (y:ℂ) ^ 2 * (A u v * e u * e v) := fun u v => by ring
      unfold bf
      simp only [e1, sum_add_distrib, ← mul_sum]
      have t1 : ∑ u, ∑ v, A u v * z0 u * e v = ∑ v, A k v * z0 v := by
        refine sum_congr rfl fun u _ => ?_
        rw [se (fun v => A u v * z0 u), hs]
      have t2 : ∑ u, ∑ v, A u v * e u * z0 v = ∑ v, A k v * z0 v := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        have : ∀ u, A u v * e u * z0 v = (A u v * z0 v) * e u := fun u => by ring
        simp only [this]
        rw [se (fun u => A u v * z0 v)]
      have t3 : ∑ u, ∑ v, A u v * e u * e v = a := by
        have : ∀ u, ∑ v, A u v * e u * e v = A u k * e u := by
          intro u
          rw [se (fun v => A u v * e u)]
        simp only [this]
        rw [se (fun u => A u k)]
      rw [t1, t2, t3]
      ring
    have l : ∑ u, (z0 u + (y:ℂ) * e u) * Mv A m' u
        = (∑ u, z0 u * Mv A m' u) + (y:ℂ) * Mv A m' k := by
      have e1 : ∀ u, (z0 u + (y:ℂ) * e u) * Mv A m' u
          = z0 u * Mv A m' u + (y:ℂ) * (Mv A m' u * e u) := fun u => by ring
      simp only [e1, sum_add_distrib, ← mul_sum]
      rw [se (fun u => Mv A m' u)]
    have s := split y
    have s' : ∀ u, ((k.insertNth (α := fun _ => ℝ) y w u : ℝ) : ℂ) = z0 u + (y:ℂ) * e u :=
      fun u => congrFun s u
    unfold Eg
    simp only [s']
    rw [b, l]
    simp only [hd, hc]
    ring
  have inner : ∀ m' : Fin (n+1) → ℂ, ∫ y : ℝ, cexp (Eg A m' (k.insertNth y w)) ∂γ
      = ((√(2 * π))⁻¹ : ℝ) * ((π / -(-((1 + a) / 2))) ^ (1 / 2 : ℂ))
          * cexp (d m' + c m' ^ 2 / (2 * (1 + a))) := by
    intro m'
    simp only [form, Complex.exp_add (d m')]
    rw [integral_const_mul, one_d a (c m') are]
    ring
  dsimp only
  rw [inner, inner]
  congr 2
  -- the exponent does not depend on `s`
  have M1 : ∀ u, Mv A (m + Pi.single k s) u = Mv A m u + s * (e u + A u k) := by
    intro u
    have p : ∀ v, (Pi.single k s : Fin (n+1) → ℂ) v = s * e v := fun v => by
      simp [he, Pi.single_apply]
    unfold Mv
    simp only [Pi.add_apply, p, mul_add, sum_add_distrib]
    have : ∑ v, A u v * (s * e v) = s * A u k := by
      rw [← Ae u, mul_sum]
      exact sum_congr rfl fun v _ => by ring
    rw [this]
    ring
  have c1 : c (m + Pi.single k s) = c m + s * (1 + a) := by
    simp only [hc, M1, ha]
    have : e k = 1 := by simp [he]
    rw [this]; ring
  have d1 : d (m + Pi.single k s) = d m - s * c m - s ^ 2 * (1 + a) / 2 := by
    have t1 : ∑ u, z0 u * Mv A (m + Pi.single k s) u
        = (∑ u, z0 u * Mv A m u) + s * ∑ v, A k v * z0 v := by
      have e1 : ∀ u, z0 u * Mv A (m + Pi.single k s) u
          = z0 u * Mv A m u + s * (z0 u * e u) + s * (A k u * z0 u) := by
        intro u
        rw [M1, hs u k]; ring
      simp only [e1, sum_add_distrib, ← mul_sum]
      rw [se (fun u => z0 u), z0k]
      ring
    have t2 : ∑ u, (m + Pi.single k s : Fin (n+1) → ℂ) u * Mv A (m + Pi.single k s) u
        = (∑ u, m u * Mv A m u) + 2 * s * Mv A m k + s ^ 2 * (1 + a) := by
      have p : ∀ v, (m + Pi.single k s : Fin (n+1) → ℂ) v = m v + s * e v := fun v => by
        simp [he, Pi.single_apply]
      have e1 : ∀ u, (m + Pi.single k s : Fin (n+1) → ℂ) u * Mv A (m + Pi.single k s) u
          = m u * Mv A m u + s * (m u * e u) + s * (A k u * m u) + s * (Mv A m u * e u)
            + s ^ 2 * (e u * e u) + s ^ 2 * (A u k * e u) := by
        intro u
        rw [p, M1, hs u k]; ring
      simp only [e1, sum_add_distrib, ← mul_sum]
      rw [se (fun u => m u), se (fun u => Mv A m u), se e, se (fun u => A u k)]
      have : e k = 1 := by simp [he]
      rw [this, ← ha]
      unfold Mv
      ring
    simp only [hd]
    rw [t1, t2]
    simp only [hc]
    ring
  rw [c1, d1]
  have ne : (1 + a) ≠ 0 := fun h => by rw [h] at are; simp at are
  field_simp
  ring

include δ0 δ4 hA hs in
lemma shift (m : Fin N → ℂ) :
    ∫ z, cexp (Eg A m z) ∂(piG N) = ∫ z, cexp (Eg A 0 z) ∂(piG N) := by
  have : ∀ T : Finset (Fin N), ∫ z, cexp (Eg A (fun u => if u ∈ T then m u else 0) z) ∂(piG N)
      = ∫ z, cexp (Eg A 0 z) ∂(piG N) := by
    intro T
    induction T using Finset.induction with
    | empty => simp only [notMem_empty, if_false]; rfl
    | insert k T hk ih =>
      have e : (fun u => if u ∈ insert k T then m u else 0)
          = (fun u => if u ∈ T then m u else 0) + Pi.single k (m k) := by
        funext u
        rcases eq_or_ne u k with rfl | h
        · simp [hk]
        · simp [h]
      rw [e, shift_one δ0 δ4 hA hs, ih]
  have := this univ
  simpa using this

end

end BoundedDegree.Local.Core.Shift
