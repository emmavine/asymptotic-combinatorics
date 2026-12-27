module

public import HamBip.Long.Det

/-!
# The recursion for the integrals
-/

@[expose] public section

namespace HamBip.LongC

open Finset Equiv Matrix

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The permutation which remains when `p` is removed from `σ` and `π σ`, `σ p = z`; it fixes `p`. -/
def ch (π : Perm X) (p z : X) : Perm X := swap p (π z) * π * swap p z

section child
variable {π : Perm X} {p z : X}

theorem ch_p : ch π p z p = p := by
  unfold ch; rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_right]

theorem ch_z (hp : π p ≠ p) (hz : z ≠ p) : ch π p z z = π p := by
  unfold ch
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hp fun e => hz (π.injective e).symm]

theorem ch_q (hp : π p ≠ p) (hz' : π z ≠ p) : ch π p z (π.symm p) = π z := by
  have h1 : π.symm p ≠ p := fun e => hp (by nth_rewrite 1 [← e]; exact π.apply_symm_apply p)
  have h2 : π.symm p ≠ z := fun e => hz' (by rw [← e]; exact π.apply_symm_apply p)
  unfold ch
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2, π.apply_symm_apply, swap_apply_left]

theorem ch_of {s : X} (h1 : s ≠ p) (h2 : s ≠ z) (h3 : s ≠ π.symm p) : ch π p z s = π s := by
  unfold ch
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  refine swap_apply_of_ne_of_ne (fun e => h3 ?_) fun e => h2 (π.injective e)
  rw [← e, π.symm_apply_apply]

theorem ch_fixed (hp : π p = p) (hz : z ≠ p) : ch π p z = π := by
  have h1 : π z ≠ p := fun e => hz (π.injective (e.trans hp.symm))
  ext s
  unfold ch
  rw [Perm.mul_apply, Perm.mul_apply]
  by_cases a : s = p
  · subst a; rw [swap_apply_left, swap_apply_right, hp]
  · by_cases b : s = z
    · subst b; rw [swap_apply_right, hp, swap_apply_left]
    · rw [swap_apply_of_ne_of_ne a b]
      exact swap_apply_of_ne_of_ne (fun e => a (π.injective (e.trans hp.symm))) fun e => b (π.injective e)

end child

/-! ## At a point where the matrix is invertible -/

section point
variable {π : Perm X} {x : ℝ} {R : Matrix X X ℝ} (h1 : Mx π x * R = 1) (h2 : R * Mx π x = 1)
include h1

theorem rowE (s t : X) : (1 - x) * R s t + x * R (π s) t = if s = t then 1 else 0 := by
  rw [← Mx_mul, h1, Matrix.one_apply]

omit h1 in
include h2 in
theorem colE (s t : X) : (1 - x) * R s t + x * R s (π.symm t) = if s = t then 1 else 0 := by
  rw [← mul_Mx, h2, Matrix.one_apply]

omit h1 in
include h2 in
theorem sum_row (s : X) : ∑ t, R s t = 1 := by
  have h := sum_congr rfl fun t (_ : t ∈ univ) => colE h2 s t
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp π.symm fun t => R s t, sum_ite_eq, if_pos (mem_univ _)] at h
  linarith

theorem sum_col (t : X) : ∑ s, R s t = 1 := by
  have h := sum_congr rfl fun s (_ : s ∈ univ) => rowE h1 s t
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp π fun s => R s t, sum_ite_eq', if_pos (mem_univ _)] at h
  linarith

include h2

/-- The determinant of a child. -/
theorem F_child (hx : x ≠ 0) {p z : X} (hp : π p ≠ p) (hz : z ≠ p) (hz' : π z ≠ p) :
    F (ch π p z) x = F π x / x * (1 - x * R p z + (1 - x) * (R z p - R z z - R p p + R p p * R z z - R z p * R p z)) := by
  set q := π.symm p with hq
  have πq : π q = p := π.apply_symm_apply p
  have qp : q ≠ p := fun e => hp (by rw [← e]; exact πq.trans e.symm)
  have qz : q ≠ z := fun e => hz' (by rw [← e]; exact πq)
  set v : Fin 3 → X := ![p, z, q] with hv
  have vinj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp [hv, hz.symm, hz, qp, qp.symm, qz, qz.symm] at e ⊢
  set N := Mx (ch π p z) x * R with hN
  have ent : ∀ s t, N s t = (1 - x) * R s t + x * R (ch π p z s) t := fun s t => Mx_mul _ _ _ _ _
  -- only three rows differ from the identity
  have fac : N = 1 + (Matrix.of fun s (a : Fin 3) => if s = v a then (1 : ℝ) else 0) *
      (Matrix.of fun (a : Fin 3) t => N (v a) t - if v a = t then 1 else 0) := by
    ext s t
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
    by_cases hs : ∃ a, s = v a
    · obtain ⟨a, rfl⟩ := hs
      rw [sum_eq_single a (fun b _ hb => if_neg fun e => hb (vinj e).symm) (fun h => absurd (mem_univ a) h), if_pos rfl]
      ring
    · push Not at hs
      rw [sum_eq_zero fun a _ => if_neg (hs a), add_zero, ent,
        ch_of (show s ≠ p from hs 0) (show s ≠ z from hs 1) (show s ≠ q from hs 2)]
      exact rowE h1 s t
  have dN : N.det = (Matrix.of fun a b : Fin 3 => N (v a) (v b)).det := by
    rw [fac, det_one_add_mul_comm, ← fac]
    congr 1
    ext a b
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (mem_univ _)]
    by_cases ab : a = b
    · subst ab; simp
    · rw [if_neg ab, if_neg fun e => ab (vinj e)]; ring
  -- the entries
  have R1 : ∀ t, N p t = R p t := fun t => by rw [ent, ch_p]; ring
  have R2 : ∀ t, N z t = (1 - x) * (R z t - R p t) + if p = t then 1 else 0 := fun t => by
    have := rowE h1 p t
    rw [ent, ch_z hp hz]; linear_combination this
  have R3 : ∀ t, N q t = (if q = t then 1 else 0) - x * R p t + ((if z = t then 1 else 0) - (1 - x) * R z t) := fun t => by
    have a := rowE h1 q t
    have b := rowE h1 z t
    rw [πq] at a
    rw [ent, ch_q hp hz']; linear_combination a + b
  have c1 : x * R p q = 1 - (1 - x) * R p p := by
    have := colE h2 p p
    rw [if_pos rfl] at this; linear_combination this
  have c2 : x * R z q = -((1 - x) * R z p) := by
    have := colE h2 z p
    rw [if_neg hz] at this; linear_combination this
  have c1' : R p q = (1 - (1 - x) * R p p) / x := by rw [eq_div_iff hx, mul_comm]; exact c1
  have c2' : R z q = -((1 - x) * R z p) / x := by rw [eq_div_iff hx, mul_comm]; exact c2
  have d3 : (Matrix.of fun a b : Fin 3 => N (v a) (v b)).det =
      1 / x * (1 - x * R p z + (1 - x) * (R z p - R z z - R p p + R p p * R z z - R z p * R p z)) := by
    rw [det_fin_three]
    simp only [Matrix.of_apply, hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, R1, R2, R3, if_true,
      if_neg hz, if_neg hz.symm, if_neg qp, if_neg qp.symm, if_neg qz, if_neg qz.symm, c1', c2']
    field_simp
    ring
  have hdR : F π x * R.det = 1 := by rw [F, ← det_mul, h1, det_one]
  have hD : F π x ≠ 0 := left_ne_zero_of_mul (hdR.trans_ne one_ne_zero)
  have : F (ch π p z) x * R.det = N.det := by rw [F, ← det_mul]
  rw [dN, d3] at this
  have hR : R.det = 1 / F π x := by rw [eq_div_iff hD, mul_comm]; exact hdR
  rw [hR] at this
  field_simp at this ⊢
  linear_combination this

/-- The sum over the children, in terms of the resolvent. -/
theorem sum_child (hx : x ≠ 0) {p : X} (hp : π p ≠ p) : ∑ z ∈ univ.filter (fun z => z ≠ p ∧ π z ≠ p), F (ch π p z) x =
    F π x / x * ((Fintype.card X : ℝ) - x + (1 - x) * (1 - R.trace - Fintype.card X * R p p + R p p * R.trace - (R * R) p p) -
      (1 - R p p)) := by
  set φ : X → ℝ := fun z => 1 - x * R p z + (1 - x) * (R z p - R z z - R p p + R p p * R z z - R z p * R p z) with hφ
  set q := π.symm p with hq
  have πq : π q = p := π.apply_symm_apply p
  have qp : q ≠ p := fun e => hp (by rw [← e]; exact πq.trans e.symm)
  have e1 : ∑ z ∈ univ.filter (fun z => z ≠ p ∧ π z ≠ p), F (ch π p z) x = F π x / x * ∑ z ∈ univ.filter (fun z => z ≠ p ∧ π z ≠ p), φ z := by
    rw [mul_sum]
    exact sum_congr rfl fun z hz => F_child h1 h2 hx hp (mem_filter.1 hz).2.1 (mem_filter.1 hz).2.2
  have e2 : (univ.filter fun z => z ≠ p ∧ π z ≠ p) = (univ.erase p).erase q := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    rw [and_comm]
    refine and_congr_left fun _ => not_congr ⟨fun e => ?_, fun e => ?_⟩
    · rw [hq, ← e, π.symm_apply_apply]
    · rw [e]; exact πq
  have e3 : ∑ z ∈ (univ.erase p).erase q, φ z = ∑ z, φ z - φ p - φ q := by
    rw [← add_sum_erase univ φ (mem_univ p), ← add_sum_erase (univ.erase p) φ (mem_erase.2 ⟨qp, mem_univ q⟩)]; ring
  have c1 : x * R p q = 1 - (1 - x) * R p p := by
    have := colE h2 p p
    rw [if_pos rfl] at this; linear_combination this
  have c3 : (1 - x) * R q p = -(x * R p p) := by
    have := rowE h1 q p
    rw [πq, if_neg qp] at this; linear_combination this
  have c4 : (1 - x) * R q q = x * ((1 - x) * R p p) / x := by
    have := rowE h1 q q
    rw [πq, if_pos rfl] at this
    field_simp
    linear_combination this - c1
  have φq : φ q = 0 := by
    have c4' : (1 - x) * R q q = (1 - x) * R p p := by rw [c4]; field_simp
    simp only [hφ]
    linear_combination (-1 - R p p * 0) * c1 + c3 + (R p p - 1) * c4' - R p q * c3 + R p p * c1
  have φp : φ p = 1 - R p p := by simp only [hφ]; ring
  have total : ∑ z, φ z = (Fintype.card X : ℝ) - x + (1 - x) * (1 - R.trace - Fintype.card X * R p p + R p p * R.trace - (R * R) p p) := by
    have r1 := sum_row h2 p
    have r2 := sum_col h1 p
    have r3 : (R * R) p p = ∑ z, R z p * R p z := by rw [Matrix.mul_apply]; exact sum_congr rfl fun z _ => mul_comm _ _
    have r4 : R.trace = ∑ z, R z z := rfl
    simp only [hφ]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, r1, r2, ← r3, ← r4]
    ring
  rw [e1, e2, e3, φq, φp, total]; ring

end point

/-! ## The derivative -/

/-- `P - 1` with the row `p` replaced by `0`. -/
def Qp (π : Perm X) (p : X) : Matrix X X ℝ := Matrix.of fun s t => if s = p then 0 else (pm π - 1) s t

/-- The principal cofactor. -/
def Cf (π : Perm X) (p : X) (x : ℝ) : ℝ := (1 + x • Qp π p).det

theorem Cp_mul (π : Perm X) (p : X) (x : ℝ) (A : Matrix X X ℝ) (s t : X) :
    ((1 + x • Qp π p) * A) s t = if s = p then A p t else (Mx π x * A) s t := by
  have e : ∀ u, (1 + x • Qp π p) s u = if s = p then (1 : Matrix X X ℝ) p u else Mx π x s u := by
    intro u
    unfold Qp Mx
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
    split_ifs with h
    · subst h; simp
    · rfl
  rw [Matrix.mul_apply]
  simp only [e]
  split_ifs with h
  · rw [← Matrix.mul_apply, one_mul]
  · rw [Matrix.mul_apply]

section deriv
variable {π : Perm X} {p : X} {x : ℝ}

theorem Cf_eq {R : Matrix X X ℝ} (h1 : Mx π x * R = 1) : Cf π p x = F π x * R p p := by
  -- `(1 + x Qp) R` is the identity except in the row `p`
  have fac : (1 + x • Qp π p) * R = 1 + (Matrix.of fun s (_ : Unit) => if s = p then (1 : ℝ) else 0) *
      (Matrix.of fun (_ : Unit) t => R p t - if p = t then 1 else 0) := by
    ext s t
    rw [Cp_mul, h1, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, univ_unique, sum_singleton]
    split_ifs <;> simp_all
  have d : ((1 + x • Qp π p) * R).det = R p p := by
    rw [fac, det_one_add_mul_comm, det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (mem_univ _), if_pos rfl]; ring
  have hdR : F π x * R.det = 1 := by rw [F, ← det_mul, h1, det_one]
  rw [det_mul] at d
  have hD : F π x ≠ 0 := left_ne_zero_of_mul (hdR.trans_ne one_ne_zero)
  have : Cf π p x * R.det = R p p := d
  have hR : R.det = 1 / F π x := by rw [eq_div_iff hD, mul_comm]; exact hdR
  rw [hR] at this
  field_simp at this
  linear_combination this

/-- **The derivative of `(1 - x) (C - D)`.** -/
theorem hasDerivAt_main (hp : π p ≠ p) (hx : x ≠ 0) (hF : F π x ≠ 0) (hC : Cf π p x ≠ 0) :
    HasDerivAt (fun y => (1 - y) * (Cf π p y - F π y))
      (((Fintype.card X : ℝ) - 1) * F π x - ∑ z ∈ univ.filter (fun z => z ≠ p ∧ π z ≠ p), F (ch π p z) x) x := by
  set R : Matrix X X ℝ := (Mx π x)⁻¹ with hR
  have h1 : Mx π x * R = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hF)
  have h2 : R * Mx π x = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hF)
  have hCe := Cf_eq (p := p) h1
  have hβ : R p p ≠ 0 := fun e => hC (by rw [hCe, e, mul_zero])
  -- the inverse of `1 + x Qp`
  set S : Matrix X X ℝ := Matrix.of fun s t => R s t - R s p * (R p t - if p = t then 1 else 0) / R p p with hS
  have hS1 : (1 + x • Qp π p) * S = 1 := by
    ext s t
    rw [Cp_mul, Matrix.one_apply]
    split_ifs with a b b
    · simp only [hS, Matrix.of_apply]
      rw [if_pos (a ▸ b)]; field_simp; ring
    · simp only [hS, Matrix.of_apply]
      rw [if_neg (a ▸ b)]; field_simp; ring
    · rw [Mx_mul]
      have r1 := rowE h1 s t
      have r2 := rowE h1 s p
      rw [if_pos b] at r1; rw [if_neg a] at r2
      simp only [hS, Matrix.of_apply]
      field_simp
      linear_combination R p p * r1 - (R p t - if p = t then 1 else 0) * r2
    · rw [Mx_mul]
      have r1 := rowE h1 s t
      have r2 := rowE h1 s p
      rw [if_neg b] at r1; rw [if_neg a] at r2
      simp only [hS, Matrix.of_apply]
      field_simp
      linear_combination R p p * r1 - (R p t - if p = t then 1 else 0) * r2
  have trS : S.trace = R.trace - ((R * R) p p - R p p) / R p p := by
    have e : S.trace = ∑ s, (R s s - (R p s * R s p - if p = s then R p p else 0) / R p p) := by
      refine sum_congr rfl fun s _ => ?_
      change R s s - R s p * (R p s - if p = s then 1 else 0) / R p p = _
      split_ifs with h
      · subst h; ring
      · ring
    rw [e, sum_sub_distrib, ← sum_div, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _), ← Matrix.mul_apply]; rfl
  have dF : HasDerivAt (fun y => F π y) (F π x * (((Fintype.card X : ℝ) - R.trace) / x)) x := hasDerivAt_det (pm π - 1) R hx h1
  have dC : HasDerivAt (fun y => Cf π p y) (Cf π p x * (((Fintype.card X : ℝ) - S.trace) / x)) x := hasDerivAt_det (Qp π p) S hx hS1
  have d1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  refine (d1.mul (dC.sub dF)).congr_deriv ?_
  rw [sum_child h1 h2 hx hp, trS, Pi.sub_apply, hCe]
  field_simp
  ring

/-! ## The recursion for the integrals -/

theorem contDet (Q : Matrix X X ℝ) : Continuous fun x : ℝ => (1 + x • Q).det :=
  Continuous.matrix_det (continuous_const.add (continuous_id.smul continuous_const))

theorem continuous_F (π : Perm X) : Continuous (F π) := contDet _

/-- The zeros of `det (1 + x Q)` are finite in number. -/
theorem finite_zeros (Q : Matrix X X ℝ) : {x : ℝ | (1 + x • Q).det = 0}.Finite := by
  set P : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • Q.map Polynomial.C).det with hP
  have ev : ∀ x : ℝ, P.eval x = (1 + x • Q).det := by
    intro x
    rw [hP, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext s t
    simp [Matrix.one_apply, apply_ite (Polynomial.eval x)]
    ring
  have ne : P ≠ 0 := by
    intro h
    have := ev 0
    rw [h] at this
    simp at this
  refine (P.roots.toFinset.finite_toSet).subset fun x hx => ?_
  rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots ne]
  exact (ev x).trans hx

/-- **The recursion for the integrals.** -/
theorem integral_rec (π : Perm X) (p : X) (hX : 1 ≤ Fintype.card X) :
    ((Fintype.card X : ℝ) - 1) * ∫ x in (0 : ℝ)..1, F π x =
      ∑ z ∈ univ.filter (fun z => z ≠ p ∧ π z ≠ p), ∫ x in (0 : ℝ)..1, F (ch π p z) x := by
  by_cases hp : π p = p
  · have e : (univ.filter fun z => z ≠ p ∧ π z ≠ p) = univ.erase p := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun h => h.1, fun h => ⟨h, fun e => h (π.injective (e.trans hp.symm))⟩⟩
    rw [e, sum_congr rfl fun z hz => by rw [ch_fixed hp (mem_erase.1 hz).1], sum_const, card_erase_of_mem (mem_univ p), card_univ,
      nsmul_eq_mul, Nat.cast_sub hX, Nat.cast_one]
  · set s : Set ℝ := {x | x = 0} ∪ {x | (1 + x • (pm π - 1)).det = 0} ∪ {x | (1 + x • Qp π p).det = 0} with hs
    have fin : s.Finite := ((Set.finite_singleton (0 : ℝ)).union (finite_zeros _)).union (finite_zeros _)
    have cont : Continuous fun x => ((Fintype.card X : ℝ) - 1) * F π x -
        ∑ z ∈ univ.filter (fun z => z ≠ p ∧ π z ≠ p), F (ch π p z) x :=
      (continuous_const.mul (continuous_F π)).sub (continuous_finsetSum _ fun z _ => continuous_F _)
    have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun y => (1 - y) * (Cf π p y - F π y)) _
      (zero_le_one' ℝ) fin.countable
      ((continuous_const.sub continuous_id).mul ((contDet (Qp π p)).sub (continuous_F π))).continuousOn
      (fun x hx => hasDerivAt_main hp (fun e => hx.2 (.inl (.inl e))) (fun e => hx.2 (.inl (.inr e))) fun e => hx.2 (.inr e))
      (cont.intervalIntegrable 0 1)
    have z0 : Cf π p 0 = 1 := by unfold Cf; rw [zero_smul, add_zero, det_one]
    have z1 : F π 0 = 1 := by unfold F Mx; rw [zero_smul, add_zero, det_one]
    have h := h.trans (show (1 - (1 : ℝ)) * (Cf π p 1 - F π 1) - (1 - 0) * (Cf π p 0 - F π 0) = 0 by rw [z0, z1]; ring)
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum] at h
    · linarith
    · exact fun z _ => (continuous_F _).intervalIntegrable 0 1
    · exact (continuous_const.mul (continuous_F π)).intervalIntegrable 0 1
    · exact (continuous_finsetSum _ fun z _ => continuous_F _).intervalIntegrable 0 1

end deriv

end

end HamBip.LongC
