module

public import HamiltonDecompositions.HamRowOrient
public import Mathlib

/-!
# Fourier inversion on the torus

The colours are `Option W` (`none` is the root of the Laplacian). The sum of the determinants over the balanced
orientations is an integral over `[-π, π]^W`.
-/

@[expose] public section

namespace HamiltonDecompositions.Row

open Finset Equiv MeasureTheory Complex
open scoped Classical Real

noncomputable section

variable {E W : Type*} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W] (c : E → Fin 2 → Option W)

def ind (a : Option W) : W → ℝ := fun j => if a = some j then 1 else 0

def qv (v : E) : W → ℝ := ind (c v 0) - ind (c v 1)

def tv (v : E) : W → ℝ := ind (c v 0) + ind (c v 1)

def pv (v : E) (b : Fin 2) : W → ℝ := if b = 1 then ind (c v 0) else -ind (c v 1)

def Mo (o : E → Fin 2) : Matrix W W ℝ := Matrix.of fun j l => ∑ v, pv c v (o v) j * qv c v l

def phi (v : E) (θ : W → ℝ) : ℝ := (∑ j, qv c v j * θ j) / 2

def xv (v : E) (θ : W → ℝ) (j : W) : ℂ :=
  ((ind (c v 0) j : ℂ) * exp (phi c v θ * I) - (ind (c v 1) j : ℂ) * exp (-(phi c v θ * I))) / 2

def Qf (f : W → E) : Matrix W W ℝ := Matrix.of fun j => qv c (f j)

def injs : Finset (W → E) := univ.filter Function.Injective

def Gf (θ : W → ℝ) : ℂ :=
  ∑ f ∈ injs, ((Qf c f).det : ℂ) * (∏ j, xv c (f j) θ j) *
    ∏ v ∈ univ \ univ.image f, (Real.cos (phi c v θ) : ℂ)

/-- The determinant of a sum of matrices of rank one. -/
theorem det_sum_rankOne {R : Type*} [CommRing R] (p q : E → W → R) :
    (Matrix.of fun j l => ∑ v, p v j * q v l).det
      = ∑ f : W → E, (∏ j, p (f j) j) * (Matrix.of fun j => q (f j)).det := by
  have h : (Matrix.of fun j l => ∑ v, p v j * q v l) = fun j => ∑ v, p v j • q v := by
    funext j l
    rw [Finset.sum_apply]
    rfl
  rw [h]
  change Matrix.detRowAlternating.toMultilinearMap (fun j => ∑ v, p v j • q v) = _
  rw [MultilinearMap.map_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem det_sum_rankOne_inj {R : Type*} [CommRing R] (p q : E → W → R) :
    (Matrix.of fun j l => ∑ v, p v j * q v l).det
      = ∑ f ∈ injs, (∏ j, p (f j) j) * (Matrix.of fun j => q (f j)).det := by
  rw [det_sum_rankOne]
  refine (sum_subset (subset_univ _) fun f _ hf => ?_).symm
  unfold injs at hf
  rw [mem_filter] at hf
  have : ¬Function.Injective f := fun h => hf ⟨mem_univ _, h⟩
  obtain ⟨a, b, e, hne⟩ := Function.not_injective_iff.1 this
  have : (Matrix.of fun j => q (f j)).det = 0 := by
    refine Matrix.det_zero_of_row_eq hne ?_
    funext l
    simp [e]
  rw [this, mul_zero]

theorem det_cast (f : W → E) : (Matrix.of fun j => fun l => (qv c (f j) l : ℂ)).det = ((Qf c f).det : ℂ) := by
  have := RingHom.map_det (algebraMap ℝ ℂ) (Qf c f)
  exact this.symm

theorem prod_fiber {f : W → E} (g : E → W → ℂ) : (∏ v, ∏ j ∈ univ.filter fun j => f j = v, g v j) = ∏ j, g (f j) j := by
  rw [← prod_fiberwise univ f fun j => g (f j) j]
  exact prod_congr rfl fun v _ => prod_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]

/-- The sum over all the orientations. -/
theorem sum_orient (θ : W → ℝ) :
    ∑ o : E → Fin 2, ((Mo c o).det : ℂ) * ∏ v, exp ((if o v = 1 then 1 else -1) * (phi c v θ * I))
      = 2 ^ Fintype.card E * Gf c θ := by
  have hM : ∀ o : E → Fin 2, ((Mo c o).det : ℂ)
      = ∑ f ∈ injs, (∏ j, (pv c (f j) (o (f j)) j : ℂ)) * ((Qf c f).det : ℂ) := by
    intro o
    have h1 : ((Mo c o).det : ℂ)
        = (Matrix.of fun j l => ∑ v, (pv c v (o v) j : ℂ) * (qv c v l : ℂ)).det := by
      have := RingHom.map_det (algebraMap ℝ ℂ) (Mo c o)
      refine this.trans (congrArg _ ?_)
      funext j l
      show ((Mo c o j l : ℝ) : ℂ) = _
      unfold Mo
      push_cast [Matrix.of_apply]
      rfl
    rw [h1, det_sum_rankOne_inj (fun v j => (pv c v (o v) j : ℂ)) fun v l => (qv c v l : ℂ)]
    exact sum_congr rfl fun f _ => by rw [det_cast]
  simp only [hM, sum_mul]
  rw [sum_comm, Gf, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  have hinj : Function.Injective f := (mem_filter.1 hf).2
  set F : E → Fin 2 → ℂ := fun v b => exp ((if b = 1 then 1 else -1) * (phi c v θ * I)) *
    ∏ j ∈ univ.filter fun j => f j = v, (pv c v b j : ℂ) with hF
  have h1 : ∀ o : E → Fin 2, (∏ j, (pv c (f j) (o (f j)) j : ℂ)) * ((Qf c f).det : ℂ) *
      (∏ v, exp ((if o v = 1 then 1 else -1) * (phi c v θ * I))) = ((Qf c f).det : ℂ) * ∏ v, F v (o v) := by
    intro o
    simp only [hF]
    rw [prod_mul_distrib, prod_fiber (fun v j => (pv c v (o v) j : ℂ))]
    ring
  rw [sum_congr rfl fun o _ => h1 o, ← mul_sum, ← Fintype.prod_sum F]
  have h2 : ∀ v, ∑ b, F v b = 2 * ((∏ j ∈ univ.filter fun j => f j = v, xv c v θ j) *
      if v ∈ univ.image f then 1 else (Real.cos (phi c v θ) : ℂ)) := by
    intro v
    rw [Fin.sum_univ_two]
    simp only [hF]
    have e0 : ((if (0 : Fin 2) = 1 then 1 else -1) : ℂ) = -1 := if_neg (by decide)
    simp only [e0, ite_true, neg_one_mul, one_mul]
    split_ifs with hv
    · obtain ⟨j, _, hj⟩ := mem_image.1 hv
      have : (univ.filter fun j' => f j' = v) = {j} := by
        ext j'
        rw [mem_filter, mem_singleton, ← hj]
        exact ⟨fun h => hinj h.2, fun h => ⟨mem_univ _, by rw [h]⟩⟩
      rw [this, prod_singleton, prod_singleton, prod_singleton, mul_one]
      unfold xv pv
      rw [if_neg (by decide : ¬(0 : Fin 2) = 1), if_pos rfl, Pi.neg_apply]
      push_cast
      ring
    · have : (univ.filter fun j => f j = v) = ∅ :=
        filter_eq_empty_iff.2 fun j _ e => hv (mem_image.2 ⟨j, mem_univ _, e⟩)
      rw [this, prod_empty, prod_empty, prod_empty, mul_one, mul_one, one_mul, Complex.ofReal_cos, Complex.cos,
        neg_mul]
      ring
  rw [prod_congr rfl fun v _ => h2 v, prod_mul_distrib, prod_const, card_univ, prod_mul_distrib,
    prod_fiber (fun v j => xv c v θ j)]
  have h3 : (∏ v, if v ∈ univ.image f then 1 else (Real.cos (phi c v θ) : ℂ))
      = ∏ v ∈ univ \ univ.image f, (Real.cos (phi c v θ) : ℂ) := by
    rw [prod_ite, prod_const_one, one_mul]
    refine prod_congr ?_ fun _ _ => rfl
    ext v; simp
  rw [h3]
  ring

/-! ## The indicator of zero -/

def box (W : Type*) (r : ℝ) : Set (W → ℝ) := Set.univ.pi fun _ => Set.Icc (-r) r

theorem isCompact_box (r : ℝ) : IsCompact (box W r) := isCompact_univ_pi fun _ => isCompact_Icc

theorem one_dim (z : ℤ) : (∫ t in Set.Icc (-π) π, exp (t * z * I)) = if z = 0 then (2 * π : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h
    simp [two_mul]
  have hz : (z : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast h) I_ne_zero
  have e : (fun t : ℝ => exp (t * z * I)) = fun t : ℝ => exp (((z : ℂ) * I) * t) := by
    funext t; congr 1; ring
  rw [e, integral_exp_mul_complex hz]
  have : exp (((z : ℂ) * I) * (π : ℝ)) = exp (((z : ℂ) * I) * ((-π : ℝ) : ℂ)) := by
    rw [show ((z : ℂ) * I) * (π : ℝ) = ((z : ℂ) * I) * ((-π : ℝ) : ℂ) + z * (2 * π * I) by push_cast; ring,
      Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [this, sub_self, zero_div]

theorem torus (z : W → ℤ) :
    (∫ θ in box W π, ∏ j, exp (θ j * z j * I)) = if ∀ j, z j = 0 then (2 * π : ℂ) ^ Fintype.card W else 0 := by
  have h : (volume : Measure (W → ℝ)).restrict (box W π)
      = Measure.pi fun _ : W => (volume : Measure ℝ).restrict (Set.Icc (-π) π) := by
    unfold box
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [h, integral_fintype_prod_eq_prod (𝕜 := ℂ) fun j (t : ℝ) => exp (t * z j * I)]
  simp only [one_dim]
  split_ifs with hz
  · rw [prod_congr rfl fun j _ => if_pos (hz j), prod_const, card_univ]
  · push Not at hz
    obtain ⟨j, hj⟩ := hz
    exact prod_eq_zero (mem_univ j) (if_neg hj)

/-! ## The inversion -/

def zed (kc : W → ℕ) (o : E → Fin 2) (j : W) : ℤ := kc j - (deg univ (hd c o) (some j) : ℤ)

variable {c}

theorem sum_sq_zed {kc : W → ℕ} (hk : ∀ j, (∑ v, (ind (c v 0) j + ind (c v 1) j)) = 2 * (kc j : ℝ))
    (o : E → Fin 2) (j : W) :
    ∑ v, (if o v = 1 then (1 : ℝ) else -1) * qv c v j = 2 * (zed c kc o j : ℝ) := by
  have h1 : (deg univ (hd c o) (some j) : ℝ) = ∑ v, ind (hd c o v) j := by
    unfold deg ind
    rw [card_filter]; push_cast; rfl
  have h2 : ∀ v, (if o v = 1 then (1 : ℝ) else -1) * qv c v j
      = (ind (c v 0) j + ind (c v 1) j) - 2 * ind (hd c o v) j := by
    intro v
    unfold hd qv
    rcases fin2_cases (o v) with e | e <;> rw [e]
    · rw [if_neg (by decide : ¬(0 : Fin 2) = 1), Pi.sub_apply]; ring
    · rw [if_pos rfl, Pi.sub_apply]; ring
  rw [sum_congr rfl fun v _ => h2 v, sum_sub_distrib, hk, ← mul_sum, ← h1]
  unfold zed; push_cast; ring

theorem prod_exp_eq {kc : W → ℕ} (hk : ∀ j, (∑ v, (ind (c v 0) j + ind (c v 1) j)) = 2 * (kc j : ℝ))
    (o : E → Fin 2) (θ : W → ℝ) :
    ∏ v, exp ((if o v = 1 then 1 else -1) * (phi c v θ * I)) = ∏ j, exp (θ j * zed c kc o j * I) := by
  have h : ∑ v, (if o v = 1 then (1 : ℝ) else -1) * phi c v θ = ∑ j, θ j * zed c kc o j := by
    have : ∀ v, (if o v = 1 then (1 : ℝ) else -1) * phi c v θ
        = ∑ j, θ j * ((if o v = 1 then (1 : ℝ) else -1) * qv c v j) / 2 := by
      intro v
      unfold phi
      rw [← sum_div, ← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun v _ => this v, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_div, ← mul_sum, sum_sq_zed hk]; ring
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  have := congrArg (fun x : ℝ => (x : ℂ) * I) h
  push_cast at this
  rw [sum_mul, sum_mul] at this
  refine (sum_congr rfl fun v _ => ?_).trans this
  split_ifs <;> push_cast <;> ring

theorem continuous_phi (v : E) : Continuous (phi c v) := by
  unfold phi; fun_prop

theorem continuous_Gf : Continuous (Gf c) := by
  unfold Gf xv
  have h := fun v => continuous_phi (c := c) v
  fun_prop

/-- **Fourier inversion.** -/
theorem sum_bal_integral {kc : W → ℕ} (hk : ∀ j, (∑ v, (ind (c v 0) j + ind (c v 1) j)) = 2 * (kc j : ℝ)) :
    ((∑ o ∈ univ.filter (fun o => ∀ j, zed c kc o j = 0), (Mo c o).det : ℝ) : ℂ) * (2 * π : ℂ) ^ Fintype.card W
      = 2 ^ Fintype.card E * ∫ θ in box W π, Gf c θ := by
  have e : ∀ θ : W → ℝ, 2 ^ Fintype.card E * Gf c θ
      = ∑ o : E → Fin 2, ((Mo c o).det : ℂ) * ∏ j, exp (θ j * zed c kc o j * I) := by
    intro θ
    rw [← sum_orient]
    exact sum_congr rfl fun o _ => by rw [prod_exp_eq hk]
  have e' : (∫ θ in box W π, 2 ^ Fintype.card E * Gf c θ) = ∫ θ in box W π,
      ∑ o : E → Fin 2, ((Mo c o).det : ℂ) * ∏ j, exp (θ j * zed c kc o j * I) := by
    refine setIntegral_congr_fun ?_ fun θ _ => e θ
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  rw [← integral_const_mul, e', integral_finsetSum]
  swap
  · intro o _
    refine (Continuous.continuousOn ?_).integrableOn_compact (isCompact_box π)
    fun_prop
  simp only [integral_const_mul, torus]
  rw [Complex.ofReal_sum, sum_mul, sum_filter]
  refine sum_congr rfl fun o _ => ?_
  split_ifs
  exacts [rfl, (mul_zero _).symm]

/-- The determinant of the Laplacian over `Option W` is the determinant of `Mo`. -/
theorem det_lap {o : E → Fin 2} (hdeg : ∀ j, deg univ (tl c o) (some j) ≠ 0) :
    ((lap univ (tl c o) (hd c o) none).det : ℝ) = (Mo c o).det := by
  set L := lap univ (tl c o) (hd c o) none with hL
  set e : W ⊕ PUnit.{1} ≃ Option W := (Equiv.optionEquivSumPUnit W).symm with he
  have h1 : L.submatrix e e = Matrix.fromBlocks (L.submatrix some some)
      (Matrix.of fun j _ => L (some j) none) 0 1 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · rfl
    · rfl
    · show L none (some b) = 0
      rw [hL, lap_unit (Or.inl rfl)]
      exact Pi.single_eq_of_ne (Option.some_ne_none b) _
    · show L none none = (1 : Matrix PUnit PUnit ℤ) a b
      rw [hL, lap_unit (Or.inl rfl), Pi.single_eq_same]
      rfl
  have h2 : L.det = (L.submatrix some some).det := by
    rw [← Matrix.det_submatrix_equiv_self e, h1, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have h3 : (L.submatrix some some).map (Int.castRingHom ℝ) = Mo c o := by
    ext j l
    show ((L (some j) (some l) : ℤ) : ℝ) = Mo c o j l
    rw [hL, lap_row (by simp) (hdeg j)]
    unfold lrow Mo
    rw [Finset.sum_apply, Int.cast_sum, sum_filter, Matrix.of_apply]
    refine sum_congr rfl fun v _ => ?_
    have key : ∀ x y : Option W, (if x = some j then
        (((Pi.single (some j) 1 - Pi.single y 1 : Option W → ℤ) (some l) : ℤ) : ℝ) else 0) = ind x j * ((if some l = some j then 1 else 0) - (if y = some l then 1 else 0)) := by
      intro x y
      unfold ind
      by_cases h : x = some j
      · rw [if_pos h, if_pos h, one_mul, Pi.sub_apply, Pi.single_apply, Pi.single_apply, Int.cast_sub,
          Int.cast_ite, Int.cast_ite, Int.cast_one, Int.cast_zero]
        congr 1
        exact if_congr eq_comm rfl rfl
      · rw [if_neg h, if_neg h, zero_mul]
    have flip : ∀ a b : Option W, ind b j * ((if some l = some j then (1 : ℝ) else 0) - (if a = some l then 1 else 0))
        = -ind b j * (ind a l - ind b l) := by
      intro a b
      unfold ind
      by_cases h : b = some j
      · have : (if b = some l then (1 : ℝ) else 0) = if some l = some j then 1 else 0 :=
          if_congr (by rw [h]; exact eq_comm) rfl rfl
        rw [if_pos h, this]; ring
      · rw [if_neg h]; ring
    have same : ∀ a b : Option W, ind a j * ((if some l = some j then (1 : ℝ) else 0) - (if b = some l then 1 else 0))
        = ind a j * (ind a l - ind b l) := by
      intro a b
      unfold ind
      by_cases h : a = some j
      · have : (if a = some l then (1 : ℝ) else 0) = if some l = some j then 1 else 0 :=
          if_congr (by rw [h]; exact eq_comm) rfl rfl
        rw [if_pos h, this]
      · rw [if_neg h, zero_mul, zero_mul]
    unfold tl hd pv qv vec
    rw [key, Pi.sub_apply]
    rcases fin2_cases (o v) with e | e <;> rw [e]
    · have r0 : (0 : Fin 2).rev = 1 := rfl
      rw [r0, if_neg (by decide : ¬(0 : Fin 2) = 1), Pi.neg_apply]
      exact flip _ _
    · have r1 : (1 : Fin 2).rev = 0 := rfl
      rw [r1, if_pos rfl]
      exact same _ _
  rw [h2, ← h3]
  exact RingHom.map_det (Int.castRingHom ℝ) _

end

end HamiltonDecompositions.Row
