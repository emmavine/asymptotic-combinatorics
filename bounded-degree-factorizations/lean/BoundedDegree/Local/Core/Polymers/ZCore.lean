module

public import BoundedDegree.Local.Core.Polymers.System

@[expose] public section

/-!
# `zCore : ZCore Δ`: zero-free disc on the kept graph `G[C]`
-/

namespace BoundedDegree.Local.Core.Poly

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree BoundedDegree.Local
  BoundedDegree.Local.Polymers Filter Matrix
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds mem_E'
open BoundedDegree.Local.Boundary (GC)
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {j a Δ : ℕ} {x : ℝ}

/-! ## The shifts and the partition functions -/

/-- `h_t = m Σ_t 1_C`. -/
def hsh (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (x : ℝ) (t : ℂ) (v : Fin N) : ℂ :=
  mm j a x * ∑ u, SmC G S j a x t v u * (ic S u : ℂ)

/-- The partition function on `A`, as a function of `t`. -/
def Zc (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (x : ℝ) (t : ℂ) (A : Finset (Fin N)) : ℂ :=
  ∫ y : Fin N → ℝ × ℝ, (∏ v, rhoS (j := j) (a := a) (x := x) (hsh G S j a x t) v (y v))
    * cexp ((1 / 2) * ∑ u ∈ A, ∑ v ∈ A, SmC G S j a x t u v * zet j a x (y u).1 (y u).2
        * zet j a x (y v).1 (y v).2)
    * ∏ e ∈ (GC G S).edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ A), (1 + Rf (GC G S) j a t e fun v => (y v).1)
    ∂(Measure.pi fun _ => arc.prod γ)

lemma Zc_eq (h : Loc0 Δ j a x) (t : ℂ) (T : ℝ) (ht : ‖t‖ ≤ T) (hT : T * R0 Δ ^ 2 ≤ j)
    (hS : ∃ u, 0 < u ∧ u ≤ 1 ∧ SmallShift Δ u (hsh G S j a x t)) (A : Finset (Fin N)) :
    (DtC (G := GC G S) h t T ht hT hS).Z (SmC G S j a x t) A = Zc G S j a x t A := by
  unfold Sys.Z Sys.T Zc
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Sys.f, DtC, Sys.E, Pi.zero_apply, pow_zero, prod_const_one, mul_one, prod_empty, Pi.one_apply,
    Complex.ofReal_one, one_mul]
  congr!

lemma Zc_zero (h : Loc0 Δ j a x) (A : Finset (Fin N)) : Zc G S j a x 0 A = 1 := by
  unfold Zc
  have s0 : ∀ u v, SmC G S j a x 0 u v = 0 := fun u v => by
    unfold SmC specMat lamC
    exact sum_eq_zero fun k _ => by simp
  have r0 : ∀ e φ, Rf (GC G S) j a 0 e φ = 0 := fun e φ => by
    unfold Rf yy
    split_ifs <;> simp
  have h0 : ∀ v, hsh G S j a x 0 v = 0 := fun v => by
    unfold hsh
    simp [s0]
  have e : ∀ v s, rhoS (j := j) (a := a) (x := x) (hsh G S j a x 0) v s = rho j a x s.1 := by
    intro v s
    unfold rhoS hv
    rw [h0, ff_zero j a h]
    simp
  simp only [s0, r0, e, zero_mul, sum_const_zero, mul_zero, Complex.exp_zero, mul_one, add_zero, prod_const_one]
  exact int_prod_rho h

/-! ## Change of the densities on `S` -/

lemma int_dens_zero (p : ℝ) : ∫ φ, dens p 0 0 φ ∂arc = 1 := by
  have e : ∀ φ : ℝ, dens p 0 0 φ = ((1 / (2 * π) : ℝ) : ℂ) := by
    intro φ
    unfold dens theta
    simp
  have hm : arc.real Set.univ = 2 * π := by
    unfold arc
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
    ring
  simp only [e]
  rw [integral_const, hm, Complex.real_smul, ← Complex.ofReal_mul]
  have : 2 * π * (1 / (2 * π)) = 1 := by
    have := Real.pi_ne_zero
    field_simp
  rw [this, Complex.ofReal_one]

lemma swap_S (S : Finset (Fin N)) (p1 p2 : Fin N → ℝ → ℂ) (agree : ∀ v ∉ S, p1 v = p2 v)
    (i1 : ∀ v ∈ S, ∫ φ, p1 v φ ∂arc = 1) (i2 : ∀ v ∈ S, ∫ φ, p2 v φ ∂arc = 1)
    (M : (Fin N → ℝ) → ℂ) (hM : ∀ x y : Fin N → ℝ, (∀ v ∉ S, x v = y v) → M x = M y) :
    ∫ φ, (∏ v, p1 v (φ v)) * M φ ∂(Measure.pi fun _ => arc)
      = ∫ φ, (∏ v, p2 v (φ v)) * M φ ∂(Measure.pi fun _ => arc) := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  have key : ∀ p : Fin N → ℝ → ℂ, (∀ v ∈ S, ∫ φ, p v φ ∂arc = 1) →
      ∫ φ, (∏ v, p v (φ v)) * M φ ∂(Measure.pi fun _ => arc)
        = ∫ y : {v // v ∉ S} → ℝ, (∏ i : {v // v ∉ S}, p i.1 (y i))
            * M (fun v => if hv : v ∉ S then y ⟨v, hv⟩ else 0) ∂(Measure.pi fun _ => arc) := by
    intro p ip
    have s := split_integral arc p (fun v => v ∉ S) 0 M (fun _ => 1) hM (fun _ _ _ => rfl)
    simp only [mul_one] at s
    rw [s]
    have one : ∫ z : {v // ¬v ∉ S} → ℝ, ∏ i : {v // ¬v ∉ S}, p i.1 (z i) ∂(Measure.pi fun _ => arc) = 1 := by
      rw [integral_fintype_prod_eq_prod (fun i : {v // ¬v ∉ S} => p i.1) (μ := fun _ => arc)]
      exact prod_eq_one fun i _ => ip i.1 (not_not.1 i.2)
    rw [one, mul_one]
  rw [key p1 i1, key p2 i2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) rfl
  rw [agree i.1 i.2]

/-- The integrand of `Ŵ_C`, without the site measures. -/
def Ev (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (t : ℂ) (φ : Fin N → ℝ) : ℂ :=
  cexp (-(t / (2 * N) * (∑ v, xiS S j a φ v) ^ 2))
    * ∏ e ∈ (GC G S).edgeFinset, (1 + t * edgeW (xiS S j a φ) e / j)

lemma Ev_dep (t : ℂ) (φ φ' : Fin N → ℝ) (h : ∀ v ∉ S, φ v = φ' v) : Ev G S j a t φ = Ev G S j a t φ' := by
  have e : xiS S j a φ = xiS S j a φ' := by
    funext v
    unfold xiS
    split_ifs with hv
    · rfl
    · rw [h v hv]
  unfold Ev
  rw [e]

lemma What_rho (h : Loc0 Δ j a x) (t : ℂ) :
    WhatS G S j a x t = ∫ φ, (∏ v, rho j a x (φ v)) * Ev G S j a t φ ∂(Measure.pi fun _ => arc) := by
  set p : Fin N → ℝ → ℂ := fun v => if v ∈ S then dens (a / j) 0 0 else rho j a x with hp
  have e : ∀ φ, WSf G S j a (d0 S j a) t x φ
      = psi j a x ^ Sᶜ.card * ((∏ v, p v (φ v)) * Ev G S j a t φ) := by
    intro φ
    have ps : psi j a (x:ℂ) ^ Sᶜ.card = ∏ v : Fin N, if v ∈ S then 1 else psi j a x := by
      rw [prod_ite, prod_const_one, one_mul, prod_const]
      congr 2
      ext v
      simp
    have ex : cexp (x * (∑ v, xiS S j a φ v)) = ∏ v, cexp (x * xiS S j a φ v) := by
      rw [mul_sum, Complex.exp_sum]
    have site : ∀ v, d0 S j a v (φ v) * cexp (x * xiS S j a φ v)
        = (if v ∈ S then 1 else psi j a (x:ℂ)) * p v (φ v) := by
      intro v
      simp only [d0, xiS, hp]
      split_ifs with hv
      · simp
      · unfold rho Xi
        rw [mul_div_cancel₀ _ (psi_ne h)]
    have sp : (∏ v, d0 S j a v (φ v)) * cexp (x * (∑ v, xiS S j a φ v))
        = psi j a x ^ Sᶜ.card * ∏ v, p v (φ v) := by
      rw [ex, ps, ← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun v _ => site v
    unfold WSf Ev
    rw [sub_eq_add_neg, Complex.exp_add, ← mul_assoc (∏ v, d0 S j a v (φ v)), sp]
    ring
  unfold WhatS WS
  simp only [e]
  rw [integral_const_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (psi_ne h))]
  refine swap_S S p (fun _ => rho j a x) (fun v hv => ?_) (fun v hv => ?_) (fun _ _ => int_rho h) _
    (Ev_dep t)
  · simp [hp, hv]
  · simp only [hp, if_pos hv]
    exact int_dens_zero _

/-! ## The quadratic form of `B_C` -/

lemma quad_BC (j a : ℕ) (φ : Fin N → ℝ) (m : ℂ) :
    ∑ k, (muuC G S j k : ℂ) * (∑ u, (bbC G S j k u : ℂ) * ((Xi j a (φ u) - m) + m * (ic S u : ℂ))) ^ 2
      = 2 * (∑ e ∈ (GC G S).edgeFinset, edgeW (xiS S j a φ) e) / j - (∑ v, xiS S j a φ v) ^ 2 / N := by
  set z : Fin N → ℂ := fun u => (Xi j a (φ u) - m) + m * (ic S u : ℂ) with hz
  set s : Fin N → ℂ := xiS S j a φ with hs
  have q : ∑ k, (muuC G S j k : ℂ) * (∑ u, (bbC G S j k u : ℂ) * z u) ^ 2
      = ∑ u, ∑ v, (BC G S j u v : ℂ) * z u * z v := by
    rw [← specMat_quad (bbC G S j) (fun k => (muuC G S j k : ℂ)) z]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have : specMat (bbC G S j) (fun k => (muuC G S j k : ℂ)) u v = (BC G S j u v : ℂ) := by
      rw [BC_spec]
      unfold specMat
      push_cast
      rfl
    rw [this]
  have pt : ∀ u v, (BC G S j u v : ℂ) * z u * z v
      = ((GC G S).adjMatrix ℝ u v : ℂ) * s u * s v / j - s u * s v / N := by
    intro u v
    by_cases hu : u ∈ S
    · have : s u = 0 := by simp [hs, xiS, hu]
      simp [BC, ic, hu, this]
    by_cases hv : v ∈ S
    · have : s v = 0 := by simp [hs, xiS, hv]
      simp [BC, ic, hv, this]
    have zu : z u = s u := by simp [hz, hs, xiS, ic, hu, Xi]
    have zv : z v = s v := by simp [hz, hs, xiS, ic, hv, Xi]
    have ad : (GC G S).adjMatrix ℝ u v = G.adjMatrix ℝ u v := by
      have : (GC G S).Adj u v ↔ G.Adj u v := ⟨fun h => h.1, fun h => ⟨h, hu, hv⟩⟩
      simp only [SimpleGraph.adjMatrix_apply, this]
    rw [zu, zv, ad]
    simp only [BC, Matrix.of_apply, ic, if_neg hu, if_neg hv, one_mul]
    push_cast; ring
  rw [q]
  simp only [pt, sum_sub_distrib, ← sum_div]
  rw [sum_adj, sq, sum_mul_sum]

/-! ## The identity -/

lemma What_eqC (h : Loc0 Δ j a x) (t : ℂ) (T : ℝ) (ht : ‖t‖ ≤ T) (hT : T * R0 Δ ^ 2 ≤ j)
    (hS : ∃ u, 0 < u ∧ u ≤ 1 ∧ SmallShift Δ u (hsh G S j a x t)) {δ : ℝ} (δ0 : 0 ≤ δ) (δk : δ ≤ kap Δ / 2)
    (hO : Op δ (SmC G S j a x t)) (hsmall : ∀ k, ‖t * VV j a x * muuC G S j k‖ ≤ 1 / 2)
    (hf : ∀ v, ff j a x 0 (hsh G S j a x t v) ≠ 0) :
    WhatS G S j a x t
      = cexp (-(∑ k, Complex.log (1 - t * VV j a x * muuC G S j k)) / 2
          + mm j a x ^ 2 * (∑ u, ∑ v, SmC G S j a x t u v * (ic S u : ℂ) * (ic S v : ℂ)) / 2
          + ∑ v, Complex.log (ff j a x 0 (hsh G S j a x t v))) * Zc G S j a x t univ := by
  set D := DtC (G := GC G S) h t T ht hT hS with hD
  set L := ∑ k, Complex.log (1 - t * VV j a x * muuC G S j k) with hL
  set Sm := SmC G S j a x t with hSm
  set hh := hsh G S j a x t with hhh
  set m := mm j a x with hm
  set Q := ∑ u, ∑ v, Sm u v * (ic S u : ℂ) * (ic S v : ℂ) with hQ
  set U := ∏ v, ff j a x 0 (hh v) with hU
  have U0 : U ≠ 0 := prod_ne_zero_iff.2 fun v _ => hf v
  have expU : cexp (∑ v, Complex.log (ff j a x 0 (hh v))) = U := by
    rw [Complex.exp_sum]
    exact prod_congr rfl fun v _ => Complex.exp_log (hf v)
  have key : Zc G S j a x t univ = U⁻¹ * cexp (-(m ^ 2 * Q / 2)) * cexp (L / 2) * WhatS G S j a x t := by
    rw [What_rho h, ← Zc_eq h t T ht hT hS]
    unfold Sys.Z Sys.T
    have integ := D.integrable_f δ0 δk univ 0 ∅ hO (θ := 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    have mp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => arc) (fun _ => γ)).symm
    have i2 : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        D.f univ 0 Sm 1 ∅ (fun v => (p.1 v, p.2 v)))
        ((Measure.pi fun _ => arc).prod (Measure.pi fun _ => γ)) :=
      (mp.integrable_comp_of_integrable integ)
    have e1 : ∫ s, D.f univ 0 Sm 1 ∅ s ∂(Measure.pi fun _ => D.μ)
        = ∫ p : (Fin N → ℝ) × (Fin N → ℝ), D.f univ 0 Sm 1 ∅ (fun v => (p.1 v, p.2 v))
          ∂((Measure.pi fun _ => arc).prod (Measure.pi fun _ => γ)) :=
      (mp.integral_comp' (D.f univ 0 Sm 1 ∅)).symm
    rw [← hSm, e1, integral_prod _ i2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    set c : ℂ := (∏ v, rho j a x (φ v)) * ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ) with hc
    set η' : Fin N → ℂ := fun v => eta j a x (φ v) + m * (ic S v : ℂ) with hη
    have eE : D.E univ = (GC G S).edgeFinset := by
      ext e
      rw [mem_E']
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => mem_univ _⟩⟩
    have symS : ∀ u v, Sm u v = Sm v u := fun u v => specMat_symm _ _ u v
    have sq : ∀ w : Fin N → ℝ,
        (1 / 2) * ∑ u, ∑ v, Sm u v * (η' u + I * sig j a x * w u) * (η' v + I * sig j a x * w v)
          = m ^ 2 * Q / 2 + (∑ v, hh v * zet j a x (φ v) (w v))
            + (1 / 2) * ∑ u, ∑ v, Sm u v * zet j a x (φ u) (w u) * zet j a x (φ v) (w v) := by
      intro w
      have eq1 : ∀ v, η' v + I * sig j a x * w v = m * (ic S v : ℂ) + zet j a x (φ v) (w v) := by
        intro v; simp only [hη, zet]; ring
      set Z : Fin N → ℂ := fun v => zet j a x (φ v) (w v) with hZ
      have eZ : ∀ v, zet j a x (φ v) (w v) = Z v := fun _ => rfl
      simp only [eq1, eZ]
      have ex : ∀ u v, Sm u v * (m * (ic S u : ℂ) + Z u) * (m * (ic S v : ℂ) + Z v)
          = m ^ 2 * (Sm u v * (ic S u : ℂ) * (ic S v : ℂ)) + m * (Sm u v * (ic S v : ℂ)) * Z u
            + m * (Sm u v * (ic S u : ℂ)) * Z v + Sm u v * Z u * Z v := fun u v => by ring
      simp only [ex, sum_add_distrib]
      have t1 : ∑ u, ∑ v, m ^ 2 * (Sm u v * (ic S u : ℂ) * (ic S v : ℂ)) = m ^ 2 * Q := by
        rw [hQ]; simp only [mul_sum]
      have t2 : ∑ u, ∑ v, m * (Sm u v * (ic S v : ℂ)) * Z u = ∑ v, hh v * Z v := by
        refine sum_congr rfl fun u _ => ?_
        simp only [hhh, hsh, ← hSm, ← hm, mul_sum, sum_mul]
      have t3 : ∑ u, ∑ v, m * (Sm u v * (ic S u : ℂ)) * Z v = ∑ v, hh v * Z v := by
        rw [sum_comm, ← t2]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [symS]
      rw [t1, t2, t3]
      ring
    have ef : ∀ w : Fin N → ℝ, D.f univ 0 Sm 1 ∅ (fun v => (φ v, w v))
        = c * (U⁻¹ * cexp (-(m ^ 2 * Q / 2))) * cexp ((1 / 2) * ∑ u, ∑ v, specMat (bbC G S j)
              (fun k => t * muuC G S j k / (1 - t * VV j a x * muuC G S j k)) u v
            * (η' u + I * sig j a x * w u) * (η' v + I * sig j a x * w v)) := by
      intro w
      have : D.f univ 0 Sm 1 ∅ (fun v => (φ v, w v))
          = (∏ v, rhoS (j := j) (a := a) (x := x) hh v (φ v, w v)) * (∏ v : Fin N, zet j a x (φ v) (w v) ^ (0:ℕ))
            * cexp ((1 / 2) * ∑ u, ∑ v, Sm u v * zet j a x (φ u) (w u) * zet j a x (φ v) (w v))
            * (∏ e ∈ (∅ : Finset (Sym2 (Fin N))), Rf (GC G S) j a t e φ)
            * ∏ e ∈ D.E univ, (1 + ((1:ℝ) : ℂ) * Rf (GC G S) j a t e φ) := rfl
      have pr : ∏ v, rhoS (j := j) (a := a) (x := x) hh v (φ v, w v)
          = (∏ v, rho j a x (φ v)) * cexp (∑ v, hh v * zet j a x (φ v) (w v)) * U⁻¹ := by
        have one : ∀ v, rhoS (j := j) (a := a) (x := x) hh v (φ v, w v)
            = rho j a x (φ v) * cexp (hh v * zet j a x (φ v) (w v)) * (ff j a x 0 (hh v))⁻¹ := by
          intro v
          unfold rhoS hv
          rw [pow_zero, one_mul, div_eq_mul_inv, mul_comm (hh v)]
        simp only [one, prod_mul_distrib, ← Complex.exp_sum, prod_inv_distrib, hU]
      have sm : (fun u v => specMat (bbC G S j)
            (fun k => t * muuC G S j k / (1 - t * VV j a x * muuC G S j k)) u v) = Sm := rfl
      have sm' : ∀ u v, specMat (bbC G S j)
            (fun k => t * muuC G S j k / (1 - t * VV j a x * muuC G S j k)) u v = Sm u v :=
        fun u v => rfl
      simp only [sm']
      rw [this, eE, pr, sq w]
      simp only [pow_zero, prod_const_one, mul_one, prod_empty, Complex.ofReal_one, one_mul, hc]
      rw [Complex.exp_add, Complex.exp_add]
      have cancel : cexp (-(m ^ 2 * Q / 2)) * cexp (m ^ 2 * Q / 2) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      linear_combination (-((∏ v, rho j a x (φ v)) * cexp (∑ v, hh v * zet j a x (φ v) (w v)) * U⁻¹
        * cexp ((1 / 2) * ∑ u, ∑ v, Sm u v * zet j a x (φ u) (w u) * zet j a x (φ v) (w v))
        * ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ))) * cancel
    simp only [ef]
    rw [integral_const_mul, complete_square (bbC G S j) (muuC G S j) t (VV j a x) (sig j a x) (sig_sq j a x)
      hsmall η', ← hL]
    have q : ∑ k, (muuC G S j k : ℂ) * (∑ u, (bbC G S j k u : ℂ) * η' u) ^ 2
        = 2 * (∑ e ∈ (GC G S).edgeFinset, edgeW (xiS S j a φ) e) / j - (∑ v, xiS S j a φ v) ^ 2 / N :=
      quad_BC j a φ m
    rw [q]
    have pR : ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ)
        = (∏ e ∈ (GC G S).edgeFinset, (1 + t * edgeW (xiS S j a φ) e / j))
          * cexp (-(t * (∑ e ∈ (GC G S).edgeFinset, edgeW (xiS S j a φ) e) / j)) := by
      have : ∀ e ∈ (GC G S).edgeFinset, 1 + Rf (GC G S) j a t e φ
          = (1 + t * edgeW (xiS S j a φ) e / j) * cexp (-(t * edgeW (xiS S j a φ) e / j)) := by
        intro e he
        have ew : edgeW (fun v => Xi j a (φ v)) e = edgeW (xiS S j a φ) e := by
          refine prod_congr rfl fun v _ => ?_
          split_ifs with hv
          · have hvS : v ∉ S := by
              rw [SimpleGraph.mem_edgeFinset] at he
              induction e using Sym2.ind with
              | _ p q =>
                rw [SimpleGraph.mem_edgeSet] at he
                rcases Sym2.mem_iff.1 hv with rfl | rfl
                · exact he.2.1
                · exact he.2.2
            simp [xiS, hvS, Xi]
          · rfl
        unfold Rf yy
        rw [if_pos he, ew]
        ring
      rw [prod_congr rfl this, prod_mul_distrib, ← Complex.exp_sum, sum_neg_distrib, ← sum_div, ← mul_sum]
    have ex : cexp (-(t / (2 * N) * (∑ v, xiS S j a φ v) ^ 2))
        = cexp (-(t * (∑ e ∈ (GC G S).edgeFinset, edgeW (xiS S j a φ) e) / j))
          * cexp (t / 2 * (2 * (∑ e ∈ (GC G S).edgeFinset, edgeW (xiS S j a φ) e) / j
              - (∑ v, xiS S j a φ v) ^ 2 / N)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    unfold Ev
    rw [hc, pR, ex]
    ring
  rw [Complex.exp_add, Complex.exp_add, expU, key]
  have c1 : cexp (-L / 2) * cexp (L / 2) = 1 := by
    rw [← Complex.exp_add, show -L / 2 + L / 2 = 0 by ring, Complex.exp_zero]
  have c2 : cexp (m ^ 2 * Q / 2) * cexp (-(m ^ 2 * Q / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have c3 : U * U⁻¹ = 1 := mul_inv_cancel₀ U0
  linear_combination (-(WhatS G S j a x t) * (cexp (m ^ 2 * Q / 2) * cexp (-(m ^ 2 * Q / 2))) * (U * U⁻¹)) * c1
    - (WhatS G S j a x t * (U * U⁻¹)) * c2 - WhatS G S j a x t * c3

/-! ## Holomorphy -/

lemma lin_le (r z : ℝ) {k : ℝ} (k0 : 0 < k) : r * z - k * z ^ 2 ≤ r ^ 2 / (4 * k) := by
  have : 0 ≤ (2 * k * z - r) ^ 2 / (4 * k) := by positivity
  have e : (2 * k * z - r) ^ 2 / (4 * k) = k * z ^ 2 - r * z + r ^ 2 / (4 * k) := by
    field_simp; ring
  linarith

section Proj
variable (h : Loc0 Δ j a x) (t : ℂ) (T : ℝ) (ht : ‖t‖ ≤ T) (hT : T * R0 Δ ^ 2 ≤ j) {hh : Fin N → ℂ}
  (hS : ∃ u, 0 < u ∧ u ≤ 1 ∧ SmallShift Δ u hh)

lemma DtC_κ : (DtC (G := G) h t T ht hT hS).κ = kap Δ / 2 := rfl
lemma DtC_α : (DtC (G := G) h t T ht hT hS).α = 3 * (T * R0 Δ ^ 2 / j) ^ 2 := rfl
lemma DtC_G : (DtC (G := G) h t T ht hT hS).G = G := rfl
lemma DtC_ρ (v : Fin N) (s : ℝ × ℝ) :
    (DtC (G := G) h t T ht hT hS).ρ v s = rhoS (j := j) (a := a) (x := x) hh v s := rfl
lemma DtC_ζ (s : ℝ × ℝ) : (DtC (G := G) h t T ht hT hS).ζ s = zet j a x s.1 s.2 := rfl

end Proj

lemma f_le_of {S' : Type*} [MeasurableSpace S'] (D : Sys (Fin N) S') {δ : ℝ} (hδ : 0 ≤ δ) (δk : δ ≤ D.κ)
    (A : Finset (Fin N)) (n : Fin N → ℕ) (H : Finset (Sym2 (Fin N))) (Q : Fin N → Fin N → ℂ)
    (θ : Sym2 (Fin N) → ℝ) (hQ : Op δ Q) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (y : Fin N → S') (g : S' → ℝ)
    (hg : ∀ v, ‖D.ρ v (y v)‖ * Real.exp (D.κ * ‖D.ζ (y v)‖ ^ 2) ≤ g (y v)) :
    ‖D.f A n Q θ H y‖ ≤ D.Cst A n H * ∏ v, g (y v) := by
  refine (D.norm_f_le' hδ δk A n H Q θ hQ hθ y).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · unfold Sys.dom
    exact prod_le_prod₀ (fun _ _ => by positivity) fun v _ => hg v
  · unfold Sys.Cst
    have := D.hα
    exact mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => by positivity) (pow_nonneg this _))
      (pow_nonneg (by linarith) _)

lemma site_le (h : Loc0 Δ j a x) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1) {hh : Fin N → ℂ}
    (hS : SmallShift Δ u hh) (v : Fin N) (s : ℝ × ℝ) :
    ‖rhoS (j := j) (a := a) (x := x) hh v s‖ * Real.exp (kap Δ / 2 * ‖zet j a x s.1 s.2‖ ^ 2)
      ≤ 2 * Real.exp (1 / kap Δ)
        * (‖rho j a x s.1‖ * Real.exp (kap Δ * ‖zet j a x s.1 s.2‖ ^ 2)) := by
  have kp := kap_pos Δ
  set z := zet j a x s.1 s.2 with hz
  have b : ‖rhoS (j := j) (a := a) (x := x) hh v s‖ ≤ 2 * (‖rho j a x s.1‖ * Real.exp ‖z‖) := by
    have e : rhoS (j := j) (a := a) (x := x) hh v s
        = rho j a x s.1 * cexp (z * hh v) * (ff j a x 0 (hh v))⁻¹ := by
      unfold rhoS hv
      rw [pow_zero, one_mul, div_eq_mul_inv, hz]
    rw [e, norm_mul, norm_mul, mul_comm 2]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (norm_f0_inv h u0 u1 hS v).1 (norm_nonneg _) (by positivity)
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hS.le v).trans u1)
  have q : ‖z‖ + kap Δ / 2 * ‖z‖ ^ 2 ≤ 1 / kap Δ + kap Δ * ‖z‖ ^ 2 := by
    have h2 := lin_le 1 ‖z‖ (half_pos kp)
    have h3 : (1:ℝ) ^ 2 / (4 * (kap Δ / 2)) ≤ 1 / kap Δ := by
      rw [one_pow]
      exact one_div_le_one_div_of_le kp (by linarith)
    linarith
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans ?_
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 q)
    (show 0 ≤ 2 * ‖rho j a x s.1‖ by positivity)
  rw [Real.exp_add, Real.exp_add] at this
  linarith



def CstC (G : SimpleGraph (Fin N)) (κ α : ℝ) (A : Finset (Fin N)) (n : Fin N → ℕ)
    (H : Finset (Sym2 (Fin N))) : ℝ :=
  (∏ v ∈ A, ((n v).factorial * Real.exp (1 / (2 * κ)) : ℝ)) * α ^ H.card
    * (1 + α) ^ (G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ A).card

lemma Cst_eq {S' : Type*} [MeasurableSpace S'] (D : Sys (Fin N) S') (A : Finset (Fin N)) (n : Fin N → ℕ)
    (H : Finset (Sym2 (Fin N))) : D.Cst A n H = CstC D.G D.κ D.α A n H := by
  unfold Sys.Cst CstC Sys.E
  congr!

lemma int_base (h : Loc0 Δ j a x) :
    Integrable (fun s : ℝ × ℝ => ‖rho j a x s.1‖ * Real.exp (kap Δ * ‖zet j a x s.1 s.2‖ ^ 2))
      (arc.prod γ) := by
  have T : 0 * R0 Δ ^ 2 ≤ (j:ℝ) := by rw [zero_mul]; positivity
  exact (Dt (⊥ : SimpleGraph (Fin 1)) j a h 0 0 (by simp) T).int

lemma f0_diff (h : Loc0 Δ j a x) : DifferentiableOn ℂ (fun w => ff j a x 0 w) (Metric.ball 0 2) := by
  have cz : Continuous fun s : ℝ × ℝ => zet j a x s.1 s.2 := by
    have := (cont_eta h).comp (continuous_fst (X := ℝ) (Y := ℝ))
    unfold zet
    exact this.add (by fun_prop)
  have e : (fun w => ff j a x 0 w) = fun w => ∫ s, hv j a x 0 w s ∂(arc.prod γ) := by
    funext w
    exact (hv_int j a h 0 w).2.1.symm
  rw [e]
  have kp := kap_pos Δ
  refine differentiableOn_integral _ (fun s => Real.exp (1 / kap Δ)
    * (‖rho j a x s.1‖ * Real.exp (kap Δ * ‖zet j a x s.1 s.2‖ ^ 2)))
    ((int_base h).const_mul _) (fun w _ => (hv_int j a h 0 w).1.aestronglyMeasurable)
    (fun s => ?_) (fun w hw s => ?_)
  · unfold hv
    exact Differentiable.differentiableOn (by fun_prop)
  · rw [Metric.mem_ball, dist_zero_right] at hw
    unfold hv
    rw [pow_zero, one_mul, norm_mul, ← mul_assoc, mul_comm (Real.exp (1 / kap Δ)), mul_assoc,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))
      (norm_nonneg _)
    rw [norm_mul]
    have h1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg (zet j a x s.1 s.2))
    have h2 := lin_le 2 ‖zet j a x s.1 s.2‖ kp
    have h3 : (2:ℝ) ^ 2 / (4 * kap Δ) = 1 / kap Δ := by
      have := kp.ne'
      field_simp
      ring
    linarith

lemma Zc_diff (h : Loc0 Δ j a x) {T : ℝ} (T0 : 0 ≤ T) (hTR : T * R0 Δ ^ 2 ≤ j) {δ : ℝ} (hδ : 0 ≤ δ)
    (δk : δ ≤ kap Δ / 2) (small_t : ∀ t ∈ Metric.ball (0:ℂ) T, ∀ k, ‖t * VV j a x * muuC G S j k‖ ≤ 1 / 2)
    (opS : ∀ t ∈ Metric.ball (0:ℂ) T, Op δ (SmC G S j a x t))
    {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1)
    (hS : ∀ t ∈ Metric.ball (0:ℂ) T, SmallShift Δ u (hsh G S j a x t)) (A : Finset (Fin N)) :
    DifferentiableOn ℂ (fun t => Zc G S j a x t A) (Metric.ball 0 T) := by
  have kp := kap_pos Δ
  have nb : ∀ t ∈ Metric.ball (0:ℂ) T, ‖t‖ ≤ T := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right] at ht; exact ht.le
  have dlin : ∀ k : Fin N, Differentiable ℂ fun t : ℂ => 1 - t * VV j a x * muuC G S j k := fun k =>
    ((differentiable_id.mul_const _).mul_const _).const_sub _
  have n0T : ‖(0:ℂ)‖ ≤ T := by rw [norm_zero]; exact T0
  have ex : ∀ t ∈ Metric.ball (0:ℂ) T, ∃ u, 0 < u ∧ u ≤ 1 ∧ SmallShift Δ u (hsh G S j a x t) :=
    fun t ht => ⟨u, u0, u1, hS t ht⟩
  set F : ℂ → (Fin N → ℝ × ℝ) → ℂ := fun t y =>
    (∏ v, rhoS (j := j) (a := a) (x := x) (hsh G S j a x t) v (y v))
      * cexp ((1 / 2) * ∑ u ∈ A, ∑ v ∈ A, SmC G S j a x t u v * zet j a x (y u).1 (y u).2
          * zet j a x (y v).1 (y v).2)
      * ∏ e ∈ (GC G S).edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ A),
          (1 + Rf (GC G S) j a t e fun v => (y v).1) with hF
  have Ff : ∀ t (ht : t ∈ Metric.ball (0:ℂ) T),
      F t = (DtC (G := GC G S) h t T (nb t ht) hTR (ex t ht)).f A 0 (SmC G S j a x t) 1 ∅ := by
    intro t ht
    funext y
    simp only [hF, Sys.f, DtC, Sys.E, Pi.zero_apply, pow_zero, prod_const_one, mul_one, prod_empty,
      Pi.one_apply, Complex.ofReal_one, one_mul]
    congr!
  set g : ℝ × ℝ → ℝ := fun s => 2 * Real.exp (1 / kap Δ)
    * (‖rho j a x s.1‖ * Real.exp (kap Δ * ‖zet j a x s.1 s.2‖ ^ 2)) with hg
  have gint : Integrable (fun y : Fin N → ℝ × ℝ => ∏ v, g (y v)) (Measure.pi fun _ => arc.prod γ) :=
    Integrable.fintype_prod (μ := fun _ => arc.prod γ) (f := fun _ s => g s)
      fun _ => (int_base h).const_mul _
  by_cases ball : (0:ℂ) ∈ Metric.ball (0:ℂ) T
  swap
  · intro t ht
    rw [Metric.mem_ball, dist_self] at ball
    rw [Metric.mem_ball] at ht
    exact absurd (lt_of_le_of_lt dist_nonneg ht) ball
  set c : ℝ := CstC (GC G S) (kap Δ / 2) (3 * (T * R0 Δ ^ 2 / j) ^ 2) A 0 ∅ with hc
  have dS : ∀ u v, DifferentiableOn ℂ (fun t => SmC G S j a x t u v) (Metric.ball 0 T) := by
    intro u v
    unfold SmC specMat
    refine DifferentiableOn.fun_sum fun k _ => (DifferentiableOn.mul_const ?_ _).mul_const _
    unfold lamC
    exact (differentiable_id.mul_const _).differentiableOn.fun_div (dlin k).differentiableOn
      fun t ht => one_sub_ne (small_t t ht k)
  have dh : ∀ v, DifferentiableOn ℂ (fun t => hsh G S j a x t v) (Metric.ball 0 T) := by
    intro v
    unfold hsh
    exact (DifferentiableOn.fun_sum fun w _ => (dS v w).mul_const _).const_mul _
  have dU : ∀ v, DifferentiableOn ℂ (fun t => ff j a x 0 (hsh G S j a x t v)) (Metric.ball 0 T) := by
    intro v
    refine (f0_diff h).comp (dh v) fun t ht => ?_
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (((hS t ht).le v).trans u1) one_lt_two
  change DifferentiableOn ℂ (fun t => ∫ y, F t y ∂(Measure.pi fun _ => arc.prod γ)) (Metric.ball 0 T)
  refine differentiableOn_integral _ (fun y => c * ∏ v, g (y v)) (gint.const_mul _)
    (fun t ht => ?_) (fun y => ?_) (fun t ht y => ?_)
  · rw [Ff t ht]
    exact ((DtC (G := GC G S) h t T (nb t ht) hTR (ex t ht)).meas_f ..).aestronglyMeasurable
  · have dR : ∀ e, Differentiable ℂ fun t => Rf (GC G S) j a t e fun v => (y v).1 := by
      intro e
      unfold Rf yy
      split_ifs
      · fun_prop
      · exact differentiable_const _
    have drho : ∀ v, DifferentiableOn ℂ
        (fun t => rhoS (j := j) (a := a) (x := x) (hsh G S j a x t) v (y v)) (Metric.ball 0 T) := by
      intro v
      unfold rhoS hv
      refine DifferentiableOn.fun_div ?_ (dU v) fun t ht => (norm_f0_inv h u0 u1 (hS t ht) v).2
      exact (((dh v).const_mul _).cexp.const_mul _).const_mul _
    simp only [hF]
    refine (DifferentiableOn.mul (DifferentiableOn.fun_finsetProd fun v _ => drho v) (DifferentiableOn.cexp
      (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun u _ => DifferentiableOn.fun_sum
        fun v _ => ((dS u v).mul_const _).mul_const _) _))).mul ?_
    exact DifferentiableOn.fun_finsetProd fun e _ => ((dR e).const_add _).differentiableOn
  · rw [Ff t ht]
    have C : c = (DtC (G := GC G S) h t T (nb t ht) hTR (ex t ht)).Cst A 0 ∅ := by
      rw [Cst_eq, DtC_G, DtC_κ, DtC_α]
    rw [C]
    refine f_le_of _ hδ (by rw [DtC_κ]; exact δk) A 0 ∅ _ _ (opS t ht)
      (fun _ => ⟨zero_le_one, le_rfl⟩) y g fun v => ?_
    rw [DtC_ρ, DtC_κ, DtC_ζ]
    exact site_le h u0 u1 (hS t ht) v (y v)

/-! ## The theorem -/

set_option maxHeartbeats 2000000 in
theorem zCore (Δ : ℕ) : ZCore Δ := by
  obtain ⟨cψ, cψ0, hψ⟩ := norm_psi_sub_one_le Δ
  refine ⟨min cψ 1, lt_min cψ0 one_pos, fun c0 hc0 hc => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 500000 := ⟨_, rfl⟩
  have hτK : tau0 * K < 1 / 4000 := by rw [hK]; norm_num [tau0]
  set C4 : ℝ := 4 * Real.exp 1 * C3s Δ with hC4
  have C30 := C3s_pos Δ
  have C40 : 0 ≤ C4 := by positivity
  set M : ℝ := 10 * (4 * C4 * Real.exp 3 + 2 * C4 + 4 * C4 ^ 2 * (Real.exp 4 + Real.exp 2) + 1) with hM
  have M0 : 0 < M := by positivity
  have K01 := K0_ge Δ
  have K00 : 0 ≤ K0 Δ := by linarith
  have c1pos : (0:ℝ) < 6 * rho0 - tau0 * K - 1 / 4000 := by rw [hK]; norm_num [rho0, tau0]
  have c2pos : (0:ℝ) < rho0 - tau0 - 1 / 4000 := by norm_num [rho0, tau0]
  have ev : ∀ᶠ j : ℕ in atTop, Large Δ K (1 / M) j
      ∧ 36 * (j:ℝ) ^ (-(rho0 - tau0 - 1 / 2000)) ≤ 1
      ∧ K0 Δ * (2 * K * (4 * K0 Δ) ^ K) * (j:ℝ) ^ (-(6 * rho0 - tau0 * K - 1 / 4000)) ≤ 1 / 2
      ∧ K0 Δ * 4 * (j:ℝ) ^ (-(rho0 - tau0 - 1 / 4000)) ≤ 1 / 2 := by
    refine (large Δ K hτK (ε := 1 / M) (by positivity)).and
      ((ev_le 36 (c := rho0 - tau0 - 1 / 2000) (ε := 1) (by norm_num [rho0, tau0]) one_pos).and
        ((ev_le (K0 Δ * (2 * K * (4 * K0 Δ) ^ K)) c1pos (by norm_num)).and
          (ev_le (K0 Δ * 4) c2pos (by norm_num))))
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 ev
  obtain ⟨N0, hN0⟩ := bN_large J0
  refine ⟨K0 Δ + 3, N0, fun N hN j a hR G hG S hcl x hx => ?_⟩
  obtain ⟨hbj, hjN, ha1, haΔ, -, -⟩ := hR
  obtain ⟨L, Ldu, Lh1, Lh2⟩ := hJ0 j (by exact_mod_cast hN0 N hN j hbj)
  have hreg : IsRegular G j := (mem_filter.1 hG).2
  have hnorm := hcl.norm
  have x1 : |x| ≤ 1 := hx.trans (hc.trans (min_le_right _ _))
  have h : Loc0 Δ j a x :=
    { a1 := ha1
      aΔ := haΔ
      aj := by have := L.four; omega
      x1 := x1
      ψ := hψ j a ha1 haΔ (by have := L.four; omega) x (by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans (hc.trans (min_le_left _ _))) }
  have hj := j_pos h
  have hN1 : 0 < N := by omega
  set J : ℝ := (j:ℝ) with hJ
  have J0' : 0 < J := by rw [hJ]; exact_mod_cast hj
  have J1 : 1 ≤ J := by rw [hJ]; exact_mod_cast hj
  have tp : 0 ≤ tau0 := by norm_num [tau0]
  set r : ℝ := J ^ tau0 with hr
  have r1 : 1 ≤ r := Real.one_le_rpow J1 tp
  set T : ℝ := 2 * r with hT
  have T1 : 1 ≤ T := by linarith
  set δ : ℝ := 4 * J ^ (-(rho0 - tau0)) with hδ
  have δ0 : 0 < δ := by have := Real.rpow_pos_of_pos J0' (-(rho0 - tau0)); positivity
  have δk : δ ≤ kap Δ / 8 := L.kap
  have δk' : δ ≤ kap Δ / 2 := by have := kap_pos Δ; linarith
  have δT : 2 * T * J ^ (-rho0) = δ := by
    have e : J ^ (-(rho0 - tau0)) = r * J ^ (-rho0) := by
      rw [hr, ← Real.rpow_add J0']; congr 1; ring
    rw [hδ, hT, e]; ring
  set u : ℝ := J ^ (-(1 / 4000 : ℝ)) with hu
  have u0 : 0 < u := Real.rpow_pos_of_pos J0' _
  have u1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos J1 (by norm_num)
  have upow : ∀ n : ℕ, u ^ n = J ^ (-(1 / 4000 : ℝ) * n) := fun n => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul J0'.le]
  have u2 : u ^ 2 = J ^ (-(1 / 2000 : ℝ)) := by rw [upow]; norm_num
  have hu2 : 4 * C2 Δ * u ^ 2 ≤ 1 := by rw [u2]; exact L.c2
  have δu : 9 * δ ≤ u ^ 2 := by
    have e : J ^ (-(rho0 - tau0)) = J ^ (-(rho0 - tau0 - 1 / 2000)) * u ^ 2 := by
      rw [u2, ← Real.rpow_add J0']; congr 1; ring
    have := mul_le_mul_of_nonneg_right Ldu (sq_nonneg u)
    rw [hδ, e]
    linarith
  have hTR : T * R0 Δ ^ 2 ≤ J := by
    have e : r = J ^ (-(1 - tau0)) * J := by
      conv_rhs => arg 2; rw [← Real.rpow_one J]
      rw [hr, ← Real.rpow_add J0']; congr 1; ring
    have := mul_le_mul_of_nonneg_right L.TR J0'.le
    rw [hT, e]
    linarith
  set β : ℝ := 3 * (T * R0 Δ ^ 2 / J) ^ 2 * (u ^ 6)⁻¹ with hβ
  have β0 : 0 ≤ β := by positivity
  have jβ : J * β ≤ 1 := by
    have e : J * β = 12 * R0 Δ ^ 4 * J ^ (-(1 - 2 * tau0 - 3 / 2000)) := by
      have u6 : (u ^ 6)⁻¹ = J ^ (3 / 2000 : ℝ) := by
        rw [upow, ← Real.rpow_neg J0'.le]; norm_num
      have r2 : r ^ 2 = J ^ (2 * tau0) := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul J0'.le]; congr 1; push_cast; ring
      have e2 : J ^ (-(1 - 2 * tau0 - 3 / 2000)) = J ^ (2 * tau0) * J ^ (3 / 2000 : ℝ) * J⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add J0', ← Real.rpow_add J0']; congr 1; ring
      have J0'' := J0'.ne'
      rw [hβ, u6, e2, ← r2, hT]
      field_simp
      ring
    rw [e]; exact L.jβ
  set θ : ℝ := T * K0 Δ * J ^ (-rho0) with hθ
  have θ0 : 0 ≤ θ := by have := Real.rpow_nonneg J0'.le (-rho0); positivity
  have θρ : θ ≤ J ^ (-(rho0 / 2)) := by
    have e : r * J ^ (-rho0) = J ^ (-(rho0 / 2 - tau0)) * J ^ (-(rho0 / 2)) := by
      rw [hr, ← Real.rpow_add J0', ← Real.rpow_add J0']; congr 1; ring
    have := mul_le_mul_of_nonneg_right L.th (Real.rpow_nonneg J0'.le (-(rho0 / 2)))
    have e' : θ = 2 * K0 Δ * (r * J ^ (-rho0)) := by rw [hθ, hT]; ring
    rw [e', e]
    linarith
  have θ2 : θ ≤ 1 / 2 := θρ.trans L.th2
  have small_t : ∀ t : ℂ, ‖t‖ ≤ T → ∀ k, ‖t * VV j a x * muuC G S j k‖ ≤ 1 / 2 := fun t ht k =>
    (thetaC_le h hnorm ht k).trans θ2
  have opS : ∀ t : ℂ, ‖t‖ ≤ T → Op δ (SmC G S j a x t) := fun t ht =>
    op_spec _ _ fun k => (lamC_le hnorm ht k (small_t t ht k)).trans (le_of_eq δT)
  have T0 : 0 ≤ T := by linarith
  have δ1 : δ ≤ 1 := by
    have k1 : kap Δ ≤ 1 := by
      unfold kap
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (K0 Δ)]
    linarith
  have NθK : (N:ℝ) * θ ^ K ≤ 1 := by
    have m1 : 201 ≤ 250 := by norm_num
    have m2 : rho0 / 2 * (K:ℝ) = ((250:ℕ) : ℝ) := by rw [hK]; norm_num [rho0]
    have := tail_le (δ := 1) J1 (N_le L.big hbj) m1 m2 θ0 θρ zero_le_one le_rfl
    simpa using this
  -- the shifts
  set W : ℝ := K * (2 * T * K0 Δ) ^ K * (2 * J ^ (-(6 * rho0))) + 2 * T * J ^ (-rho0) with hW
  have W0 : 0 ≤ W := by
    have := Real.rpow_nonneg J0'.le (-rho0)
    have := Real.rpow_nonneg J0'.le (-(6 * rho0))
    positivity
  have K0W : K0 Δ * W ≤ u := by
    have rK : r ^ K = J ^ (tau0 * K) := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul J0'.le]
    have p1 : r ^ K * J ^ (-(6 * rho0)) = J ^ (-(6 * rho0 - tau0 * K - 1 / 4000)) * u := by
      rw [rK, hu, ← Real.rpow_add J0', ← Real.rpow_add J0']; congr 1; ring
    have p2 : r * J ^ (-rho0) = J ^ (-(rho0 - tau0 - 1 / 4000)) * u := by
      rw [hr, hu, ← Real.rpow_add J0', ← Real.rpow_add J0']; congr 1; ring
    have e1 : K0 Δ * W = (K0 Δ * (2 * K * (4 * K0 Δ) ^ K) * (r ^ K * J ^ (-(6 * rho0))))
        + K0 Δ * 4 * (r * J ^ (-rho0)) := by
      have e : 2 * T * K0 Δ = 4 * K0 Δ * r := by rw [hT]; ring
      rw [hW, e, mul_pow, hT]
      ring
    have a1 := mul_le_mul_of_nonneg_right Lh1 u0.le
    have a2 := mul_le_mul_of_nonneg_right Lh2 u0.le
    rw [e1, p1, p2]
    nlinarith
  have uM : u ≤ 1 / M := by
    have a2 : u ≤ 1 / M / 2 := L.u
    have : (0:ℝ) ≤ 1 / M := by positivity
    linarith
  have Mu : M * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_left uM M0.le
    rwa [mul_one_div, div_self M0.ne'] at this
  have CC : 12 * C3 Δ ≤ M := by
    have e3 := Real.one_le_exp (show (0:ℝ) ≤ 3 by norm_num)
    have e1 := Real.one_le_exp (zero_le_one' ℝ)
    have s : C3s Δ ≤ C4 := by
      rw [hC4]
      have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 4 * Real.exp 1 by linarith) C30.le
      linarith
    have : C4 ≤ 4 * C4 * Real.exp 3 := by
      have := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 4 * C4 by positivity)
      linarith
    have : 0 ≤ 2 * C4 + 4 * C4 ^ 2 * (Real.exp 4 + Real.exp 2) := by positivity
    change C3s Δ ≤ M
    rw [hM]; linarith
  have c3u : 12 * C3 Δ * u ≤ 1 := (mul_le_mul_of_nonneg_right CC u0.le).trans Mu
  have shift : ∀ t : ℂ, ‖t‖ ≤ T → (∀ v, ‖∑ w, SmC G S j a x t v w * (ic S w : ℂ)‖ ≤ W)
      ∧ SmallShift Δ u (hsh G S j a x t) := by
    intro t ht
    have one : ∀ v, ‖∑ w, SmC G S j a x t v w * (ic S w : ℂ)‖ ≤ W := fun v =>
      SmC_one h hreg hN1 hcl ht T1 K θ0 (fun k => thetaC_le h hnorm ht k) θ2 NθK v
    refine ⟨one, ?_, hu2, ?_⟩
    · intro v
      unfold hsh
      rw [norm_mul]
      have mmK : ‖mm j a x‖ ≤ K0 Δ := by
        refine (mm_le h).trans ?_
        have P0 := (P1_pos Δ).le
        have c1 := C1_ge Δ
        have rc : R0 Δ ≤ C1 Δ := by
          unfold C1
          have := mul_nonneg P0 (R0_nonneg Δ)
          linarith
        have : C1 Δ ≤ C1 Δ ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left (rc.trans this) P0
        unfold K0
        linarith
      exact (mul_le_mul mmK (one v) (norm_nonneg _) K00).trans K0W
    · have := mul_le_mul_of_nonneg_right (show 4 * C3 Δ ≤ 12 * C3 Δ by
        have := C3_pos Δ; linarith) u0.le
      exact this.trans c3u
  have exS : ∀ t : ℂ, ‖t‖ ≤ T → ∃ u, 0 < u ∧ u ≤ 1 ∧ SmallShift Δ u (hsh G S j a x t) :=
    fun t ht => ⟨u, u0, u1, (shift t ht).2⟩
  have f1 : ∀ t : ℂ, ‖t‖ ≤ T → ∀ v, ‖ff j a x 0 (hsh G S j a x t v) - 1‖ ≤ 1 / 2 := by
    intro t ht v
    refine (norm_f0_sub h u0 u1 (shift t ht).2 v).trans ?_
    have u3 : u ^ 3 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
    have := mul_le_mul_of_nonneg_left u3 (C3_pos Δ).le
    linarith
  have fne : ∀ t : ℂ, ‖t‖ ≤ T → ∀ v, ff j a x 0 (hsh G S j a x t v) ≠ 0 := fun t ht v =>
    (norm_f0_inv h u0 u1 (shift t ht).2 v).2
  -- holomorphy
  have sub : Metric.closedBall (0:ℂ) r ⊆ Metric.ball 0 T := Metric.closedBall_subset_ball (by linarith)
  have nb : ∀ t ∈ Metric.ball (0:ℂ) T, ‖t‖ ≤ T := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right] at ht; exact ht.le
  have r0 : r ≠ 0 := by linarith
  have dcl : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 T) → DiffContOnCl ℂ f (Metric.ball 0 r) := by
    intro f hf
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ r0]
    exact hf.mono sub
  have dlin : ∀ k : Fin N, Differentiable ℂ fun t : ℂ => 1 - t * VV j a x * muuC G S j k := fun k =>
    ((differentiable_id.mul_const _).mul_const _).const_sub _
  have dS : ∀ u v, DifferentiableOn ℂ (fun t => SmC G S j a x t u v) (Metric.ball 0 T) := by
    intro u v
    unfold SmC specMat
    refine DifferentiableOn.fun_sum fun k _ => (DifferentiableOn.mul_const ?_ _).mul_const _
    unfold lamC
    exact (differentiable_id.mul_const _).differentiableOn.fun_div (dlin k).differentiableOn
      fun t ht => one_sub_ne (small_t t (nb t ht) k)
  have dZ : ∀ A, DifferentiableOn ℂ (fun t => Zc G S j a x t A) (Metric.ball 0 T) := fun A =>
    Zc_diff h T0 hTR δ0.le δk' (fun t ht => small_t t (nb t ht)) (fun t ht => opS t (nb t ht)) u0 u1
      (fun t ht => (shift t (nb t ht)).2) A
  set g : ℂ → ℂ := fun t => -(∑ k, Complex.log (1 - t * VV j a x * muuC G S j k)) / 2
    + mm j a x ^ 2 * (∑ u, ∑ v, SmC G S j a x t u v * (ic S u : ℂ) * (ic S v : ℂ)) / 2
    + ∑ v, Complex.log (ff j a x 0 (hsh G S j a x t v)) with hg
  set w : ℂ → Finset (Fin N) → ℂ := fun t B => wz (Zc G S j a x t) B with hw
  have dg : DifferentiableOn ℂ g (Metric.ball 0 T) := by
    refine (DifferentiableOn.add ?_ ?_).add ?_
    · refine (DifferentiableOn.fun_sum fun k _ => ?_).fun_neg.div_const _
      refine (dlin k).differentiableOn.clog fun t ht => Or.inl ?_
      have := (Complex.abs_re_le_norm _).trans (small_t t (nb t ht) k)
      rw [abs_le] at this
      rw [Complex.sub_re, Complex.one_re]
      linarith [this.2]
    · exact ((DifferentiableOn.fun_sum fun u _ => DifferentiableOn.fun_sum fun v _ =>
        ((dS u v).mul_const _).mul_const _).const_mul _).div_const _
    · refine DifferentiableOn.fun_sum fun v _ => ?_
      have dh : DifferentiableOn ℂ (fun t => hsh G S j a x t v) (Metric.ball 0 T) := by
        unfold hsh
        exact (DifferentiableOn.fun_sum fun w _ => (dS v w).mul_const _).const_mul _
      have dU : DifferentiableOn ℂ (fun t => ff j a x 0 (hsh G S j a x t v)) (Metric.ball 0 T) := by
        refine (f0_diff h).comp dh fun t ht => ?_
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt (((shift t (nb t ht)).2.le v).trans u1) one_lt_two
      refine dU.clog fun t ht => Or.inl ?_
      have := (Complex.abs_re_le_norm _).trans (f1 t (nb t ht) v)
      rw [abs_le, Complex.sub_re, Complex.one_re] at this
      linarith [this.1]
  have g0 : g 0 = 0 := by
    have s0 : ∀ u v, SmC G S j a x 0 u v = 0 := fun u v => by
      unfold SmC specMat lamC
      exact sum_eq_zero fun k _ => by simp
    have h0 : ∀ v, hsh G S j a x 0 v = 0 := fun v => by
      unfold hsh
      simp [s0]
    simp [hg, s0, h0, ff_zero j a h]
  have dw : ∀ B, DifferentiableOn ℂ (fun t => w t B) (Metric.ball 0 T) := fun B =>
    wz_diff (fun t A => Zc G S j a x t A) dZ B
  have w0 : ∀ B : Finset (Fin N), B.Nonempty → w 0 B = 0 := fun B _ => wz_zero _ (Zc_zero h) B
  have Z0 : ∀ t : ℂ, ‖t‖ ≤ T → Zc G S j a x t ∅ = 1 := by
    intro t ht
    rw [← Zc_eq h t T ht hTR (exS t ht)]
    set D := DtC (G := GC G S) h t T ht hTR (exS t ht) with hD
    have e : ∀ y : Fin N → ℝ × ℝ, D.f ∅ 0 (SmC G S j a x t) 1 ∅ y = ∏ v, D.ρ v (y v) := by
      intro y
      have E0 : D.E ∅ = ∅ := by
        refine eq_empty_of_forall_notMem fun e he => ?_
        have c := ((mem_E' D ∅ e).1 he).2
        induction e using Sym2.ind with
        | _ p q => exact Finset.notMem_empty p (c p (Sym2.mem_mk_left _ _))
      simp [Sys.f, E0]
    unfold Sys.Z Sys.T
    simp only [e]
    rw [integral_fintype_prod_eq_prod D.ρ (μ := fun _ => D.μ)]
    exact prod_eq_one fun v _ => D.one v
  have main : ∀ t : ℂ, ‖t‖ ≤ T → Small (w t) univ ∧ ‖g t‖ ≤ (K0 Δ + 2) * N
      ∧ WhatS G S j a x t = cexp (g t) * gas (w t) univ := by
    intro t htT
    refine ⟨?_, ?_, ?_⟩
    · set D := DtC (G := GC G S) h t T htT hTR (exS t htT) with hD
      have loc : Loc D := fun e y z hyz =>
        Rf_dep (GC G S) j a t e _ _ fun v hv => by rw [hyz v hv]
      have gdeg : ∀ v, (GC G S).degree v ≤ j := by
        intro v
        have d : G.degree v = j := by
          simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using hreg v
        refine le_trans (card_le_card fun w hw => ?_) d.le
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hw.1
      set q : ℝ := (K:ℝ) * (4 * K0 Δ) ^ K * J ^ (tau0 * K) + 1 with hq
      have q0 : 0 ≤ q := by have := Real.rpow_nonneg J0'.le (tau0 * K); positivity
      have row : ∀ y, ∑ v, ‖SmC G S j a x t y v‖ ≤ q := by
        intro y
        refine (SmC_row h hreg hN1 hnorm htT T1 K θ0 (fun k => thetaC_le h hnorm htT k) θ2 y).trans ?_
        rw [← hJ, δT]
        refine add_le_add (le_of_eq ?_) ?_
        · have e : 2 * T * K0 Δ = 4 * K0 Δ * r := by rw [hT]; ring
          have rK : r ^ K = J ^ (tau0 * K) := by
            rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul J0'.le]
          rw [e, mul_pow, rK, mul_assoc]
        · rw [← mul_assoc]
          exact (mul_le_mul NθK δ1 δ0.le zero_le_one).trans_eq (one_mul _)
      set Φ : ℕ → ℝ := fun n => C4 * n.factorial * u ^ (3 - n) with hΦ
      have Φ0' : ∀ n, 0 ≤ Φ n := fun n => by simp only [hΦ]; positivity
      have Φ00 : Φ 0 = C4 * u ^ 3 := by simp [hΦ]
      have Φ11 : Φ 1 = C4 * u ^ 2 := by simp [hΦ]
      have qu : q * u ≤ 1 / M := by
        have e : J ^ (tau0 * K) * u = J ^ (-(1 / 4000 - tau0 * K)) := by
          rw [hu, ← Real.rpow_add J0']; congr 1; ring
        have e' : q * u = (K:ℝ) * (4 * K0 Δ) ^ K * J ^ (-(1 / 4000 - tau0 * K)) + u := by
          rw [hq, ← e]; ring
        rw [e']
        have a1 := L.qu
        have a2 : u ≤ 1 / M / 2 := L.u
        linarith
      have qu0 : 0 ≤ q * u := mul_nonneg q0 u0.le
      have u3 : u ^ 3 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
      have bnd : ∀ c : ℝ, 0 ≤ c → 10 * c ≤ M → c * (1 / M) ≤ 1 / 10 := by
        intro c _ hc'
        rw [mul_one_div, div_le_iff₀ M0]
        linarith
      have P1' : 0 ≤ 4 * C4 * Real.exp 3 := by positivity
      have P2' : 0 ≤ 4 * C4 ^ 2 * (Real.exp 4 + Real.exp 2) := by positivity
      have hb : Bounds D (SmC G S j a x t) δ Φ u⁻¹ q β j := by
        refine { Φ0 := Φ0', a0 := inv_nonneg.2 u0.le, q0 := q0, β0 := β0, step := ?_, row := row,
                 deg := ?_, base := ?_, small := ?_ }
        · intro n
          have key : u ^ (3 - (n + 1)) ≤ u⁻¹ * u ^ (3 - n) := by
            rw [inv_mul_eq_div, le_div_iff₀ u0, ← pow_succ]
            exact pow_le_pow_of_le_one u0.le u1 (by omega)
          have := mul_le_mul_of_nonneg_left key
            (show 0 ≤ C4 * ((n:ℝ) + 1) * n.factorial by positivity)
          simp only [hΦ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          linarith
        · intro y
          show (univ.filter fun v => (GC G S).Adj y v).card ≤ j
          refine le_trans (le_of_eq ?_) (gdeg y)
          rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
        · intro X n Q θ' H lam hv hi
          exact baseC_le h htT hTR (exS t htT) δ0 δk u0 u1 δu (shift t htT).2 gdeg jβ X n hv.n0 Q hv.sym
            hv.op θ' hv.th H hv.hH hi
        · have e1 : 2 * q * u⁻¹ * Φ 1 * Real.exp 3 = 2 * C4 * Real.exp 3 * (q * u) := by
            rw [Φ11]
            have := u0.ne'
            field_simp
          have e2 : 2 * (j:ℝ) * β * Φ 0 * Real.exp 1 = 2 * C4 * Real.exp 1 * ((J * β) * u ^ 3) := by
            rw [Φ00, ← hJ]; ring
          rw [e1, e2]
          have a1 := mul_le_mul_of_nonneg_left qu (show 0 ≤ 2 * C4 * Real.exp 3 by positivity)
          have a2 : (J * β) * u ^ 3 ≤ 1 / M := by
            have := mul_le_mul jβ (u3.trans uM) (by positivity) zero_le_one
            rwa [one_mul] at this
          have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 * C4 * Real.exp 1 by positivity)
          have e13 : Real.exp 1 ≤ Real.exp 3 := Real.exp_le_exp.2 (by norm_num)
          have a4 := mul_le_mul_of_nonneg_left e13 (show 0 ≤ 2 * C4 by positivity)
          have := bnd (2 * C4 * Real.exp 3 + 2 * C4 * Real.exp 1) (by positivity) (by rw [hM]; linarith)
          rw [add_mul] at this
          linarith
      refine small_wz D loc δ0.le δk' (fun y z => specMat_symm _ _ y z) (opS t htT)
        (fun A => Zc G S j a x t A) (fun A => Zc_eq h t T htT hTR (exS t htT) A) (Z0 t htT) hb
        (fun y => ?_) ?_
      · refine (singleC_le h htT hTR (exS t htT) δ0 δk u0 u1 δu (shift t htT).2 _
          (fun y z => specMat_symm _ _ y z) (opS t htT) y).trans ?_
        rw [Φ00, hC4]
        have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have := mul_le_mul_of_nonneg_right this (mul_nonneg C30.le (pow_nonneg u0.le 3))
        linarith
      · have e1 : q * u⁻¹ * Φ 1 * Φ 0 * Real.exp 4 = C4 ^ 2 * Real.exp 4 * ((q * u) * u ^ 3) := by
          rw [Φ11, Φ00]
          have := u0.ne'
          field_simp
        have e2 : (j:ℝ) * β * Φ 0 ^ 2 * Real.exp 2 = C4 ^ 2 * Real.exp 2 * ((J * β) * u ^ 6) := by
          rw [Φ00, ← hJ]; ring
        rw [e1, e2, Φ00]
        have q1 : q * u ≤ 1 := qu.trans (by
          rw [div_le_one M0, hM]; linarith)
        have a1 : (q * u) * u ^ 3 ≤ u := by
          have := mul_le_mul q1 u3 (by positivity) zero_le_one
          rwa [one_mul] at this
        have a2 : (J * β) * u ^ 6 ≤ u := by
          have := mul_le_mul jβ (pow_le_of_le_one u0.le u1 (show 6 ≠ 0 by norm_num)) (by positivity)
            zero_le_one
          rwa [one_mul] at this
        have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ C4 ^ 2 * Real.exp 4 by positivity)
        have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ C4 ^ 2 * Real.exp 2 by positivity)
        have b3 := mul_le_mul_of_nonneg_left u3 (show 0 ≤ 2 * C4 by positivity)
        have c0' : 0 ≤ 2 * C4 + 4 * C4 ^ 2 * (Real.exp 4 + Real.exp 2) := by positivity
        have b4 := mul_le_mul_of_nonneg_left uM c0'
        have := bnd _ c0' (by rw [hM]; linarith)
        linarith
    · have each : ∀ k, ‖Complex.log (1 - t * VV j a x * muuC G S j k)‖ ≤ 1 := by
        intro k
        have z := small_t t htT k
        have := Complex.norm_log_one_add_half_le_self (z := -(t * VV j a x * muuC G S j k)) (by rwa [norm_neg])
        rw [← sub_eq_add_neg, norm_neg] at this
        linarith
      have eachf : ∀ v, ‖Complex.log (ff j a x 0 (hsh G S j a x t v))‖ ≤ 1 := by
        intro v
        have z := f1 t htT v
        have := Complex.norm_log_one_add_half_le_self z
        rw [add_sub_cancel] at this
        linarith
      have nN := Nat.cast_nonneg (α := ℝ) N
      have t1 : ‖-(∑ k, Complex.log (1 - t * VV j a x * muuC G S j k)) / 2‖ ≤ (N:ℝ) / 2 := by
        rw [norm_div, norm_neg, show ‖(2:ℂ)‖ = 2 by norm_num]
        refine div_le_div_of_nonneg_right ?_ zero_le_two
        refine ((norm_sum_le _ _).trans (sum_le_sum fun k _ => each k)).trans (le_of_eq ?_)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have t3 : ‖∑ v, Complex.log (ff j a x 0 (hsh G S j a x t v))‖ ≤ (N:ℝ) := by
        refine ((norm_sum_le _ _).trans (sum_le_sum fun k _ => eachf k)).trans (le_of_eq ?_)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have t2 : ‖mm j a x ^ 2 * (∑ u, ∑ v, SmC G S j a x t u v * (ic S u : ℂ) * (ic S v : ℂ)) / 2‖
          ≤ K0 Δ * N / 2 := by
        have mmK : ‖mm j a x‖ ≤ K0 Δ := by
          refine (mm_le h).trans ?_
          have P0 := (P1_pos Δ).le
          have c1 := C1_ge Δ
          have rc : R0 Δ ≤ C1 Δ := by
            unfold C1
            have := mul_nonneg P0 (R0_nonneg Δ)
            linarith
          have : C1 Δ ≤ C1 Δ ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_left (rc.trans this) P0
          unfold K0
          linarith
        have Qb : ‖∑ u, ∑ v, SmC G S j a x t u v * (ic S u : ℂ) * (ic S v : ℂ)‖ ≤ N * W := by
          have e : ∑ u, ∑ v, SmC G S j a x t u v * (ic S u : ℂ) * (ic S v : ℂ)
              = ∑ u, (ic S u : ℂ) * ∑ v, SmC G S j a x t u v * (ic S v : ℂ) := by
            refine sum_congr rfl fun u _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun v _ => by ring
          rw [e]
          refine (norm_sum_le _ _).trans ?_
          have le : ∀ u, ‖(ic S u : ℂ) * ∑ v, SmC G S j a x t u v * (ic S v : ℂ)‖ ≤ W := by
            intro u
            rw [norm_mul]
            have i1 : ‖(ic S u : ℂ)‖ ≤ 1 := by
              unfold ic; split_ifs <;> simp
            exact (mul_le_mul i1 ((shift t htT).1 u) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          refine (sum_le_sum fun u _ => le u).trans (le_of_eq ?_)
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [norm_div, norm_mul, norm_pow, show ‖(2:ℂ)‖ = 2 by norm_num]
        refine div_le_div_of_nonneg_right ?_ zero_le_two
        have m2 := pow_le_pow_left₀ (norm_nonneg _) mmK 2
        refine (mul_le_mul m2 Qb (norm_nonneg _) (sq_nonneg _)).trans ?_
        have : K0 Δ * W ≤ 1 := K0W.trans u1
        have := mul_le_mul_of_nonneg_left this (mul_nonneg K00 nN)
        nlinarith
      refine (norm_add₃_le).trans ?_
      have := mul_nonneg K00 nN
      linarith
    · rw [gas_wz _ (Z0 t htT)]
      exact What_eqC h t T htT hTR (exS t htT) δ0.le δk' (opS t htT) (small_t t htT) (fne t htT)
  set l := (univ : Finset (Fin N)).toList with hl
  have hln : l.Nodup := nodup_toList _
  have hlf : l.toFinset = univ := toList_toFinset _
  have hll : l.length = N := by rw [hl, length_toList, card_univ, Fintype.card_fin]
  have hsmall : ∀ t ∈ Metric.closedBall (0 : ℂ) r, Small (w t) univ :=
    fun t ht => (main t (nb t (sub ht))).1
  have hsmall' : ∀ t ∈ Metric.ball (0 : ℂ) r, Small (w t) univ :=
    fun t ht => hsmall t (Metric.ball_subset_closedBall ht)
  set F : ℂ → ℂ := fun t => g t + logGas (w t) l with hF
  have rr : Metric.ball (0:ℂ) r ⊆ Metric.ball 0 T := Metric.ball_subset_closedBall.trans sub
  have gd := dcl g dg
  have wd := fun B => dcl _ (dw B)
  have hFd : DiffContOnCl ℂ F (Metric.ball 0 r) := by
    refine ⟨gd.differentiableOn.add
      (differentiableOn_logGas (fun B => (wd B).differentiableOn) hsmall' l hln hlf.subset), ?_⟩
    rw [closure_ball _ r0]
    have hcont : ∀ {f : ℂ → ℂ}, DiffContOnCl ℂ f (Metric.ball 0 r) →
        ContinuousOn f (Metric.closedBall 0 r) := fun hf => by
      have := hf.continuousOn
      rwa [closure_ball _ r0] at this
    exact (hcont gd).add (continuousOn_logGas (fun B => hcont (wd B)) hsmall l hln hlf.subset)
  have hF0 : F 0 = 0 := by rw [hF]; simp [g0, logGas_eq_zero w0]
  refine ⟨F, hFd, hF0, fun t ht => ?_⟩
  obtain ⟨hs, hgt, hWt⟩ := main t (nb t (sub ht))
  obtain ⟨e1, e2⟩ := logGas_spec hs l hln hlf.subset
  refine ⟨?_, ?_⟩
  · rw [hWt, hF]
    simp only
    rw [Complex.exp_add, e1, hlf]
  · rw [hll] at e2
    refine (norm_add_le _ _).trans ?_
    have := Nat.cast_nonneg (α := ℝ) N
    linarith

end

end BoundedDegree.Local.Core.Poly
