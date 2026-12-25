module

public import BoundedDegree.Local.Core.Price.Shift.Rep

@[expose] public section

/-!
# The identity `I₀ Hc(t,h) = e^{gVh/2} Ξ(g)` and the first derivative in `h`
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree BoundedDegree.Local BoundedDegree.Local.Polymers
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open BoundedDegree.Local.Core.Poly
open BoundedDegree.Local.Core.Price
open BoundedDegree.Local.Boundary (GC)
open Finset Complex MeasureTheory Filter Matrix
open scoped Real Topology Classical

noncomputable section

variable {N : ℕ}

/-! ## The vector algebra -/

lemma dot_mulVec_symm {M : Matrix (Fin N) (Fin N) ℂ} (s : ∀ u v, M u v = M v u) (x y : Fin N → ℂ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  simp only [dotProduct, mulVec, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [s v u]; ring

lemma quad_algebra {B D X S : Matrix (Fin N) (Fin N) ℂ} (V : Fin N → ℂ) (hD : D = diagonal V)
    (sB : ∀ u v, B u v = B v u) (sS : ∀ u v, S u v = S v u) (hS : S = X * B)
    (hX1 : (1 - B * D) * X = 1) (hX2 : X = 1 + S * D) (a h : Fin N → ℂ) :
    X *ᵥ (B *ᵥ a + h) = S *ᵥ a + X *ᵥ h ∧
    (X *ᵥ (B *ᵥ a + h) = (B *ᵥ a + h) + S *ᵥ (D *ᵥ (B *ᵥ a + h))) ∧
    (1/2) * (a ⬝ᵥ (S *ᵥ a)) + (X *ᵥ h) ⬝ᵥ a
        - (1/2) * ((D *ᵥ (B *ᵥ a + h)) ⬝ᵥ (S *ᵥ a + X *ᵥ h))
      = (1/2) * (a ⬝ᵥ (B *ᵥ a)) + h ⬝ᵥ a - (1/2) * ((X *ᵥ h) ⬝ᵥ (D *ᵥ h)) := by
  have p1 : X *ᵥ (B *ᵥ a + h) = S *ᵥ a + X *ᵥ h := by
    rw [mulVec_add, mulVec_mulVec, ← hS]
  have p2 : X *ᵥ (B *ᵥ a + h) = (B *ᵥ a + h) + S *ᵥ (D *ᵥ (B *ᵥ a + h)) := by
    conv_lhs => rw [hX2]
    rw [add_mulVec, one_mulVec, mulVec_mulVec]
  refine ⟨p1, p2, ?_⟩
  set g := X *ᵥ h with hg
  set s := S *ᵥ a with hs
  set b := B *ᵥ a with hb
  have E3 : g = h + B *ᵥ (D *ᵥ g) := by
    have : (1 - B * D) *ᵥ g = h := by rw [hg, mulVec_mulVec, hX1, one_mulVec]
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add.1 this
  have E1 : s = b + B *ᵥ (D *ᵥ s) := by
    have e : (1 - B * D) * S = B := by rw [hS, ← Matrix.mul_assoc, hX1, Matrix.one_mul]
    have : (1 - B * D) *ᵥ s = b := by rw [hs, mulVec_mulVec, e]
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add.1 this
  have E2 : g = h + S *ᵥ (D *ᵥ h) := by
    rw [hg]; conv_lhs => rw [hX2]
    rw [add_mulVec, one_mulVec, mulVec_mulVec]
  have sD : ∀ y w : Fin N → ℂ, (D *ᵥ y) ⬝ᵥ w = y ⬝ᵥ (D *ᵥ w) := by
    intro y w
    simp only [hD, dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun u _ => by ring
  have F1 : B *ᵥ (D *ᵥ s) = s - b := eq_sub_of_add_eq' E1.symm
  have F2 : S *ᵥ (D *ᵥ h) = g - h := eq_sub_of_add_eq' E2.symm
  have F3 : B *ᵥ (D *ᵥ g) = g - h := eq_sub_of_add_eq' E3.symm
  have T1 : b ⬝ᵥ (D *ᵥ s) = a ⬝ᵥ s - a ⬝ᵥ b := by
    rw [dotProduct_comm, hb, dot_mulVec_symm sB, F1, dotProduct_sub]
  have T2 : h ⬝ᵥ (D *ᵥ s) = a ⬝ᵥ g - a ⬝ᵥ h := by
    rw [← sD, hs, dot_mulVec_symm sS, F2, dotProduct_sub]
  have T3 : b ⬝ᵥ (D *ᵥ g) = a ⬝ᵥ g - a ⬝ᵥ h := by
    rw [dotProduct_comm, hb, dot_mulVec_symm sB, F3, dotProduct_sub]
  have T4 : h ⬝ᵥ (D *ᵥ g) = g ⬝ᵥ (D *ᵥ h) := by rw [← sD, dotProduct_comm]
  have total : (D *ᵥ (b + h)) ⬝ᵥ (s + g) = (a ⬝ᵥ s - a ⬝ᵥ b) + (a ⬝ᵥ g - a ⬝ᵥ h)
      + (a ⬝ᵥ g - a ⬝ᵥ h) + g ⬝ᵥ (D *ᵥ h) := by
    rw [sD, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, T1, T2, T3, T4]
    ring
  rw [total, dotProduct_comm g a, dotProduct_comm h a]
  ring

/-! ## The setting -/

structure Set0 (Δ N j a K : ℕ) (T u : ℝ) (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (x : ℝ)
    (d : Fin N → ℝ → ℂ) : Prop where
  b : Price.Base Δ G S j a
  x1 : |x| ≤ 1
  hx : KZones.PS Δ * E0 Δ * |x| ≤ 1 / 2
  hd : Fam G S j a d
  N0 : 0 < N
  norm : SmallNorm j rho0 G Sᶜ
  T1 : 1 ≤ T
  TR : T * R0 Δ ^ 2 ≤ j
  s1 : T * cW Δ * (j:ℝ) ^ (-rho0) ≤ 1 / 2
  s4 : 2 * T * cW Δ * (j:ℝ) ^ (-rho0) ≤ 1 / 4
  K : (N:ℝ) * (T * cW Δ * (j:ℝ) ^ (-rho0)) ^ K ≤ 1
  u0 : 0 < u
  u1 : u ≤ 1
  uk : 4 * u ^ 2 ≤ cK Δ
  um : 72 * Real.exp 4 * (cM Δ * Real.exp (1 / (2 * cK Δ))) * u ≤ 1
  δk : 2 * T * (j:ℝ) ^ (-rho0) ≤ cK Δ / 4
  δu : 9 * (2 * T * (j:ℝ) ^ (-rho0)) ≤ u ^ 2
  β : j * (3 * (T * R0 Δ ^ 2 / j) ^ 2 * (u ^ 6)⁻¹) ≤ 1

def qq (Δ K : ℕ) (T : ℝ) : ℝ := (K * (2 * T * cW Δ) ^ K + 2) * (2 * T)

def WB (Δ : ℕ) : ℝ := Wb (cK Δ / 2) (6 * cM Δ) (K1 (cK Δ) (cM Δ))

section
variable (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (x : ℝ) (d : Fin N → ℝ → ℂ)

def Qm (t : ℂ) (u v : Fin N) : ℂ := Sg G S j (Vv S j a x d) t u v

def Xv (t : ℂ) : Matrix (Fin N) (Fin N) ℂ := Xm G S j (Vv S j a x d) t

def Am (t : ℂ) (u v : Fin N) : ℂ := sg S j a x d u * Qm G S j a x d t u v * sg S j a x d v

def I0 (t : ℂ) : ℂ := ∫ z, cexp (Eg (Am G S j a x d t) 0 z) ∂(piG N)

def XiS (t : ℂ) (g : Fin N → ℂ) : ℂ := XiF (Fm G S j a x d t) (Qm G S j a x d t) g

def DgS (t : ℂ) (w : Fin N) : ℂ := Dg (Fm G S j a x d t) (Qm G S j a x d t) w

def H1 (t : ℂ) (u : Fin N) : ℂ :=
  ∫ φ, Wt G S j a x d t φ * et S j a x d u (φ u) ∂(Measure.pi fun _ => arc)

def Gu (t : ℂ) (u : Fin N) : ℂ := ∑ w, Xv G S j a x d t w u * DgS G S j a x d t w

end

lemma WB1 (Δ : ℕ) : 1 ≤ WB Δ := by
  have κ0 := cK0 Δ
  have M0 := cM0 Δ
  have Cs1 : 1 ≤ Cs (cK Δ / 2) (6 * cM Δ) (K1 (cK Δ) (cM Δ)) := by
    unfold Cs K1
    have : 0 ≤ 432 * Real.exp 3 * (cM Δ * Real.exp (1 / (2 * cK Δ))) := by positivity
    have : 0 ≤ 6 * cM Δ * Real.exp (1 / (2 * (cK Δ / 2))) := by positivity
    linarith
  have C1 : 1 ≤ C4 (cK Δ / 2) (6 * cM Δ) (K1 (cK Δ) (cM Δ)) := by
    unfold C4
    have := Real.one_le_exp zero_le_one
    have := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 4 * Real.exp 1 by linarith) Cs1
    exact this
  unfold WB Wb
  set c := C4 (cK Δ / 2) (6 * cM Δ) (K1 (cK Δ) (cM Δ))
  have h1 : 0 ≤ 40 * (c + c ^ 2 * (Real.exp 4 + Real.exp 2)) := by
    have : 0 ≤ c := zero_le_one.trans C1
    positivity
  have h2 := one_le_mul_of_one_le_of_one_le C1 (Real.one_le_exp (show (0:ℝ) ≤ 3 by norm_num))
  nlinarith

section
variable {Δ j a K : ℕ} {T u : ℝ} {G : SimpleGraph (Fin N)} {S : Finset (Fin N)} {x : ℝ}
  {d : Fin N → ℝ → ℂ} (h : Set0 Δ N j a K T u G S x d) {t : ℂ} (ht : ‖t‖ ≤ T)
include h

lemma Set0.loc : Loc0 Δ j a x := by
  have b' : Price.Base Δ G ∅ j a :=
    { a1 := h.b.a1, aΔ := h.b.aΔ, aj := h.b.aj, Δj := h.b.Δj, reg := h.b.reg
      r2 := fun v _ => by
        have : rdeg G ∅ v = 0 := by unfold rdeg; simp
        omega }
  refine { a1 := h.b.a1, aΔ := h.b.aΔ, aj := h.b.aj, x1 := h.x1, ψ := ?_ }
  have := b'.psi_sub h.x1 h.hx (d := d0 ∅ j a) (Or.inl rfl) ⟨0, h.N0⟩
  have e : psiV ∅ j a x (d0 ∅ j a) ⟨0, h.N0⟩ = psi j a x := by
    unfold psiV obs d0 psi
    simp only [notMem_empty, if_false]
    rfl
  rwa [e] at this

lemma Set0.j0 : 0 < j := by
  have := h.b.a1
  have := h.b.aj
  omega

include ht in
lemma Set0.mat : MatHyp G S j (Vv S j a x d) t T ((j:ℝ) ^ (-rho0)) (cW Δ) K :=
  { reg := h.b.reg, j0 := h.j0, N0 := h.N0, norm := h.norm, T1 := h.T1, W1 := cW1 Δ, t := ht
    V := fun v => Vv_le h.b h.x1 h.hx h.hd v, θ := le_rfl, small := h.s1, K := h.K }

lemma cont_R (t : ℂ) (e : Sym2 (Fin N)) : Continuous ((Fm G S j a x d t).R e) := by
  refine (meas_Rf (GC G S) j a h.loc t e).comp ?_
  exact continuous_pi fun v => continuous_fst.comp (continuous_apply v)

include ht in
lemma Set0.ctx (W : WB Δ * (qq Δ K T * u) ≤ 1) :
    Ctx (Fm G S j a x d t) (Qm G S j a x d t) (cK Δ) (cM Δ) u (3 * (T * R0 Δ ^ 2 / j) ^ 2)
      (2 * T * (j:ℝ) ^ (-rho0)) (qq Δ K T) j := by
  have m := h.mat ht
  have T0 : 0 < T := zero_lt_one.trans_le h.T1
  have j0 : (0:ℝ) < j := by exact_mod_cast h.j0
  have θ0 : (0:ℝ) < (j:ℝ) ^ (-rho0) := Real.rpow_pos_of_pos j0 _
  refine
    { base := fun v => base_site h.b h.x1 h.hx h.hd v
      m1 := fun v => (mom12 h.b h.x1 h.hx h.hd v).1
      m2 := fun v => (mom12 h.b h.x1 h.hx h.hd v).2
      su := { u0 := h.u0, u1 := h.u1, uk := h.uk, um := h.um }
      edge := ?_
      κ0 := cK0 Δ, M0 := cM0 Δ
      δ0 := by positivity
      δk := h.δk, δu := h.δu
      Q := { sym := fun a b => Sg_symm m a b, op := Sg_op m, row := Sg_row m }
      q1 := ?_
      β := h.β
      W := W }
  · refine { α0 := by positivity, meas := fun e => (cont_R h t e).measurable, bd := fun e s => ?_,
             dep := fun e s s' hs => ?_, deg := fun v => ?_ }
    · exact Rf_le (GC G S) j a h.loc ht h.TR e _
    · exact Rf_dep (GC G S) j a t e _ _ fun v hv => by rw [hs v hv]
    · have le : (Fm G S j a x d t).G ≤ G := fun _ _ a => a.1
      exact le_trans (SimpleGraph.degree_le_of_le le) (le_of_eq (by
        rw [← h.b.reg v, Set.ncard_eq_toFinset_card']
        unfold SimpleGraph.degree SimpleGraph.neighborFinset
        congr))
  · have W1 := cW1 Δ
    have : 0 ≤ (K:ℝ) * (2 * T * cW Δ) ^ K := by positivity
    unfold qq
    have h1 := h.T1
    nlinarith

lemma int_wt_bound : IsFiniteMeasure (Measure.pi fun _ : Fin N => arc) := by
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  infer_instance

set_option maxHeartbeats 1000000 in
include ht in
/-- The identity. -/
lemma rep (W : WB Δ * (qq Δ K T * u) ≤ 1) (hh : Fin N → ℂ) :
    I0 G S j a x d t * Hc G S j a x d t hh
      = cexp ((1/2) * ((Xv G S j a x d t *ᵥ hh) ⬝ᵥ (diagonal (Vv S j a x d) *ᵥ hh)))
        * XiS G S j a x d t (Xv G S j a x d t *ᵥ hh) := by
  have m := h.mat ht
  have c := h.ctx ht W
  have hR := cont_R (x := x) (d := d) h t
  set g := Xv G S j a x d t *ᵥ hh with hg
  have iX := Xi0_int c hR (fun _ => 1) continuous_const g zero_le_one fun s => by
    rw [norm_one, one_mul, prod_pow]
    exact one_le_pow₀ (one_le_P (F := Fm G S j a x d t) s)
  have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => arc) (fun _ => γ)
  have : IsFiniteMeasure arc := by unfold arc; infer_instance
  set f : (Fin N → ℝ × ℝ) → ℂ := fun s => 1 * cexp (∑ v, g v * (Fm G S j a x d t).ζ v (s v))
    * fT (Fm G S j a x d t) univ 0 (Qm G S j a x d t) 1 ∅ s with hf
  have e1 : XiS G S j a x d t g = ∫ p, f ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm p)
      ∂((Measure.pi fun _ : Fin N => arc).prod (Measure.pi fun _ : Fin N => γ)) :=
    ((mp.symm _).integral_comp' f).symm
  have i2 : Integrable (fun p => f ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm p))
      ((Measure.pi fun _ : Fin N => arc).prod (Measure.pi fun _ : Fin N => γ)) :=
    (mp.symm _).integrable_comp_of_integrable iX
  rw [e1, integral_prod _ i2]
  have inner : ∀ φ : Fin N → ℝ,
      ∫ z, f ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm (φ, z))
          ∂(Measure.pi fun _ : Fin N => γ)
        = I0 G S j a x d t * cexp (-((1/2) * (g ⬝ᵥ (diagonal (Vv S j a x d) *ᵥ hh))))
          * (Wt G S j a x d t φ * cexp (∑ v, hh v * et S j a x d v (φ v))) := by
    intro φ
    set av : Fin N → ℂ := fun v => et S j a x d v (φ v) with hav
    set σ := sg S j a x d with hσ
    set B := Bt G S j t with hB
    set D := diagonal (Vv S j a x d) with hD
    set X := Xv G S j a x d t with hX
    set Sm := Sg G S j (Vv S j a x d) t with hSm
    have sB : ∀ u v, B u v = B v u := fun u v => by
      have := (BC_herm G S j).apply v u
      simp only [star_trivial] at this
      simp only [hB, Bt, of_apply, this]
    have sS : ∀ u v, Sm u v = Sm v u := fun u v => Sg_symm m u v
    have hX1 : (1 - B * D) * X = 1 :=
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
        (unit_one_sub (nonneg_θ m) m.small (A_op m).1))
    have qa := quad_algebra (B := B) (D := D) (X := X) (S := Sm) (Vv S j a x d) rfl sB sS rfl hX1
      (Xm_eq m) av hh
    obtain ⟨q1, q2, q3⟩ := qa
    set y := B *ᵥ av + hh with hy
    set mv : Fin N → ℂ := fun u => I * σ u * y u with hmv
    have Mvv : ∀ u, Mv (Am G S j a x d t) mv u = I * σ u * (Sm *ᵥ av + g) u := by
      intro u
      rw [hg, ← q1, q2, Pi.add_apply]
      unfold Mv
      have : ∑ v, Am G S j a x d t u v * mv v = I * σ u * (Sm *ᵥ (D *ᵥ y)) u := by
        change _ = I * σ u * ∑ v, Sm u v * (D *ᵥ y) v
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        have e : (D *ᵥ y) v = σ v ^ 2 * y v := by
          rw [hD, mulVec_diagonal, hσ, sg_sq]
        rw [e]
        simp only [Am, Qm, hmv, ← hσ, ← hSm]
        ring
      rw [this]
      simp only [hmv]
      ring
    have mMv : ∑ u, mv u * Mv (Am G S j a x d t) mv u = -((D *ᵥ y) ⬝ᵥ (Sm *ᵥ av + g)) := by
      unfold dotProduct
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun u _ => ?_
      have e : (D *ᵥ y) u = σ u ^ 2 * y u := by rw [hD, mulVec_diagonal, hσ, sg_sq]
      rw [Mvv, e]
      simp only [hmv]
      linear_combination (σ u ^ 2 * y u * (Sm *ᵥ av + g) u) * Complex.I_sq
    set c0 : ℂ := (1/2) * (av ⬝ᵥ (B *ᵥ av)) + hh ⬝ᵥ av - (1/2) * (g ⬝ᵥ (D *ᵥ hh)) with hc0
    set P : ℂ := (∏ v, site S j a x d v (φ v))
      * ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ) with hP
    clear_value c0 P
    have pt : ∀ z : Fin N → ℝ,
        f ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm (φ, z))
          = P * cexp c0 * cexp (Eg (Am G S j a x d t) mv z) := by
      intro z
      have es : (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm (φ, z)
          = fun v => (φ v, z v) := rfl
      rw [es]
      set w : Fin N → ℂ := fun u => σ u * (z u : ℂ) with hw
      have ze_eq : ∀ v, (Fm G S j a x d t).ζ v (φ v, z v) = (av + I • w) v := fun v => by
        simp only [Fm, ze, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, hav, ← hσ]
        ring
      have fil : (Fm G S j a x d t).G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ (univ : Finset (Fin N)))
          = (GC G S).edgeFinset := by
        rw [filter_true_of_mem fun _ _ _ _ => mem_univ _]
        congr
      have quad : ∑ a', ∑ b', Qm G S j a x d t a' b' * (av + I • w) a' * (av + I • w) b'
          = (av + I • w) ⬝ᵥ (Sm *ᵥ (av + I • w)) := by
        unfold dotProduct mulVec dotProduct
        refine sum_congr rfl fun a' _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b' _ => ?_
        simp only [Qm, ← hSm]
        ring
      have expand : (av + I • w) ⬝ᵥ (Sm *ᵥ (av + I • w))
          = av ⬝ᵥ (Sm *ᵥ av) + 2 * I * (w ⬝ᵥ (Sm *ᵥ av)) - w ⬝ᵥ (Sm *ᵥ w) := by
        rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          dot_mulVec_symm sS av w]
        simp only [smul_eq_mul]
        linear_combination (w ⬝ᵥ (Sm *ᵥ w)) * Complex.I_sq
      have lin : ∑ v, g v * (av + I • w) v = g ⬝ᵥ av + I * (g ⬝ᵥ w) := by
        change g ⬝ᵥ (av + I • w) = _
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have bfz : bf (Am G S j a x d t) (fun u => (z u : ℂ)) (fun u => (z u : ℂ)) = w ⬝ᵥ (Sm *ᵥ w) := by
        unfold bf dotProduct mulVec dotProduct
        refine sum_congr rfl fun a' _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b' _ => ?_
        simp only [Am, Qm, hw, ← hσ, ← hSm]
        ring
      have zM : ∑ u, (z u : ℂ) * Mv (Am G S j a x d t) mv u = I * (w ⬝ᵥ (Sm *ᵥ av)) + I * (g ⬝ᵥ w) := by
        rw [dotProduct_comm g w]
        unfold dotProduct
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [Mvv, Pi.add_apply]
        simp only [hw]
        ring
      have key : (∑ v, g v * (av + I • w) v)
            + (1/2) * ((av + I • w) ⬝ᵥ (Sm *ᵥ (av + I • w)))
          = c0 + Eg (Am G S j a x d t) mv z := by
        unfold Eg
        rw [bfz, zM, mMv, lin, expand, ← q3]
        ring
      simp only [hf, fT, Pi.zero_apply, pow_zero, prod_const_one, mul_one, one_mul, prod_empty,
        Pi.one_apply, Complex.ofReal_one]
      simp only [ze_eq, fil, quad]
      have e2 : ∀ v, (Fm G S j a x d t).ρ v (φ v, z v) = site S j a x d v (φ v) := fun _ => rfl
      have e3 : ∀ e, (Fm G S j a x d t).R e (fun v => (φ v, z v)) = Rf (GC G S) j a t e φ := fun _ => rfl
      simp only [e2, e3]
      have ex : cexp (∑ v, g v * (av + I • w) v)
          * cexp ((1/2) * ((av + I • w) ⬝ᵥ (Sm *ᵥ (av + I • w))))
          = cexp c0 * cexp (Eg (Am G S j a x d t) mv z) := by
        rw [← Complex.exp_add, ← Complex.exp_add, key]
      rw [hP]
      linear_combination ((∏ v, site S j a x d v (φ v))
        * ∏ e ∈ (GC G S).edgeFinset, (1 + Rf (GC G S) j a t e φ)) * ex
    simp only [pt]
    rw [integral_const_mul]
    have δ0' : (0:ℝ) ≤ 2 * T * cW Δ * (j:ℝ) ^ (-rho0) := by
      have T0 : 0 ≤ T := zero_le_one.trans h.T1
      have W0 : 0 ≤ cW Δ := zero_le_one.trans (cW1 Δ)
      have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) j) (-rho0)
      positivity
    have Aop : Op (2 * T * cW Δ * (j:ℝ) ^ (-rho0)) (Am G S j a x d t) := by
      intro z
      have so := Sg_op m (fun v => σ v * z v)
      have W0 : 0 ≤ cW Δ := zero_le_one.trans (cW1 Δ)
      have sle : ∀ v, ‖σ v‖ ^ 2 ≤ cW Δ := fun v => sg_le h.b h.x1 h.hx h.hd v
      have e : ∀ u, ∑ v, Am G S j a x d t u v * z v = σ u * ∑ v, Sm u v * (σ v * z v) := by
        intro u
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        simp only [Am, Qm, ← hσ, ← hSm]; ring
      have le1 : ∑ u, ‖∑ v, Am G S j a x d t u v * z v‖ ^ 2
          ≤ cW Δ * ∑ u, ‖∑ v, Sm u v * (σ v * z v)‖ ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun u _ => ?_
        rw [e, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (sle u) (sq_nonneg _)
      have le2 : ∑ v, ‖σ v * z v‖ ^ 2 ≤ cW Δ * ∑ v, ‖z v‖ ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun v _ => ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (sle v) (sq_nonneg _)
      refine le1.trans ((mul_le_mul_of_nonneg_left (so.trans
        (mul_le_mul_of_nonneg_left le2 (sq_nonneg _))) W0).trans (le_of_eq ?_))
      ring
    have As : ∀ u v, Am G S j a x d t u v = Am G S j a x d t v u := fun a' b' => by
      simp only [Am, Qm, Sg_symm m a' b']; ring
    rw [shift δ0' h.s4 Aop As mv]
    have WtP : Wt G S j a x d t φ * cexp (∑ v, hh v * et S j a x d v (φ v))
        = P * cexp ((1/2) * (av ⬝ᵥ (B *ᵥ av)) + hh ⬝ᵥ av) := by
      have q : t / 2 * (∑ a', ∑ b', (BC G S j a' b' : ℂ) * et S j a x d a' (φ a') * et S j a x d b' (φ b'))
          = (1/2) * (av ⬝ᵥ (B *ᵥ av)) := by
        unfold dotProduct mulVec dotProduct
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun a' _ => ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun b' _ => ?_
        simp only [hB, Bt, of_apply, hav]
        ring
      have l : ∑ v, hh v * et S j a x d v (φ v) = hh ⬝ᵥ av := rfl
      unfold Wt
      rw [q, l, Complex.exp_add, hP]
      ring
    have ec : cexp c0 = cexp (-((1/2) * (g ⬝ᵥ (D *ᵥ hh)))) * cexp ((1/2) * (av ⬝ᵥ (B *ᵥ av)) + hh ⬝ᵥ av) := by
      rw [← Complex.exp_add]
      refine congrArg cexp ?_
      rw [hc0]
      ring
    rw [WtP, ec]
    unfold I0
    ring
  simp only [inner]
  rw [integral_const_mul, ← Hc_eq]
  have e : cexp ((1/2) * (g ⬝ᵥ (diagonal (Vv S j a x d) *ᵥ hh)))
      * cexp (-((1/2) * (g ⬝ᵥ (diagonal (Vv S j a x d) *ᵥ hh)))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-(I0 G S j a x d t * Hc G S j a x d t hh)) * e

end

end

end BoundedDegree.Local.Core.Shift
