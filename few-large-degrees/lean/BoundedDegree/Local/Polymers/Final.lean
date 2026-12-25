module

public import BoundedDegree.Local.Polymers.Main

@[expose] public section

/-!
# `polymerStep : PolymerStep Δ`
-/

namespace BoundedDegree.Local.Polymers

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree.Local Filter Matrix
open scoped Real Classical Topology

noncomputable section

/-! ## Splitting a product integral -/

lemma norm_split_pred {V S : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (s0 : S) (h : V → S → ℂ) (p : V → Prop) [DecidablePred p] (M : (V → S) → ℂ)
    (hM : ∀ x y : V → S, (∀ v, p v → x v = y v) → M x = M y) {C : ℝ} (hC : ∀ x, ‖M x‖ ≤ C)
    (hi : ∀ v, Integrable (h v) μ) :
    ‖∫ x, (∏ v, h v (x v)) * M x ∂(Measure.pi fun _ => μ)‖
      ≤ C * (∏ i : Subtype p, ∫ s, ‖h i s‖ ∂μ) * ∏ i : {v // ¬p v}, ‖∫ s, h i s ∂μ‖ := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => s0)
  have e := split_integral μ h p s0 M (fun _ => 1) hM (fun _ _ _ => rfl)
  simp only [mul_one] at e
  rw [e, norm_mul, integral_fintype_prod_eq_prod (fun (i : {v // ¬p v}) s => h i s) (μ := fun _ => μ),
    norm_prod]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => norm_nonneg _)
  have i1 : Integrable (fun y : Subtype p → S => ∏ i : Subtype p, ‖h i (y i)‖)
      (Measure.pi fun _ => μ) :=
    Integrable.fintype_prod (μ := fun _ => μ) (f := fun (i : Subtype p) s => ‖h i s‖)
      fun i => (hi i).norm
  refine (norm_integral_le_of_norm_le (i1.const_mul C) (Eventually.of_forall fun y => ?_)).trans
    (le_of_eq ?_)
  · rw [norm_mul, norm_prod, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (prod_nonneg fun _ _ => norm_nonneg _)
  · rw [integral_const_mul, integral_fintype_prod_eq_prod (fun (i : Subtype p) s => ‖h i s‖)
      (μ := fun _ => μ)]

lemma norm_split {V S : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] (s0 : S) (h : V → S → ℂ) (W : Finset V) (M : (V → S) → ℂ)
    (hM : ∀ x y : V → S, (∀ v ∈ W, x v = y v) → M x = M y) {C : ℝ} (hC : ∀ x, ‖M x‖ ≤ C)
    (hi : ∀ v, Integrable (h v) μ) :
    ‖∫ x, (∏ v, h v (x v)) * M x ∂(Measure.pi fun _ => μ)‖
      ≤ C * (∏ v ∈ W, ∫ s, ‖h v s‖ ∂μ) * ∏ v ∈ univ \ W, ‖∫ s, h v s ∂μ‖ := by
  refine (norm_split_pred μ s0 h (fun v => v ∈ W) M hM hC hi).trans (le_of_eq ?_)
  rw [← prod_subtype W (fun _ => Iff.rfl) fun v => ∫ s, ‖h v s‖ ∂μ,
    ← prod_subtype (univ \ W) (p := fun v => ¬v ∈ W) (fun v => by simp) fun v => ‖∫ s, h v s ∂μ‖]

/-! ## Inversion of the gas -/

variable {N : ℕ}

def wz (Z : Finset (Fin N) → ℂ) (B : Finset (Fin N)) : ℂ :=
  if h : B.Nonempty then
    Z B - Z (B.erase (B.min' h))
      - ∑ B' ∈ ((B.powerset.filter fun B' => B.min' h ∈ B').erase B).attach, wz Z B'.1 * Z (B \ B'.1)
  else 0
termination_by B.card
decreasing_by
  have h' := mem_erase.1 B'.2
  exact card_lt_card (lt_of_le_of_ne (mem_powerset.1 (mem_filter.1 h'.2).1) h'.1)

lemma wz_eq (Z : Finset (Fin N) → ℂ) {B : Finset (Fin N)} (h : B.Nonempty) :
    wz Z B = Z B - Z (B.erase (B.min' h))
      - ∑ B' ∈ (B.powerset.filter fun B' => B.min' h ∈ B').erase B, wz Z B' * Z (B \ B') := by
  rw [wz, dif_pos h, sum_attach _ (fun B' => wz Z B' * Z (B \ B'))]

lemma gas_empty' (w : Finset (Fin N) → ℂ) : gas w ∅ = 1 := by
  unfold gas
  have : families (∅ : Finset (Fin N)) = {∅} := by
    ext P
    rw [mem_families, mem_singleton]
    constructor
    · rintro ⟨h, _⟩
      refine eq_empty_of_forall_notMem fun B hB => ?_
      exact (h B hB).1 (subset_empty.1 (h B hB).2)
    · rintro rfl; simp
  rw [this]; simp

lemma gas_wz (Z : Finset (Fin N) → ℂ) (Z0 : Z ∅ = 1) (A : Finset (Fin N)) : gas (wz Z) A = Z A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [gas_empty', Z0]
    set a := A.min' hA with ha
    have am : a ∈ A := A.min'_mem hA
    have AF : A ∈ A.powerset.filter (fun B => a ∈ B) := mem_filter.2 ⟨mem_powerset_self _, am⟩
    rw [gas_recursion _ am, ih _ (erase_ssubset am), ← add_sum_erase _ _ AF, Finset.sdiff_self]
    have : ∑ B ∈ (A.powerset.filter fun B => a ∈ B).erase A, wz Z B * gas (wz Z) (A \ B)
        = ∑ B ∈ (A.powerset.filter fun B => a ∈ B).erase A, wz Z B * Z (A \ B) := by
      refine sum_congr rfl fun B hB => ?_
      have aB := (mem_filter.1 (mem_of_mem_erase hB)).2
      rw [ih _ (sdiff_ssubset (mem_powerset.1 (mem_filter.1 (mem_of_mem_erase hB)).1) ⟨a, aB⟩)]
    rw [this, gas_empty', mul_one, wz_eq Z hA]
    ring

/-- The weights are the rooted clusters, for any root. -/
lemma wz_unique (Z : Finset (Fin N) → ℂ) (Z0 : Z ∅ = 1) (KK : Finset (Fin N) → Fin N → ℂ)
    (hd : ∀ A x, x ∈ A → Z A = ∑ B ∈ A.powerset.filter (fun B => {x} ⊆ B), KK B x * Z (A \ B))
    (A : Finset (Fin N)) : ∀ x ∈ A, wz Z A = KK A x - if A = {x} then 1 else 0 := by
  induction A using Finset.strongInduction with
  | H A ih =>
    intro x xA
    set F := A.powerset.filter (fun B => x ∈ B) with hF
    have AF : A ∈ F := mem_filter.2 ⟨mem_powerset_self _, xA⟩
    have xF : {x} ∈ F := mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 xA), mem_singleton_self _⟩
    have h1 : Z A = Z (A.erase x) + ∑ B ∈ F, wz Z B * Z (A \ B) := by
      have := gas_recursion (wz Z) xA
      simpa only [gas_wz Z Z0] using this
    have h2 : Z A = Z (A.erase x) + ∑ B ∈ F, (KK B x - if B = {x} then 1 else 0) * Z (A \ B) := by
      have e : A.powerset.filter (fun B => {x} ⊆ B) = F := by
        rw [hF]; exact filter_congr fun B _ => singleton_subset_iff
      simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq' F, if_pos xF,
        sdiff_singleton_eq_erase]
      rw [hd A x xA, e]
      ring
    have h3 := h1.symm.trans h2
    rw [add_right_inj, ← add_sum_erase _ _ AF, ← add_sum_erase _ _ AF, Finset.sdiff_self,
      Z0, mul_one, mul_one] at h3
    have h4 : ∑ B ∈ F.erase A, wz Z B * Z (A \ B)
        = ∑ B ∈ F.erase A, (KK B x - if B = {x} then 1 else 0) * Z (A \ B) := by
      refine sum_congr rfl fun B hB => ?_
      have hB' := mem_filter.1 (mem_of_mem_erase hB)
      rw [ih B (lt_of_le_of_ne (mem_powerset.1 hB'.1) (ne_of_mem_erase hB)) x hB'.2]
    rw [h4] at h3
    exact add_right_cancel h3

lemma wz_diff (Z : ℂ → Finset (Fin N) → ℂ) {U : Set ℂ} (hZ : ∀ A, DifferentiableOn ℂ (fun t => Z t A) U)
    (B : Finset (Fin N)) : DifferentiableOn ℂ (fun t => wz (Z t) B) U := by
  induction B using Finset.strongInduction with
  | H B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · have : (fun t => wz (Z t) (∅ : Finset (Fin N))) = fun _ => 0 := by
        funext t; rw [wz, dif_neg Finset.not_nonempty_empty]
      rw [this]; exact differentiableOn_const _
    simp only [wz_eq _ hB]
    refine ((hZ _).sub (hZ _)).sub (DifferentiableOn.fun_sum fun B' hB' => ?_)
    have h' := mem_erase.1 hB'
    exact (ih _ (lt_of_le_of_ne (mem_powerset.1 (mem_filter.1 h'.2).1) h'.1)).mul (hZ _)

lemma wz_zero (Z : Finset (Fin N) → ℂ) (hZ : ∀ A, Z A = 1) (B : Finset (Fin N)) : wz Z B = 0 := by
  induction B using Finset.strongInduction with
  | H B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · rw [wz, dif_neg Finset.not_nonempty_empty]
    rw [wz_eq _ hB, hZ, hZ, sum_eq_zero, sub_self, sub_zero]
    intro B' hB'
    have h' := mem_erase.1 hB'
    rw [ih _ (lt_of_le_of_ne (mem_powerset.1 (mem_filter.1 h'.2).1) h'.1), zero_mul]

/-! ## The Gaussian representation of `T` -/

variable (G : SimpleGraph (Fin N)) (j a : ℕ) {Δ : ℕ} {x : ℝ}

abbrev πy (N : ℕ) : Measure (Fin N × Fin 2 → ℝ) := Measure.pi fun _ => γ

def hv (j a : ℕ) (x : ℝ) (n : ℕ) (w : ℂ) (s : ℝ × ℝ) : ℂ :=
  rho j a x s.1 * (zet j a x s.1 s.2 ^ n * cexp (zet j a x s.1 s.2 * w))

lemma hv_int (h : Loc0 Δ j a x) (n : ℕ) (w : ℂ) :
    Integrable (hv j a x n w) (arc.prod γ) ∧ (∫ s, hv j a x n w s ∂(arc.prod γ)) = ff j a x n w ∧
      (∫ s, ‖hv j a x n w s‖ ∂(arc.prod γ))
        ≤ P1 Δ * (n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2)))) := by
  set M : ℝ := n.factorial * (2 * (Real.exp (C2 Δ) * Real.exp (C2 Δ * ‖w‖ ^ 2))) with hM
  have M0 : 0 ≤ M := by positivity
  have cz : Continuous fun s : ℝ × ℝ => zet j a x s.1 s.2 := by
    have := (cont_eta h).comp (continuous_fst (X := ℝ) (Y := ℝ))
    unfold zet
    exact this.add (by fun_prop)
  have cv : Continuous (hv j a x n w) :=
    ((cont_rho h).comp continuous_fst).mul ((cz.pow n).mul (Complex.continuous_exp.comp
      (cz.mul continuous_const)))
  have inner : ∀ φ, Integrable (fun z => hv j a x n w (φ, z)) γ := by
    intro φ
    unfold hv
    exact Integrable.const_mul (int_pow_zet h φ n w).1 (rho j a x φ)
  have nin : ∀ φ, ∫ z, ‖hv j a x n w (φ, z)‖ ∂γ ≤ ‖rho j a x φ‖ * M := by
    intro φ
    simp only [hv, norm_mul (rho j a x φ)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_kk_int h φ n w) (norm_nonneg _)
  have rint : Integrable (rho j a x) arc := by unfold arc; exact (cont_rho h).integrableOn_Ioc
  have outer : Integrable (fun φ => ∫ z, ‖hv j a x n w (φ, z)‖ ∂γ) arc := by
    refine (rint.norm.mul_const M).mono'
      (cv.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
      (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact nin φ
  have i : Integrable (hv j a x n w) (arc.prod γ) :=
    (integrable_prod_iff cv.aestronglyMeasurable).2 ⟨Eventually.of_forall inner, outer⟩
  refine ⟨i, ?_, ?_⟩
  · rw [integral_prod _ i]
    unfold ff kk
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp only [hv]
    exact integral_const_mul _ _
  · rw [integral_prod _ i.norm]
    have hm : arc.real Set.univ = 2 * π := by
      unfold arc
      rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
      ring
    refine (integral_mono outer (integrable_const (P1 Δ / (2 * π) * M)) fun φ =>
      (nin φ).trans (mul_le_mul_of_nonneg_right (rho_le h φ) M0)).trans (le_of_eq ?_)
    rw [integral_const, hm, smul_eq_mul]
    have := Real.pi_ne_zero
    field_simp

lemma ff_zero (h : Loc0 Δ j a x) : ff j a x 0 0 = 1 := by
  have := moments h 0 (by norm_num)
  unfold ff kk
  simpa using this

/-- The bound attached to a vertex. -/
def Bv (Δ n : ℕ) (w : ℂ) (u : ℝ) : ℝ := C3 Δ * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2))

lemma Bv_nonneg (Δ n : ℕ) (w : ℂ) {u : ℝ} (u0 : 0 ≤ u) : 0 ≤ Bv Δ n w u := by
  have := C3_pos Δ
  unfold Bv; positivity

lemma norm_hv_le (h : Loc0 Δ j a x) (n : ℕ) (w : ℂ) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1)
    (hu : 4 * C2 Δ * u ^ 2 ≤ 1) : ∫ s, ‖hv j a x n w s‖ ∂(arc.prod γ) ≤ Bv Δ n w u * (u ^ 3)⁻¹ := by
  refine (hv_int j a h n w).2.2.trans ?_
  have P0 := (P1_pos Δ).le
  have h1 : 1 ≤ u ^ (3 - n) * (u ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_of_le_one u0.le u1 (Nat.sub_le _ _)
  have h2 : Real.exp (C2 Δ * ‖w‖ ^ 2) ≤ Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖w‖)
    nlinarith [sq_nonneg ‖w‖]
  have h3 : P1 Δ * (2 * Real.exp (C2 Δ)) ≤ C3 Δ := by
    unfold C3
    have : 2 ≤ 72 * Real.exp 1 := by
      have := Real.one_le_exp (zero_le_one' ℝ); linarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (Real.exp_pos (C2 Δ)).le P0)
    nlinarith
  have C30 := (C3_pos Δ).le
  have := mul_le_mul (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg n.factorial)) h2
    (Real.exp_pos _).le (mul_nonneg C30 (Nat.cast_nonneg _))
  refine le_trans (le_of_eq (by ring)) (this.trans ?_)
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C3 Δ * n.factorial * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) by
    positivity)
  refine le_trans (le_of_eq (mul_one _).symm) (this.trans (le_of_eq (by unfold Bv; ring)))

lemma norm_ff_le (h : Loc0 Δ j a x) (n : ℕ) (w : ℂ) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1)
    (hu : 4 * C2 Δ * u ^ 2 ≤ 1) : ‖ff j a x n w - (if n = 0 then 1 else 0)‖ ≤ Bv Δ n w u :=
  (vertex_bounds h n w u0 u1 hu).2

/-- The joint integrand after the Gaussian representation. -/
def FF (j a : ℕ) (x : ℝ) (X : Finset (Fin N)) (n : Fin N → ℕ) (δ : ℝ) (Q : Fin N → Fin N → ℂ)
    (M : (Fin N → ℝ × ℝ) → ℂ) (y : Fin N × Fin 2 → ℝ) (s : Fin N → ℝ × ℝ) : ℂ :=
  (∏ v, hv j a x (n v) (wr X δ Q y v) (s v)) * M s

lemma FF_eq (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) (δ : ℝ) (Q : Fin N → Fin N → ℂ)
    (M : (Fin N → ℝ × ℝ) → ℂ) (y : Fin N × Fin 2 → ℝ) (s : Fin N → ℝ × ℝ) :
    FF j a x X n δ Q M y s = (∏ v, rho j a x (s v).1) * (∏ v ∈ X, zet j a x (s v).1 (s v).2 ^ n v)
      * cexp (∑ v, zet j a x (s v).1 (s v).2 * wr X δ Q y v) * M s := by
  have e : ∏ v ∈ X, zet j a x (s v).1 (s v).2 ^ n v = ∏ v, zet j a x (s v).1 (s v).2 ^ n v :=
    prod_subset (subset_univ X) fun v _ hv' => by rw [n0 v hv', pow_zero]
  rw [e, Complex.exp_sum]
  simp only [FF, hv, prod_mul_distrib]
  ring

lemma FF_int (h : Loc0 Δ j a x) (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) {δ : ℝ}
    (δ0 : 0 < δ) (δk : 9 * δ ≤ 2 * kap Δ) {Q : Fin N → Fin N → ℂ} (hQ : Op δ Q)
    (M : (Fin N → ℝ × ℝ) → ℂ) (mM : Measurable M) {C : ℝ} (hC : ∀ s, ‖M s‖ ≤ C) :
    Integrable (Function.uncurry fun s y => FF j a x X n δ Q M y s)
      ((Measure.pi fun _ : Fin N => arc.prod γ).prod (πy N)) := by
  have kp := kap_pos Δ
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => (0, 0))
  set dom : (Fin N → ℝ × ℝ) → ℝ := fun s =>
    ∏ v, ‖rho j a x (s v).1‖ * Real.exp (kap Δ * ‖zet j a x (s v).1 (s v).2‖ ^ 2) with hdom
  have idom : Integrable dom (Measure.pi fun _ => arc.prod γ) := by
    have T : 0 * R0 Δ ^ 2 ≤ (j:ℝ) := by rw [zero_mul]; positivity
    exact Sys.dom_int (Dt (⊥ : SimpleGraph (Fin N)) j a h 0 0 (by simp) T)
  set Cn : ℝ := ∏ v ∈ X, ((n v).factorial * Real.exp (1 / (2 * kap Δ)) : ℝ) with hCn
  have Cn0 : 0 ≤ Cn := prod_nonneg fun _ _ => by positivity
  refine ((idom.const_mul (Cn * C)).mul_prod (int_exp_sq_pi X).1).mono' ?_ (Eventually.of_forall ?_)
  · refine Measurable.aestronglyMeasurable ?_
    have mz : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) =>
        zet j a x (p.1 v).1 (p.1 v).2 := by
      intro v
      have cz : Continuous fun s : ℝ × ℝ => zet j a x s.1 s.2 := by
        have := (cont_eta h).comp (continuous_fst (X := ℝ) (Y := ℝ))
        unfold zet
        exact this.add (by fun_prop)
      exact cz.measurable.comp ((measurable_pi_apply v).comp measurable_fst)
    have mr : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) =>
        rho j a x (p.1 v).1 := fun v =>
      (cont_rho h).measurable.comp (measurable_fst.comp ((measurable_pi_apply v).comp measurable_fst))
    have mw : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) =>
        wr X δ Q p.2 v := fun v => (continuous_wr X δ Q v).measurable.comp measurable_snd
    have mM' : Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) => M p.1 := mM.comp measurable_fst
    unfold Function.uncurry FF hv
    fun_prop
  · rintro ⟨s, y⟩
    simp only [Function.uncurry]
    rw [FF_eq j a X n n0]
    set z : Fin N → ℂ := fun v => zet j a x (s v).1 (s v).2 with hz
    set w : Fin N → ℂ := fun v => wr X δ Q y v with hw
    set S2 := ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4 with hS2
    have h1 : ‖∏ v ∈ X, z v ^ n v‖ ≤ Cn * ∏ v, Real.exp (kap Δ / 2 * ‖z v‖ ^ 2) := by
      have : ‖∏ v ∈ X, z v ^ n v‖ ≤ Cn * ∏ v ∈ X, Real.exp (kap Δ / 2 * ‖z v‖ ^ 2) := by
        rw [norm_prod, hCn, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
        rw [norm_pow]
        exact pow_le_exp_sq kp _ _ (norm_nonneg _)
      refine this.trans (mul_le_mul_of_nonneg_left ?_ Cn0)
      rw [← Real.exp_sum, ← Real.exp_sum]
      exact Real.exp_le_exp.2 (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    have h2 : ‖cexp (∑ v, z v * w v)‖ ≤ (∏ v, Real.exp (kap Δ / 2 * ‖z v‖ ^ 2)) * Real.exp S2 := by
      rw [← Real.exp_sum, ← Real.exp_add]
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      have e1 : ‖∑ v, z v * w v‖ ≤ ∑ v, (kap Δ / 2 * ‖z v‖ ^ 2 + ‖w v‖ ^ 2 / (2 * kap Δ)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
        rw [norm_mul]
        have : 0 ≤ (kap Δ * ‖z v‖ - ‖w v‖) ^ 2 / (2 * kap Δ) := by positivity
        have e : (kap Δ * ‖z v‖ - ‖w v‖) ^ 2 / (2 * kap Δ)
            = kap Δ / 2 * ‖z v‖ ^ 2 + ‖w v‖ ^ 2 / (2 * kap Δ) - ‖z v‖ * ‖w v‖ := by
          field_simp; ring
        linarith
      refine e1.trans ?_
      rw [sum_add_distrib, ← sum_div]
      refine add_le_add le_rfl ?_
      rw [div_le_iff₀ (by positivity)]
      refine (norm_wr_sq X δ0 hQ y).trans ?_
      have e2 : S2 = (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2)) / 4 := by rw [hS2, sum_div]
      have s0 : 0 ≤ ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) := sum_nonneg fun _ _ => by positivity
      rw [e2]
      have := mul_le_mul_of_nonneg_right δk s0
      nlinarith
    have e3 : (∏ v, Real.exp (kap Δ / 2 * ‖z v‖ ^ 2)) * (∏ v, Real.exp (kap Δ / 2 * ‖z v‖ ^ 2))
        = ∏ v, Real.exp (kap Δ * ‖z v‖ ^ 2) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun v _ => by rw [← Real.exp_add]; congr 1; ring
    have P0 : (0:ℝ) ≤ ∏ v, ‖rho j a x (s v).1‖ := prod_nonneg fun _ _ => norm_nonneg _
    rw [norm_mul, norm_mul, norm_mul, norm_prod]
    have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 P0) h2 (norm_nonneg _) (by positivity))
      (hC s) (norm_nonneg _) (by positivity)
    refine this.trans (le_of_eq ?_)
    simp only [hdom, prod_mul_distrib]
    rw [show (∏ v, Real.exp (kap Δ * ‖zet j a x (s v).1 (s v).2‖ ^ 2))
      = ∏ v, Real.exp (kap Δ * ‖z v‖ ^ 2) from rfl, ← e3]
    ring

/-- The bound on `∫ FF ds`. -/
lemma norm_FF_le (h : Loc0 Δ j a x) (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) (δ : ℝ)
    (Q : Fin N → Fin N → ℂ) (W : Finset (Fin N)) (WX : W ⊆ X) (M : (Fin N → ℝ × ℝ) → ℂ)
    (hM : ∀ s s' : Fin N → ℝ × ℝ, (∀ v ∈ W, s v = s' v) → M s = M s') {C : ℝ} (hC : ∀ s, ‖M s‖ ≤ C)
    (hi : ∀ v ∈ X, v ∉ W → 1 ≤ n v) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1) (hu : 4 * C2 Δ * u ^ 2 ≤ 1)
    (y : Fin N × Fin 2 → ℝ) :
    ‖∫ s, FF j a x X n δ Q M y s ∂(Measure.pi fun _ => arc.prod γ)‖
      ≤ C * ((u ^ 3)⁻¹) ^ W.card * ∏ v ∈ X, Bv Δ (n v) (wr X δ Q y v) u := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => (0, 0))
  have b := norm_split (arc.prod γ) (0, 0) (fun v => hv j a x (n v) (wr X δ Q y v)) W M hM hC
    fun v => (hv_int j a h _ _).1
  refine b.trans ?_
  have p1 : ∏ v ∈ W, ∫ s, ‖hv j a x (n v) (wr X δ Q y v) s‖ ∂(arc.prod γ)
      ≤ ((u ^ 3)⁻¹) ^ W.card * ∏ v ∈ W, Bv Δ (n v) (wr X δ Q y v) u := by
    rw [mul_comm, ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      fun v _ => norm_hv_le j a h _ _ u0 u1 hu
  have p2 : ∏ v ∈ univ \ W, ‖∫ s, hv j a x (n v) (wr X δ Q y v) s ∂(arc.prod γ)‖
      ≤ ∏ v ∈ X \ W, Bv Δ (n v) (wr X δ Q y v) u := by
    have e : ∏ v ∈ X \ W, ‖∫ s, hv j a x (n v) (wr X δ Q y v) s ∂(arc.prod γ)‖
        = ∏ v ∈ univ \ W, ‖∫ s, hv j a x (n v) (wr X δ Q y v) s ∂(arc.prod γ)‖ := by
      refine prod_subset (sdiff_subset_sdiff (subset_univ _) Subset.rfl) fun v hv1 hv2 => ?_
      have vX : v ∉ X := fun c => hv2 (mem_sdiff.2 ⟨c, (mem_sdiff.1 hv1).2⟩)
      rw [(hv_int j a h _ _).2.1, n0 v vX, wr_out X δ Q y vX, ff_zero j a h, norm_one]
    rw [← e]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv' => ?_
    obtain ⟨vX, vW⟩ := mem_sdiff.1 hv'
    have n1 : n v ≠ 0 := by have := hi v vX vW; omega
    rw [(hv_int j a h _ _).2.1]
    have := norm_ff_le j a h (n v) (wr X δ Q y v) u0 u1 hu
    rwa [if_neg n1, sub_zero] at this
  have q0 : ∀ T : Finset (Fin N), 0 ≤ ∏ v ∈ T, Bv Δ (n v) (wr X δ Q y v) u :=
    fun T => prod_nonneg fun _ _ => Bv_nonneg _ _ _ u0.le
  refine (mul_le_mul (mul_le_mul_of_nonneg_left p1 C0) p2 (prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg C0 (mul_nonneg (by positivity) (q0 _)))).trans (le_of_eq ?_)
  rw [← prod_sdiff WX]
  ring

/-- `Σ_X (‖w‖²/(2u²))` is dominated by the Gaussian weight. -/
lemma prod_Bv_le (X : Finset (Fin N)) (n : Fin N → ℕ) {δ : ℝ} (δ0 : 0 < δ) {Q : Fin N → Fin N → ℂ}
    (hQ : Op δ Q) {u : ℝ} (u0 : 0 < u) (δu : 9 * δ ≤ 2 * u ^ 2) (y : Fin N × Fin 2 → ℝ) :
    ∏ v ∈ X, Bv Δ (n v) (wr X δ Q y v) u
      ≤ (∏ v ∈ X, C3 Δ * (n v).factorial * u ^ (3 - n v))
          * Real.exp (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4) := by
  unfold Bv
  rw [prod_mul_distrib]
  have C30 := (C3_pos Δ).le
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => by positivity)
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [← sum_div, ← sum_div, div_le_iff₀ (by positivity)]
  have h1 := (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ => sq_nonneg _).trans
    (norm_wr_sq X δ0 hQ y)
  have s0 : 0 ≤ ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) := sum_nonneg fun _ _ => by positivity
  have := mul_le_mul_of_nonneg_right δu s0
  nlinarith

end

end BoundedDegree.Local.Polymers
