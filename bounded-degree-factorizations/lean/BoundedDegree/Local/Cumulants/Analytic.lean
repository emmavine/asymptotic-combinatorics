module

public import BoundedDegree.Local.Cumulants.Rules
public import BoundedDegree.Local.Coefficients.Moments

@[expose] public section

/-!
# The tilted moments: bounds, derivative, and the derivative of a cumulant (adding a mark)
-/

namespace BoundedDegree.Local

open Finset Complex MeasureTheory BoundedDegree.Cum
open scoped Real Classical Topology

noncomputable section

/-! ## Bounds (Lemma XIV.3) -/

lemma norm_denom_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (φ : ℝ) : ‖denom p (circ φ)‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_circ, mul_one, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg hp]
  linarith

lemma le_norm_denom {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (φ : ℝ) : 1 - 2 * p ≤ ‖denom p (circ φ)‖ := by
  have h := norm_sub_norm_le (((1 - p : ℝ)) : ℂ) (-((p : ℂ) * circ φ))
  rw [norm_neg, norm_mul, norm_circ, mul_one, sub_neg_eq_add, Complex.norm_of_nonneg (by linarith),
    Complex.norm_of_nonneg hp] at h
  unfold denom
  linarith

lemma theta_lower {Δ j a : ℕ} (ha1 : 1 ≤ a) (haΔ : a ≤ Δ) (hj : 4 * Δ ≤ j) :
    (1 / 2) ^ Δ * Real.exp (-(2 * Δ)) ≤ theta (a / j) j a := by
  have haj : 4 * a ≤ j := le_trans (by omega) hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  set p : ℝ := a / j with hp
  have hp0 : 0 < p := div_pos ha0 hj0
  have hp4 : p ≤ 1 / 4 := by
    rw [hp, div_le_iff₀ hj0]
    have : (4 : ℝ) * a ≤ j := by exact_mod_cast haj
    linarith
  have h1 : (1 / 2 : ℝ) ^ Δ ≤ (j.choose a : ℝ) * p ^ a := by
    have h2 : ((j + 1 - a : ℕ) : ℝ) ^ a / a.factorial ≤ (j.choose a : ℝ) := Nat.pow_le_choose a j
    have h3 : (j : ℝ) / 2 ≤ ((j + 1 - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (4 : ℝ) * a ≤ j := by exact_mod_cast haj
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      push_cast; linarith
    have h4 : (1 / 2 : ℝ) ^ a ≤ ((j : ℝ) / 2) ^ a / a.factorial * p ^ a := by
      have h5 : ((j : ℝ) / 2) ^ a / a.factorial * p ^ a = (1 / 2) ^ a * ((a : ℝ) ^ a / a.factorial) := by
        rw [hp, div_pow (a : ℝ), div_pow (j : ℝ), one_div_pow]
        field_simp
      have h6 : (1 : ℝ) ≤ (a : ℝ) ^ a / a.factorial := by
        rw [one_le_div (by exact_mod_cast a.factorial_pos)]
        exact_mod_cast a.factorial_le_pow
      rw [h5]
      exact le_mul_of_one_le_right (by positivity) h6
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) haΔ).trans (h4.trans ?_)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h2) (by positivity)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 a) (by positivity)
  have h7 : Real.exp (-(2 * Δ)) ≤ (1 - p) ^ (j - a) := by
    have h8 : Real.exp (-(2 * p)) ≤ 1 - p := by
      have h9 : 1 + 2 * p ≤ Real.exp (2 * p) := by linarith [Real.add_one_le_exp (2 * p)]
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have : 1 ≤ (1 - p) * (1 + 2 * p) := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left h9 (by linarith))
    have h10 : Real.exp (-(2 * p)) ^ j ≤ (1 - p) ^ (j - a) :=
      (pow_le_pow_left₀ (Real.exp_pos _).le h8 j).trans
        (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _))
    rw [← Real.exp_nat_mul] at h10
    refine le_trans (Real.exp_le_exp.2 ?_) h10
    have e : (j : ℝ) * p = a := by rw [hp]; field_simp
    have : (a : ℝ) ≤ Δ := by exact_mod_cast haΔ
    have e2 : (j : ℝ) * -(2 * p) = -(2 * a) := by rw [← e]; ring
    rw [e2]; linarith
  exact mul_le_mul h1 h7 (Real.exp_pos _).le (by positivity)

lemma continuous_momx_integrand {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) (q : ℕ) :
    Continuous fun p : ℂ × ℝ => dens (a / j) j a p.2 * exp (p.1 * xi (a / j) j (circ p.2))
      * xi (a / j) j (circ p.2) ^ q := by
  have cd : Continuous fun p : ℂ × ℝ => dens (a / j) j a p.2 := (continuous_dens hp2).comp continuous_snd
  have cx : Continuous fun p : ℂ × ℝ => xi (a / j) j (circ p.2) :=
    (continuous_xi hp2).comp continuous_snd
  exact (cd.mul (Complex.continuous_exp.comp (continuous_fst.mul cx))).mul (cx.pow q)

lemma hasDerivAt_momx {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) (q : ℕ) (x : ℂ) :
    HasDerivAt (momx j a q) (momx j a (q + 1) x) x := by
  set F : ℂ → ℝ → ℂ := fun x φ => dens (a / j) j a φ * exp (x * xi (a / j) j (circ φ))
    * xi (a / j) j (circ φ) ^ q with hF
  set F' : ℂ → ℝ → ℂ := fun x φ => dens (a / j) j a φ * exp (x * xi (a / j) j (circ φ))
    * xi (a / j) j (circ φ) ^ (q + 1) with hF'
  have cd : Continuous (dens (a / j) j a) := continuous_dens hp2
  have cx : Continuous fun φ => xi (a / j) j (circ φ) := continuous_xi hp2
  have cc : ∀ (y : ℂ) (r : ℕ), Continuous fun φ => dens (a / j) j a φ
      * exp (y * xi (a / j) j (circ φ)) * xi (a / j) j (circ φ) ^ r := fun y r =>
    (cd.mul (Complex.continuous_exp.comp (continuous_const.mul cx))).mul (cx.pow r)
  have c : ∀ y, Continuous (F y) := fun y => cc y q
  have c' : ∀ y, Continuous (F' y) := fun y => cc y (q + 1)
  have hK : IsCompact ((Metric.closedBall x 1) ×ˢ Set.Icc 0 (2 * π)) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_momx_integrand hp2 (q + 1)).continuousOn
  have hae : ∀ᵐ φ ∂arc, φ ∈ Set.Icc 0 (2 * π) := by
    unfold arc
    exact (ae_restrict_mem measurableSet_Ioc).mono fun y hy => Set.Ioc_subset_Icc_self hy
  have hint : ∀ y, Integrable (F y) arc := by
    intro y
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      (c y).continuousOn
    exact Integrable.of_bound (c y).aestronglyMeasurable C (hae.mono fun φ h => hC φ h)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := arc) (F := F) (F' := F')
    (bound := fun _ => B) (Metric.ball_mem_nhds x one_pos)
    (Filter.Eventually.of_forall fun y => (c y).aestronglyMeasurable) (hint x)
    (c' x).aestronglyMeasurable (hae.mono fun φ h y hy => ?_) (integrable_const B)
    (Filter.Eventually.of_forall fun φ y _ => ?_)).2
  · exact hB (y, φ) ⟨Metric.ball_subset_closedBall hy, h⟩
  · set X := xi (a / j) j (circ φ)
    have h := (((hasDerivAt_id y).mul_const X).cexp.const_mul (dens (a / j) j a φ)).mul_const (X ^ q)
    refine h.congr_deriv ?_
    simp only [hF', id, one_mul, pow_succ]
    ring

/-- Uniform bounds on the tilted moments, for `‖x‖ ≤ R`. -/
theorem moment_bounds (Δ : ℕ) : ∃ R > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ j a : ℕ, 1 ≤ a → a ≤ Δ → 4 * Δ ≤ j →
    ∀ x : ℂ, ‖x‖ ≤ R → ‖psi j a x - 1‖ ≤ 1 / 2 ∧ psi j a x ≠ 0 ∧
      ∀ q, ‖mu j a x q‖ ≤ K * (4 * (Δ : ℝ) + 1) ^ q := by
  set C0 : ℝ := 2 ^ Δ * Real.exp (2 * Δ) with hC0
  have hC1 : 1 ≤ C0 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_exp (by positivity))
  set Q : ℝ := 4 * (Δ : ℝ) + 1 with hQ
  have hQ1 : 1 ≤ Q := by
    have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
    rw [hQ]; linarith
  have hQ0 : 0 < Q := by linarith
  refine ⟨1 / (4 * C0 * Q), by positivity, 2 * C0 * Real.exp 1, ?_, ?_⟩
  · have := Real.one_le_exp (zero_le_one' ℝ)
    nlinarith
  intro j a ha1 haΔ hj x hx
  have haj : 4 * a ≤ j := le_trans (by omega) hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  set p : ℝ := a / j with hp
  have hp0 : 0 ≤ p := by positivity
  have hp4 : p ≤ 1 / 4 := by
    rw [hp, div_le_iff₀ hj0]
    have : (4 : ℝ) * a ≤ j := by exact_mod_cast haj
    linarith
  have hp2 : p < 1 / 2 := by linarith
  have hθ := theta_lower (j := j) ha1 haΔ hj
  rw [← hp] at hθ
  have hθ0 : 0 < theta p j a := lt_of_lt_of_le (by positivity) hθ
  have hθi : (theta p j a)⁻¹ ≤ C0 := by
    refine (inv_anti₀ (by positivity) hθ).trans (le_of_eq ?_)
    rw [hC0, mul_inv, ← Real.exp_neg, neg_neg, one_div_pow, one_div, inv_inv]
  have hxi : ∀ φ, ‖xi p j (circ φ)‖ ≤ Q := by
    intro φ
    have h1 : ‖circ φ - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_circ, norm_one]; norm_num
    have h2 : 1 / 2 ≤ ‖denom p (circ φ)‖ := le_trans (by linarith) (le_norm_denom hp0 (by linarith) φ)
    have h3 : Real.sqrt (j * p * (1 - p)) ≤ Δ := by
      have e : (j : ℝ) * p = a := by rw [hp]; field_simp
      rw [e]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h4 : (a : ℝ) ≤ Δ := by exact_mod_cast haΔ
      have h5 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      nlinarith
    unfold xi
    rw [norm_div, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by linarith)]
    have h6 : Real.sqrt (j * p * (1 - p)) * ‖circ φ - 1‖ ≤ Δ * 2 :=
      mul_le_mul h3 h1 (norm_nonneg _) (Nat.cast_nonneg _)
    have h7 : Q * (1 / 2) ≤ Q * ‖denom p (circ φ)‖ := mul_le_mul_of_nonneg_left h2 hQ0.le
    rw [hQ] at h7 ⊢
    linarith
  have hdens : ∀ φ, ‖dens p j a φ‖ ≤ C0 / (2 * π) := by
    intro φ
    unfold dens
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_inv, norm_circ, inv_one, one_pow, mul_one,
      Complex.norm_of_nonneg (by positivity)]
    have h1 : ‖denom p (circ φ)‖ ^ j ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_denom_le hp0 (by linarith) φ)
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    rw [one_div, mul_inv, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hθi (by positivity)
  have harc : arc.real Set.univ = 2 * π := by
    rw [measureReal_def, arc, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
  have hbound : ∀ (f : ℝ → ℂ) (B : ℝ), (∀ φ, ‖f φ‖ ≤ C0 / (2 * π) * B) → ‖∫ φ, f φ ∂arc‖ ≤ C0 * B := by
    intro f B h
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall h)).trans (le_of_eq ?_)
    rw [harc]
    field_simp
  have hxq : ‖x‖ * Q ≤ 1 / (4 * C0) := by
    refine (mul_le_mul_of_nonneg_right hx hQ0.le).trans (le_of_eq ?_)
    field_simp
  have h14 : 1 / (4 * C0) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hexp : ∀ φ, ‖x * xi p j (circ φ)‖ ≤ ‖x‖ * Q := fun φ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hxi φ) (norm_nonneg _)
  have hq : ∀ q, ‖momx j a q x‖ ≤ C0 * (Real.exp 1 * Q ^ q) := by
    intro q
    refine hbound _ _ fun φ => ?_
    rw [← hp, norm_mul, norm_mul, norm_pow, mul_assoc]
    refine mul_le_mul (hdens φ) (mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (hxi φ) q)
      (by positivity) (by positivity)) (by positivity) (by positivity)
    exact (Complex.norm_exp_le_exp_norm _).trans
      (Real.exp_le_exp.2 ((hexp φ).trans (hxq.trans (h14.trans (by norm_num)))))
  have hmom0 : ∫ φ, dens p j a φ ∂arc = 1 := by
    have haj' : 2 * a < j := by omega
    have h := mom_falling (j := j) (a := a) (m := 0) ha1 haj' (Nat.zero_le _)
    simpa [mom, ← hp] using h
  have hψ1 : ‖psi j a x - 1‖ ≤ 1 / 2 := by
    have hi : ∀ f : ℝ → ℂ, Continuous f → Integrable f arc := by
      intro f hf
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
        hf.continuousOn
      refine Integrable.of_bound hf.aestronglyMeasurable C ?_
      unfold arc
      exact (ae_restrict_mem measurableSet_Ioc).mono fun y hy => hC y (Set.Ioc_subset_Icc_self hy)
    have cd : Continuous (dens p j a) := by rw [hp]; exact continuous_dens (by rw [← hp]; exact hp2)
    have cx : Continuous fun φ => xi p j (circ φ) := by
      rw [hp]; exact continuous_xi (by rw [← hp]; exact hp2)
    have e : psi j a x - 1 = ∫ φ, dens p j a φ * (exp (x * xi p j (circ φ)) - 1) ∂arc := by
      simp only [mul_sub, mul_one]
      rw [integral_sub, hmom0, psi, ← hp]
      · exact hi _ (cd.mul (Complex.continuous_exp.comp (continuous_const.mul cx)))
      · exact hi _ cd
    rw [e]
    refine (hbound _ (2 * (‖x‖ * Q)) fun φ => ?_).trans ?_
    · rw [norm_mul]
      refine mul_le_mul (hdens φ) ?_ (norm_nonneg _) (by positivity)
      refine (Complex.norm_exp_sub_one_le ((hexp φ).trans (hxq.trans (h14.trans (by norm_num))))).trans ?_
      exact mul_le_mul_of_nonneg_left (hexp φ) (by norm_num)
    · have := mul_le_mul_of_nonneg_left hxq (show (0 : ℝ) ≤ 2 * C0 by positivity)
      have e2 : 2 * C0 * (1 / (4 * C0)) = 1 / 2 := by
        have : C0 ≠ 0 := by positivity
        field_simp
        ring
      linarith
  have hψh : 1 / 2 ≤ ‖psi j a x‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (psi j a x)
    rw [norm_one, norm_sub_rev] at h
    linarith
  refine ⟨hψ1, fun h => by rw [h, norm_zero] at hψh; linarith, fun q => ?_⟩
  rw [mu, norm_div, div_le_iff₀ (by linarith)]
  refine (hq q).trans ?_
  have := mul_le_mul_of_nonneg_left hψh (show (0 : ℝ) ≤ 2 * C0 * Real.exp 1 * Q ^ q by positivity)
  linarith

/-! ## Bound on cumulants -/

def bnd (P : ℝ) : ℕ → ℝ
  | n => P * (1 + ∑ k : Fin n, (n.choose k : ℝ) * bnd P k)

lemma bnd_nonneg {P : ℝ} (hP : 0 ≤ P) : ∀ n, 0 ≤ bnd P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [bnd]
    exact mul_nonneg hP (add_nonneg zero_le_one (sum_nonneg fun k _ =>
      mul_nonneg (Nat.cast_nonneg _) (ih k k.2)))

lemma norm_cum_le {ι : Type*} [DecidableEq ι] (M : Finset ι → ℂ) {P : ℝ} (hP : 0 ≤ P)
    (s : Finset ι) (hM : ∀ B ⊆ s, ‖M B‖ ≤ P) : ‖cum M s‖ ≤ bnd P s.card := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [cum_empty, norm_zero]
      exact bnd_nonneg hP _
    rw [cum_choose M s hs, bnd]
    refine (norm_sub_le _ _).trans ?_
    rw [mul_add, mul_one]
    refine add_le_add (hM s subset_rfl) ?_
    have h1 : ∀ B ∈ (pt s hs.choose).erase s, ‖cum M B * M (s \ B)‖ ≤ P * bnd P B.card := by
      intro B hB
      have hB' := mem_erase.1 hB
      have hBs := (mem_pt.1 hB'.2).1
      rw [norm_mul, mul_comm P]
      exact mul_le_mul (ih B (Finset.ssubset_iff_subset_ne.2 ⟨hBs, hB'.1⟩) fun C hC => hM C (hC.trans hBs))
        (hM _ sdiff_subset) (norm_nonneg _) (bnd_nonneg hP _)
    refine (norm_sum_le _ _).trans ((sum_le_sum h1).trans ?_)
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hP
    have h2 : (pt s hs.choose).erase s ⊆ s.powerset.filter fun B => B.card < s.card := by
      intro B hB
      rw [mem_filter, mem_powerset]
      exact ⟨(mem_pt.1 (mem_erase.1 hB).2).1, ssub_of_mem_erase hB⟩
    refine (sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => bnd_nonneg hP _).trans ?_
    rw [sum_filter, sum_powerset_apply_card (fun k => if k < s.card then bnd P k else 0),
      sum_range_succ, if_neg (lt_irrefl _), smul_zero, add_zero,
      Fin.sum_univ_eq_sum_range (fun k => (s.card.choose k : ℝ) * bnd P k)]
    refine le_of_eq (sum_congr rfl fun k hk => ?_)
    rw [if_pos (mem_range.1 hk), nsmul_eq_mul]

/-! ## The derivative: adding a mark -/

variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

lemma kap_equiv {m : ℕ → ℂ} (h0 : m 0 = 1) (h : κ → Item V) (e : ι ≃ κ) :
    kap m (h ∘ e) = kap m h := by
  unfold kap
  have := cum_Mf_map (momS_zero h0) h e.toEmbedding univ
  rw [map_univ_equiv] at this
  exact this.symm

/-- The items with one more mark at `u`. -/
def addm (h : ι → Item V) (u : V) : Option ι → Item V := fun o => o.elim (Sum.inr u) h

lemma Mf_addm_some (m : ℕ → ℂ) (h : ι → Item V) (u : V) (B : Finset ι) :
    Mf (momS m) (addm h u) (B.map Function.Embedding.some) = Mf (momS m) h B := by
  rw [Mf_map]
  rfl

/-- `M'(B)`. -/
def dM (j a : ℕ) (x : ℂ) (h : ι → Item V) (B : Finset ι) : ℂ :=
  ∑ u : V, (Mf (momS (mu j a x)) (addm h u) (Finset.insertNone B)
    - mu j a x 1 * Mf (momS (mu j a x)) h B)

lemma hasDerivAt_mu {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) {x : ℂ} (hψ : psi j a x ≠ 0) (q : ℕ) :
    HasDerivAt (fun y => mu j a y q) (mu j a x (q + 1) - mu j a x 1 * mu j a x q) x := by
  have h1 := hasDerivAt_momx hp2 q x
  have h2 : HasDerivAt (psi j a) (momx j a 1 x) x := by
    have e : psi j a = momx j a 0 := funext fun y => (momx_zero j a y).symm
    rw [e]
    exact hasDerivAt_momx hp2 0 x
  have h := h1.div h2 hψ
  refine h.congr_deriv ?_
  unfold mu
  field_simp

set_option maxHeartbeats 1000000 in
lemma hasDerivAt_Mf {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) {x : ℂ} (hψ : psi j a x ≠ 0)
    (h : ι → Item V) (B : Finset ι) :
    HasDerivAt (fun y => Mf (momS (mu j a y)) h B) (dM j a x h B) x := by
  set d : V → ℕ := fun w => dg h B w with hd
  have hval : ∀ u : V, ((Finset.insertNone B).val.map (addm h u)) = Sum.inr u ::ₘ B.val.map h := by
    intro u
    have : (Finset.insertNone B).val = none ::ₘ B.val.map some := rfl
    rw [this, Multiset.map_cons, Multiset.map_map]
    rfl
  have hV : ∀ u : V, Valid ((Finset.insertNone B).val.map (addm h u)) ↔ Valid (B.val.map h) := by
    intro u
    rw [hval]
    unfold Valid
    rw [Multiset.cons_bind]
    simp [apair]
  have hdg : ∀ (u w : V), (degs ((Finset.insertNone B).val.map (addm h u))).count w
      = d w + if w = u then 1 else 0 := by
    intro u w
    rw [hval, degs, Multiset.cons_bind, Multiset.count_add]
    change _ + (degs (B.val.map h)).count w = _
    rw [count_degs, add_comm]
    simp [vtx, Multiset.count_singleton, hd]
  have hM : ∀ (y : ℂ), Mf (momS (mu j a y)) h B
      = if Valid (B.val.map h) then ∏ w, mu j a y (d w) else 0 := fun y => by
    rw [Mf_momS]
  have hMu : ∀ (u : V), Mf (momS (mu j a x)) (addm h u) (Finset.insertNone B)
      = if Valid (B.val.map h) then ∏ w, mu j a x (d w + if w = u then 1 else 0) else 0 := by
    intro u
    unfold Mf momS
    rw [if_congr (hV u) rfl rfl]
    refine if_congr Iff.rfl (prod_congr rfl fun w _ => ?_) rfl
    rw [← hdg]
    congr!
  unfold dM
  simp only [hMu, hM]
  by_cases hv : Valid (B.val.map h)
  swap
  · simp only [if_neg hv, mul_zero, sub_zero, sum_const_zero]
    exact hasDerivAt_const _ _
  simp only [if_pos hv]
  have hprod := HasDerivAt.fun_finsetProd (u := univ) (f := fun w y => mu j a y (d w))
    (f' := fun w => mu j a x (d w + 1) - mu j a x 1 * mu j a x (d w)) (x := x)
    fun w _ => hasDerivAt_mu hp2 hψ (d w)
  refine hprod.congr_deriv (sum_congr rfl fun u _ => ?_)
  have e1 : ∏ w, mu j a x (d w + if w = u then 1 else 0)
      = mu j a x (d u + 1) * ∏ w ∈ univ.erase u, mu j a x (d w) := by
    rw [← mul_prod_erase univ _ (mem_univ u), if_pos rfl]
    congr 1
    exact prod_congr rfl fun w hw => by rw [if_neg (mem_erase.1 hw).1, add_zero]
  have e2 : ∏ w, mu j a x (d w) = mu j a x (d u) * ∏ w ∈ univ.erase u, mu j a x (d w) :=
    (mul_prod_erase univ _ (mem_univ u)).symm
  rw [e1, e2, smul_eq_mul]
  ring

lemma sum_pt_insertNone (s : Finset ι) (i : ι) (F : Finset (Option ι) → ℂ) :
    ∑ C ∈ pt (Finset.insertNone s) (some i), F C
      = ∑ B ∈ pt s i, (F (Finset.insertNone B) + F (B.map Function.Embedding.some)) := by
  rw [sum_add_distrib]
  have hsplit := sum_filter_add_sum_filter_not (pt (Finset.insertNone s) (some i)) (fun C => none ∈ C) F
  rw [← hsplit]
  congr 1
  · symm
    refine sum_bij' (fun B _ => Finset.insertNone B) (fun C _ => Finset.eraseNone C) ?_ ?_ ?_ ?_ ?_
    · intro B hB
      rw [mem_pt] at hB
      rw [mem_filter, mem_pt]
      exact ⟨⟨Finset.insertNone.monotone hB.1, by simpa using hB.2⟩, by simp⟩
    · intro C hC
      rw [mem_filter, mem_pt] at hC
      rw [mem_pt]
      refine ⟨fun k hk => ?_, by simpa using hC.1.2⟩
      have := hC.1.1 (mem_eraseNone.1 hk)
      simpa using this
    · intro B _
      simp
    · intro C hC
      rw [mem_filter] at hC
      ext (_ | k)
      · simpa using hC.2
      · simp
    · intro B _; rfl
  · symm
    refine sum_bij' (fun B _ => B.map Function.Embedding.some) (fun C _ => Finset.eraseNone C)
      ?_ ?_ ?_ ?_ ?_
    · intro B hB
      rw [mem_pt] at hB
      rw [mem_filter, mem_pt]
      refine ⟨⟨fun o ho => ?_, by simpa using hB.2⟩, by simp⟩
      obtain ⟨k, hk, rfl⟩ := mem_map.1 ho
      simpa using hB.1 hk
    · intro C hC
      rw [mem_filter, mem_pt] at hC
      rw [mem_pt]
      refine ⟨fun k hk => ?_, by simpa using hC.1.2⟩
      have := hC.1.1 (mem_eraseNone.1 hk)
      simpa using this
    · intro B _
      ext k
      simp
    · intro C hC
      rw [mem_filter] at hC
      ext (_ | k)
      · simpa using hC.2
      · simp
    · intro B _; rfl

/-- **The derivative of a cumulant adds a mark.** -/
theorem hasDerivAt_kap {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) {x : ℂ} (hψ : psi j a x ≠ 0)
    (h : ι → Item V) [Nonempty ι] :
    HasDerivAt (fun y => kap (mu j a y) h) (∑ u : V, kap (mu j a x) (addm h u)) x := by
  have hev : ∀ᶠ y in 𝓝 x, psi j a y ≠ 0 := by
    have e : psi j a = momx j a 0 := funext fun y => (momx_zero j a y).symm
    refine ContinuousAt.eventually_ne ?_ hψ
    rw [e]
    exact (hasDerivAt_momx hp2 0 x).continuousAt
  have h0 : mu j a x 0 = 1 := mu_zero hψ
  set D : Finset ι → ℂ := fun s => ∑ u : V, cum (Mf (momS (mu j a x)) (addm h u)) (Finset.insertNone s)
    with hD
  have key : ∀ s : Finset ι, s.Nonempty →
      HasDerivAt (fun y => cum (Mf (momS (mu j a y)) h) s) (D s) x := by
    intro s
    induction s using Finset.strongInduction with
    | _ s ih =>
      intro hs
      obtain ⟨i, hi⟩ := hs
      have hsmem : s ∈ pt s i := mem_pt.2 ⟨subset_rfl, hi⟩
      set M := Mf (momS (mu j a x)) h with hMx
      have hM0 : M ∅ = 1 := Mf_empty (momS_zero h0) h
      have hrec : ∀ᶠ y in 𝓝 x, cum (Mf (momS (mu j a y)) h) s
          = Mf (momS (mu j a y)) h s - ∑ B ∈ (pt s i).erase s,
              cum (Mf (momS (mu j a y)) h) B * Mf (momS (mu j a y)) h (s \ B) := by
        filter_upwards [hev] with y hy
        have hy0 : Mf (momS (mu j a y)) h ∅ = 1 := Mf_empty (momS_zero (mu_zero hy)) h
        have := cum_rec _ hy0 s i hi
        rw [← add_sum_erase _ _ hsmem, sdiff_self, bot_eq_empty, hy0, mul_one] at this
        rw [this]; ring
      have hder : HasDerivAt (fun y => Mf (momS (mu j a y)) h s - ∑ B ∈ (pt s i).erase s,
              cum (Mf (momS (mu j a y)) h) B * Mf (momS (mu j a y)) h (s \ B))
          (dM j a x h s - ∑ B ∈ (pt s i).erase s, (D B * M (s \ B) + cum M B * dM j a x h (s \ B))) x := by
        refine (hasDerivAt_Mf hp2 hψ h s).sub (HasDerivAt.fun_sum fun B hB => ?_)
        have hB' := mem_erase.1 hB
        have hBs := (mem_pt.1 hB'.2).1
        exact (ih B (Finset.ssubset_iff_subset_ne.2 ⟨hBs, hB'.1⟩) ⟨i, (mem_pt.1 hB'.2).2⟩).mul
          (hasDerivAt_Mf hp2 hψ h (s \ B))
      refine (hder.congr_of_eventuallyEq hrec).congr_deriv ?_
      have hdM : dM j a x h s = ∑ B ∈ pt s i, (D B * M (s \ B) + cum M B * dM j a x h (s \ B)) := by
        have hu : ∀ u : V, Mf (momS (mu j a x)) (addm h u) (Finset.insertNone s)
            = ∑ B ∈ pt s i, (cum (Mf (momS (mu j a x)) (addm h u)) (Finset.insertNone B) * M (s \ B)
              + cum M B * Mf (momS (mu j a x)) (addm h u) (Finset.insertNone (s \ B))) := by
          intro u
          set Mu := Mf (momS (mu j a x)) (addm h u) with hMu
          have hMu0 : Mu ∅ = 1 := Mf_empty (momS_zero h0) _
          rw [cum_rec Mu hMu0 (Finset.insertNone s) (some i) (by simpa using hi), sum_pt_insertNone]
          refine sum_congr rfl fun B hB => ?_
          have e1 : Finset.insertNone s \ Finset.insertNone B = (s \ B).map Function.Embedding.some := by
            ext (_ | k) <;> simp
          have e2 : Finset.insertNone s \ B.map Function.Embedding.some = Finset.insertNone (s \ B) := by
            ext (_ | k) <;> simp
          have e3 : cum Mu (B.map Function.Embedding.some) = cum M B := by
            rw [← cum_map Mu hMu0]
            exact congrArg (fun f => cum f B) (funext fun C => Mf_addm_some _ h u C)
          have e4 : Mu ((s \ B).map Function.Embedding.some) = M (s \ B) := Mf_addm_some _ h u _
          rw [e1, e2, e3, e4]
        have hMs : M s = ∑ B ∈ pt s i, cum M B * M (s \ B) := cum_rec M hM0 s i hi
        unfold dM
        rw [sum_sub_distrib]
        simp only [hu, ← hMx]
        rw [sum_comm]
        have : ∑ _u : V, mu j a x 1 * M s
            = ∑ B ∈ pt s i, cum M B * ∑ _u : V, mu j a x 1 * M (s \ B) := by
          rw [sum_const, hMs, mul_sum, smul_sum]
          refine sum_congr rfl fun B _ => ?_
          rw [sum_const, mul_smul_comm, mul_left_comm]
        rw [this, ← sum_sub_distrib]
        refine sum_congr rfl fun B _ => ?_
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib]
        simp only [hD]
        ring
      have h00 : dM j a x h ∅ = 0 := by
        have e : (fun y => Mf (momS (mu j a y)) h ∅) =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
          filter_upwards [hev] with y hy
          exact Mf_empty (momS_zero (mu_zero hy)) h
        exact (hasDerivAt_Mf hp2 hψ h ∅).unique ((hasDerivAt_const x (1 : ℂ)).congr_of_eventuallyEq e)
      rw [hdM, ← add_sum_erase _ _ hsmem, sdiff_self, bot_eq_empty, hM0, h00, mul_one, mul_zero,
        add_zero, add_sub_cancel_right]
  have := key univ univ_nonempty
  unfold kap
  refine this.congr_deriv (sum_congr rfl fun u _ => ?_)
  congr 1

end

end BoundedDegree.Local
