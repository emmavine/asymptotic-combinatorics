module

public import OneFactorizations.MiddleDegree.Final

@[expose] public section

/-!
# The enumeration of regular graphs of the middle degree, without hypothesis
-/

namespace OneFactorizations.MiddleDegree

open Finset MeasureTheory ProbabilityTheory Real Filter
open OneFactorizations.Entropy OneFactorizations.RegularGraphs
open scoped Classical Topology NNReal ENNReal

noncomputable section

variable {N : ℕ}

/-! ## The translation by `π` -/

def sh (x : ℝ) : ℝ := if x ≤ 0 then x + π else x - π

def tau (θ : Fin N → ℝ) : Fin N → ℝ := fun j => sh (θ j)

lemma measurable_sh : Measurable sh :=
  Measurable.ite measurableSet_Iic (measurable_id.add_const _) (measurable_id.sub_const _)

lemma measurePreserving_sh :
    MeasurePreserving sh (volume.restrict (Set.Ioc (-π) π))
      (volume.restrict (Set.Ioc (-π) π)) := by
  refine ⟨measurable_sh, ?_⟩
  have hp := pi_pos
  have hsplit : volume.restrict (Set.Ioc (-π) π) =
      volume.restrict (Set.Ioc (-π) 0) + volume.restrict (Set.Ioc 0 π) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (show -π ≤ 0 by linarith) hp.le,
      Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have h1 : (volume.restrict (Set.Ioc (-π) 0)).map sh = volume.restrict (Set.Ioc 0 π) := by
    have e : sh =ᵐ[volume.restrict (Set.Ioc (-π) 0)] fun x => x + π :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        unfold sh; rw [if_pos hx.2]
    rw [Measure.map_congr e]
    have h := (measurePreserving_add_right (volume : Measure ℝ) π).restrict_preimage
      (measurableSet_Ioc (a := 0) (b := π))
    rw [Set.preimage_add_const_Ioc, zero_sub, sub_self] at h
    exact h.map_eq
  have h2 : (volume.restrict (Set.Ioc 0 π)).map sh = volume.restrict (Set.Ioc (-π) 0) := by
    have e : sh =ᵐ[volume.restrict (Set.Ioc 0 π)] fun x => x + -π :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        unfold sh; rw [if_neg (not_le.2 hx.1), sub_eq_add_neg]
    rw [Measure.map_congr e]
    have h := (measurePreserving_add_right (volume : Measure ℝ) (-π)).restrict_preimage
      (measurableSet_Ioc (a := -π) (b := 0))
    rw [Set.preimage_add_const_Ioc, sub_neg_eq_add, sub_neg_eq_add, neg_add_cancel,
      zero_add] at h
    exact h.map_eq
  rw [hsplit, Measure.map_add _ _ measurable_sh, h1, h2, add_comm]

lemma measurePreserving_tau :
    MeasurePreserving (tau (N := N)) (volume.restrict (box N)) (volume.restrict (box N)) := by
  rw [volume_box_restrict]
  exact measurePreserving_pi (fun _ => volume.restrict (Set.Ioc (-π) π))
    (fun _ => volume.restrict (Set.Ioc (-π) π)) fun _ => measurePreserving_sh

lemma integral_tau {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin N → ℝ) → E} (hf : StronglyMeasurable f) :
    ∫ θ in box N, f (tau θ) = ∫ θ in box N, f θ := by
  have h := measurePreserving_tau (N := N)
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

/-- Shifting every angle by an odd multiple of `π` does not change the integrand. -/
lemma Fc_shift (n : ℕ) (θ : Fin (2 * n) → ℝ) (m : Fin (2 * n) → ℤ) (hm : ∀ j, Odd (m j)) :
    Fc (fun j => θ j + m j * π) = Fc θ := by
  have h2 : (2 : ℂ) ^ ((2 * n).choose 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  refine mul_left_cancel₀ h2 ?_
  rw [← prod_one_add_exp, ← prod_one_add_exp]
  refine sum_congr rfl fun E _ => ?_
  have hk : Even (∑ j, ((deg E j : ℤ) - n) * m j) := by
    have e : ∑ j, ((deg E j : ℤ) - n) * m j =
        (∑ j, ((deg E j : ℤ) - n) * (m j - 1)) + ∑ j, ((deg E j : ℤ) - n) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine Even.add ?_ ?_
    · refine Finset.even_sum _ fun j _ => ?_
      exact Even.mul_left ((hm j).sub_odd odd_one) _
    · have h1 : ∑ j, deg E j = 2 * E.card := by
        have h := sum_ends E (fun _ => (1 : ℝ))
        simp only [mul_one, sum_const, nsmul_eq_mul] at h
        have : ((∑ j, deg E j : ℕ) : ℝ) = ((2 * E.card : ℕ) : ℝ) := by
          push_cast; rw [← h]; ring
        exact_mod_cast this
      have h3 : ∑ j, ((deg E j : ℤ) - n) = 2 * ((E.card : ℤ) - n * n) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Nat.cast_sum, h1]
        push_cast; ring
      rw [h3]
      exact even_two_mul _
  obtain ⟨k, hk⟩ := hk
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  have e : ∑ j, (((deg E j : ℤ) - n : ℤ) : ℂ) * Complex.I * ((θ j + m j * π : ℝ) : ℂ) =
      (∑ j, (((deg E j : ℤ) - n : ℤ) : ℂ) * Complex.I * (θ j : ℂ)) +
        (k : ℂ) * (2 * π * Complex.I) := by
    have h := congrArg (fun t : ℤ => (t : ℂ)) hk
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add] at h
    rw [show (k : ℂ) * (2 * π * Complex.I) = ((k : ℂ) + k) * (π * Complex.I) by ring, ← h,
      sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma Fc_tau (n : ℕ) (θ : Fin (2 * n) → ℝ) : Fc (tau θ) = Fc θ := by
  have e : tau θ = fun j => θ j + ((if θ j ≤ 0 then 1 else -1 : ℤ) : ℝ) * π := by
    funext j
    unfold tau sh
    split_ifs
    · push_cast; ring
    · push_cast; ring
  rw [e]
  exact Fc_shift n θ _ fun j => by
    split_ifs
    · exact odd_one
    · exact odd_one.neg

lemma norm_Fc (θ : Fin N → ℝ) : ‖Fc θ‖ = |Pc θ| := by
  unfold Fc
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have : (-(Complex.I / 2) * (Sm θ : ℂ)).re = 0 := by
    simp [Complex.div_re, Complex.div_im]
  rw [this, Real.exp_zero, mul_one]

lemma abs_Pc_tau (n : ℕ) (θ : Fin (2 * n) → ℝ) : |Pc (tau θ)| = |Pc θ| := by
  rw [← norm_Fc, ← norm_Fc, Fc_tau]

lemma Cs_tau (θ : Fin N → ℝ) : Cs (tau θ) = -Cs θ := by
  unfold Cs tau sh
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · exact Real.cos_add_pi _
  · exact Real.cos_sub_pi _

lemma tau_not_small (hN : 0 < N) {θ : Fin N → ℝ} (hθ : θ ∈ small N) : tau θ ∉ small N := by
  intro h
  have h1 := abs_le.1 (hθ ⟨0, hN⟩)
  have h2 := abs_le.1 (h ⟨0, hN⟩)
  have := pi_gt_three
  unfold tau sh dl at *
  split_ifs at h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The decomposition of the integral -/

/-- What is left of the box. -/
def restS (N : ℕ) : Set (Fin N → ℝ) := (small N ∪ tau ⁻¹' small N)ᶜ

def bR (N : ℕ) : ℝ :=
  (2 * π) ^ N * Real.exp (-(et * (N : ℝ) ^ 2 - 2 * N) / 8) +
    2 * (Real.exp 2 * Zs N * ((1 + qN N) ^ N - 1))

lemma measurableSet_small' : MeasurableSet (small N) := measurableSet_small

lemma measurable_tau : Measurable (tau (N := N)) :=
  measurable_pi_iff.2 fun j => measurable_sh.comp (measurable_pi_apply j)

lemma volume_box : (volume.restrict (box N)).real Set.univ = (2 * π) ^ N := by
  rw [measureReal_restrict_apply_univ]
  unfold box Measure.real
  rw [volume_pi_pi]
  simp only [Real.volume_Ioc, prod_const, card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, sub_neg_eq_add, ENNReal.toReal_ofReal (by positivity), two_mul]

lemma integrableOn_Fc : IntegrableOn (Fc (N := N)) (box N) := integrable_box continuous_Fc

lemma integral_decomp (n : ℕ) (hn : 8 ≤ n) :
    ‖(∫ θ in box (2 * n), Fc θ) - 2 * ((Zs (2 * n) : ℂ) * Jn (2 * n))‖ ≤ bR (2 * n) := by
  have hN : 16 ≤ 2 * n := by omega
  set S := small (2 * n) with hS
  set S' := tau ⁻¹' small (2 * n) with hS'
  have mS : MeasurableSet S := measurableSet_small'
  have mS' : MeasurableSet S' := measurable_tau mS
  have i1 : IntegrableOn (S.indicator Fc) (box (2 * n)) := integrableOn_Fc.indicator mS
  have i2 : IntegrableOn (S'.indicator Fc) (box (2 * n)) := integrableOn_Fc.indicator mS'
  have i3 : IntegrableOn ((restS (2 * n)).indicator Fc) (box (2 * n)) :=
    integrableOn_Fc.indicator (mS.union mS').compl
  have split : ∀ θ, Fc θ = S.indicator Fc θ + S'.indicator Fc θ +
      (restS (2 * n)).indicator Fc θ := by
    intro θ
    have hd : θ ∈ S → θ ∉ S' := fun h => tau_not_small (by omega) h
    by_cases h1 : θ ∈ S
    · have h2 := hd h1
      have h3 : θ ∉ restS (2 * n) := fun c => c (Or.inl h1)
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
        add_zero, add_zero]
    · by_cases h2 : θ ∈ S'
      · have h3 : θ ∉ restS (2 * n) := fun c => c (Or.inr h2)
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3,
          add_zero, zero_add]
      · have h3 : θ ∈ restS (2 * n) := fun c => c.elim h1 h2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3,
          zero_add, zero_add]
  have e2 : ∫ θ in box (2 * n), S'.indicator Fc θ = ∫ θ in box (2 * n), S.indicator Fc θ := by
    rw [← integral_tau (f := S.indicator Fc) (continuous_Fc.stronglyMeasurable.indicator mS)]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    dsimp only
    by_cases h : θ ∈ S'
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show tau θ ∈ S from h), Fc_tau]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show tau θ ∉ S from h)]
  have e : (∫ θ in box (2 * n), Fc θ) - 2 * ((Zs (2 * n) : ℂ) * Jn (2 * n)) =
      ∫ θ in box (2 * n), (restS (2 * n)).indicator Fc θ := by
    have i12 : IntegrableOn (fun θ => S.indicator Fc θ + S'.indicator Fc θ) (box (2 * n)) :=
      i1.add i2
    rw [integral_congr_ae (μ := volume.restrict (box (2 * n))) (Eventually.of_forall split),
      integral_add i12 i3, integral_add i1 i2, e2, integral_small hN]
    ring
  rw [e]
  set h : (Fin (2 * n) → ℝ) → ℝ := (nearSet (2 * n)).indicator fun θ => |Pc θ| with hh
  set c : ℝ := Real.exp (-(et * ((2 * n : ℕ) : ℝ) ^ 2 - 2 * ((2 * n : ℕ) : ℝ)) / 8) with hc
  have hsm : StronglyMeasurable h :=
    continuous_Pc.abs.stronglyMeasurable.indicator measurableSet_nearSet
  have ih : IntegrableOn h (box (2 * n)) :=
    (integrable_box continuous_Pc.abs).indicator measurableSet_nearSet
  have iht : IntegrableOn (fun θ => h (tau θ)) (box (2 * n)) := by
    have := (measurePreserving_tau (N := 2 * n)).integrable_comp hsm.aestronglyMeasurable
    exact this.2 ih
  have pt : ∀ θ, ‖(restS (2 * n)).indicator Fc θ‖ ≤ c + h θ + h (tau θ) := by
    intro θ
    have h0 : ∀ x, 0 ≤ h x := fun x => Set.indicator_nonneg (fun _ _ => abs_nonneg _) x
    have hc0 : 0 ≤ c := (Real.exp_pos _).le
    by_cases hr : θ ∈ restS (2 * n)
    swap
    · rw [Set.indicator_of_notMem hr, norm_zero]
      have := h0 θ; have := h0 (tau θ); linarith
    rw [Set.indicator_of_mem hr, norm_Fc]
    have hr1 : ¬ ∀ j, |θ j| ≤ dl := fun c => hr (Or.inl c)
    have hr2 : ¬ ∀ j, |tau θ j| ≤ dl := fun c => hr (Or.inr c)
    by_cases hC : |Cs θ| ≤ (1 - et) * ((2 * n : ℕ) : ℝ)
    · have h1 : |Pc θ| ≤ c := Pc_far θ hC
      have := h0 θ; have := h0 (tau θ); linarith
    · rcases lt_abs.1 (not_le.1 hC) with hp | hp
      · have m : θ ∈ nearSet (2 * n) := ⟨hp.le, hr1⟩
        have h1 : h θ = |Pc θ| := Set.indicator_of_mem m _
        have := h0 (tau θ); linarith
      · have m : tau θ ∈ nearSet (2 * n) := ⟨by rw [Cs_tau]; exact hp.le, hr2⟩
        have h1 : h (tau θ) = |Pc θ| := by
          rw [hh, Set.indicator_of_mem m, abs_Pc_tau]
        have := h0 θ; linarith
  have ic : IntegrableOn (fun _ : Fin (2 * n) → ℝ => c) (box (2 * n)) :=
    integrable_box continuous_const
  have ich : IntegrableOn (fun θ => c + h θ) (box (2 * n)) := ic.add ih
  refine (norm_integral_le_of_norm_le (g := fun θ => c + h θ + h (tau θ)) (ich.add iht)
    (Eventually.of_forall pt)).trans ?_
  rw [integral_add ich iht, integral_add ic ih, integral_tau hsm, integral_const, volume_box,
    smul_eq_mul]
  have := integral_nearSet_le hN
  rw [← hh] at this
  unfold bR
  rw [← hc]
  linarith

/-! ## The number of graphs -/

/-- The ratio of the number of graphs to the Gaussian scale. -/
def Rn (n : ℕ) : ℝ :=
  (regs (2 * n) n).card * (2 * π) ^ (2 * n) / ((2 : ℝ) ^ ((2 * n).choose 2) * Zs (2 * n))

lemma tendsto_two_mul : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id

lemma tendsto_bR : Tendsto (fun N : ℕ => bR N / Zs N) atTop (𝓝 0) := by
  have h := tendsto_far1.add (tendsto_near_bound.const_mul (2 * Real.exp 2))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 16] with N hN
  have := (Zs_pos hN).ne'
  unfold bR
  field_simp

theorem tendsto_Rn : Tendsto Rn atTop (𝓝 (√2 * Real.exp (-(3 / 4)))) := by
  have hJ := (tendsto_Jn.comp tendsto_two_mul).const_mul (2 : ℂ)
  have hE : Tendsto (fun n => (Rn n : ℂ) - 2 * Jn (2 * n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_bR.comp tendsto_two_mul)
    filter_upwards [eventually_ge_atTop 8] with n hn
    have hZ := Zs_pos (show 16 ≤ 2 * n by omega)
    have hZ' : (Zs (2 * n) : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
    have h2 : (2 : ℂ) ^ ((2 * n).choose 2) ≠ 0 := pow_ne_zero _ two_ne_zero
    have e : (Rn n : ℂ) - 2 * Jn (2 * n) =
        ((∫ θ in box (2 * n), Fc θ) - 2 * ((Zs (2 * n) : ℂ) * Jn (2 * n))) / Zs (2 * n) := by
      have h := card_regs_integral n
      unfold Rn
      push_cast
      rw [h]
      field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
    exact div_le_div_of_nonneg_right (integral_decomp n hn) hZ.le
  have h := hE.add hJ
  have e : (0 : ℂ) + 2 * ((Real.exp (-(3 / 4)) / √2 : ℝ) : ℂ) =
      ((√2 * Real.exp (-(3 / 4)) : ℝ) : ℂ) := by
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have h3 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have : 2 * (Real.exp (-(3 / 4)) / √2) = √2 * Real.exp (-(3 / 4)) := by
      field_simp
      rw [sq, h2]
    rw [zero_add, ← this]; push_cast; ring
  rw [e] at h
  have h' := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.ofReal_re] at h'
  refine h'.congr fun n => ?_
  simp [Function.comp]

/-! ## Stirling to second order -/

lemma stirR_eq {m : ℕ} (hm : m ≠ 0) :
    stirR m = Real.log (Stirling.stirlingSeq m) - Real.log (√π) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hp := pi_pos
  rw [Stirling.log_stirlingSeq_formula]
  unfold stirR
  rw [Real.log_sqrt hp.le,
    Real.log_mul (by positivity : (2 : ℝ) * π ≠ 0) hm'.ne',
    Real.log_mul two_ne_zero hp.ne', Real.log_mul two_ne_zero hm'.ne',
    Real.log_div hm'.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

lemma sdiff_bounds (m : ℕ) :
    1 / (12 * ((m : ℝ) + 2)) - 1 / (12 * ((m : ℝ) + 3)) ≤
        stirR (m + 1) - stirR (m + 2) ∧
      stirR (m + 1) - stirR (m + 2) ≤ 1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 2)) := by
  have h := Stirling.log_stirlingSeq_sdiff_hasSum m
  have e : stirR (m + 1) - stirR (m + 2) =
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
    rw [stirR_eq (by omega), stirR_eq (by omega)]; ring
  rw [e]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set q : ℝ := (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hq
  have hq' : q = 1 / (2 * (m : ℝ) + 3) ^ 2 := by
    rw [hq, div_pow, one_pow]; push_cast; ring
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq', div_lt_one (by positivity)]
    nlinarith
  constructor
  · have h1 := le_hasSum h 0 fun k _ => by positivity
    refine le_trans ?_ h1
    have e1 : (1 : ℝ) / (2 * ((0 + 1 : ℕ) : ℝ) + 1) * q ^ (0 + 1) = q / 3 := by
      norm_num; ring
    rw [e1, hq']
    have e2 : 1 / (12 * ((m : ℝ) + 2)) - 1 / (12 * ((m : ℝ) + 3)) =
        1 / (12 * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
      have : (m : ℝ) + 2 ≠ 0 := by positivity
      have : (m : ℝ) + 3 ≠ 0 := by positivity
      field_simp
      ring
    rw [e2, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  · have hg : HasSum (fun k : ℕ => q / 3 * q ^ k) (q / 3 * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
    have h1 := hasSum_le (fun k => ?_) h hg
    · refine h1.trans (le_of_eq ?_)
      have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h4 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
      have h5 : 1 - q = 4 * ((m : ℝ) + 1) * ((m : ℝ) + 2) / (2 * (m : ℝ) + 3) ^ 2 := by
        rw [hq']; field_simp; ring
      rw [h5, hq']
      field_simp
      ring
    · have h3 : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 3 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        push_cast
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
      refine (mul_le_mul_of_nonneg_right h3 (pow_nonneg hq0 _)).trans (le_of_eq ?_)
      rw [pow_succ]; ring

lemma stirR_bounds (m : ℕ) :
    1 / (12 * ((m : ℝ) + 2)) ≤ stirR (m + 1) ∧ stirR (m + 1) ≤ 1 / (12 * ((m : ℝ) + 1)) := by
  have hlim : ∀ c : ℕ, Tendsto (fun k : ℕ => 1 / (12 * (((m + k : ℕ) : ℝ) + c))) atTop (𝓝 0) := by
    intro c
    refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) ?_)
    refine tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun k => by simp) tendsto_id
  have hs : Tendsto (fun k : ℕ => stirR (m + k + 1)) atTop (𝓝 0) :=
    tendsto_stirR.comp (tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id)
  have lo : ∀ k : ℕ, stirR (m + 1) - stirR (m + k + 1) ≥
      1 / (12 * ((m : ℝ) + 2)) - 1 / (12 * (((m + k : ℕ) : ℝ) + 2)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := (sdiff_bounds (m + k)).1
      rw [show m + (k + 1) + 1 = m + k + 2 by omega]
      have e : ((m + (k + 1) : ℕ) : ℝ) + 2 = ((m + k : ℕ) : ℝ) + 3 := by push_cast; ring
      rw [e]
      linarith
  have up : ∀ k : ℕ, stirR (m + 1) - stirR (m + k + 1) ≤
      1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * (((m + k : ℕ) : ℝ) + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := (sdiff_bounds (m + k)).2
      rw [show m + (k + 1) + 1 = m + k + 2 by omega]
      have e : ((m + (k + 1) : ℕ) : ℝ) + 1 = ((m + k : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [e]
      linarith
  constructor
  · have h1 := (hlim 2).const_sub (1 / (12 * ((m : ℝ) + 2)))
    have h2 := hs.const_sub (stirR (m + 1))
    rw [sub_zero] at h1 h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => by exact_mod_cast lo k
  · have h1 := (hlim 1).const_sub (1 / (12 * ((m : ℝ) + 1)))
    have h2 := hs.const_sub (stirR (m + 1))
    rw [sub_zero] at h1 h2
    exact le_of_tendsto_of_tendsto' h2 h1 fun k => by exact_mod_cast up k

lemma tendsto_mul_stirR : Tendsto (fun m : ℕ => (m : ℝ) * stirR m) atTop (𝓝 (1 / 12)) := by
  have h1 : Tendsto (fun m : ℕ => 1 / 12 - (1 / 12) / (m : ℝ)) atTop (𝓝 (1 / 12 - 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)).const_sub _
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := mul_le_mul_of_nonneg_left (stirR_bounds k).1
      (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
    push_cast
    refine le_trans (sub_nonneg.1 ?_) h
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have e : ((k : ℝ) + 1) * (1 / (12 * ((k : ℝ) + 2))) - (1 / 12 - 1 / 12 / ((k : ℝ) + 1)) =
        1 / (12 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp
      ring
    rw [e]
    positivity
  · filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := mul_le_mul_of_nonneg_left (stirR_bounds k).2
      (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
    push_cast
    refine h.trans (le_of_eq ?_)
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-! ## The comparison with the main term -/

/-- The logarithm of the Gaussian scale minus that of the main term. -/
def Hn (n : ℕ) : ℝ :=
  ((2 * n).choose 2 : ℝ) * Real.log 2 + Real.log (Zs (2 * n)) - (2 * n : ℕ) * Real.log (2 * π)
    - ((2 * n).choose 2 : ℝ) * (xn n * Real.log (xn n) + (1 - xn n) * Real.log (1 - xn n))
    - (2 * n : ℕ) * Real.log ((2 * n - 1).choose n)

lemma log_choose_mid {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((2 * n - 1).choose n) =
      2 * n * Real.log 2 - (Real.log π + Real.log n) / 2 - Real.log 2
        + (stirR (2 * n) - 2 * stirR n) := by
  have e : 2 * ((2 * n - 1).choose n * n.factorial * n.factorial) = (2 * n).factorial := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - (k + 1) = k by omega] at h
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.factorial_succ (2 * k + 1), ← h, Nat.factorial_succ k]
    ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < ((2 * n - 1).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2 * n - 1 by omega)
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have l := congrArg (fun t : ℕ => Real.log (t : ℝ)) e
  simp only [Nat.cast_mul, Nat.cast_ofNat] at l
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul (by positivity) hf.ne',
    Real.log_mul hc.ne' hf.ne'] at l
  have s1 : Real.log n.factorial =
      stirR n + (n * Real.log n - n + Real.log (2 * π * n) / 2) := by unfold stirR; ring
  have s2 : Real.log (2 * n).factorial = stirR (2 * n) +
      ((2 * n : ℕ) * Real.log (2 * n : ℕ) - (2 * n : ℕ) + Real.log (2 * π * (2 * n : ℕ)) / 2) := by
    unfold stirR; ring
  rw [s1, s2] at l
  have hp := pi_pos
  push_cast at l
  rw [Real.log_mul (by positivity : (2 : ℝ) * π ≠ 0) hn0.ne',
    Real.log_mul (by positivity : (2 : ℝ) * π ≠ 0) (by positivity : (2 : ℝ) * n ≠ 0),
    Real.log_mul two_ne_zero hp.ne', Real.log_mul two_ne_zero hn0.ne'] at l
  linear_combination l

lemma Hn_eq {n : ℕ} (hn : 8 ≤ n) :
    Hn n = (2 * (n : ℝ) ^ 2 - n) * Real.log (1 - 1 / (2 * n))
      - (n : ℝ) ^ 2 * Real.log (1 - 1 / n)
      - 2 * n * (stirR (2 * n) - 2 * stirR n) := by
  have h : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := pi_pos
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have l1 : Real.log (1 - 1 / (n : ℝ)) = Real.log ((n : ℝ) - 1) - Real.log n := by
    rw [← Real.log_div h1.ne' hn0]; congr 1; field_simp
  have l2 : Real.log (1 - 1 / (2 * (n : ℝ))) =
      Real.log (2 * (n : ℝ) - 1) - (Real.log 2 + Real.log n) := by
    rw [← Real.log_mul two_ne_zero hn0, ← Real.log_div h2.ne' (by positivity)]
    congr 1; field_simp
  have x1 : xn n = n / (2 * (n : ℝ) - 1) := rfl
  have x2 : 1 - xn n = ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
    rw [x1, eq_div_iff h2.ne', sub_mul, div_mul_cancel₀ _ h2.ne']; ring
  have lZ : Real.log (Zs (2 * n)) = n * (Real.log 2 + Real.log 2 + Real.log π
      - Real.log ((n : ℝ) - 1)) := by
    unfold Zs
    have e : 8 * π / (((2 * n : ℕ) : ℝ) - 2) = (2 * 2 * π) / ((n : ℝ) - 1) := by
      push_cast
      rw [show 2 * (n : ℝ) - 2 = 2 * ((n : ℝ) - 1) by ring]
      have := h1.ne'
      field_simp
      ring
    rw [e, Real.log_pow, Real.log_sqrt (by positivity), Real.log_div (by positivity) h1.ne',
      Real.log_mul (by positivity) hp.ne', Real.log_mul two_ne_zero two_ne_zero]
    push_cast; ring
  have hC : (((2 * n).choose 2 : ℕ) : ℝ) = n * (2 * n - 1) := by
    rw [Nat.cast_choose_two]; push_cast; ring
  unfold Hn
  rw [lZ, hC, x2, x1, log_choose_mid (by omega), l1, l2,
    Real.log_div hn0 h2.ne', Real.log_div h1.ne' h2.ne', Real.log_mul two_ne_zero hp.ne']
  have e : ∀ A B : ℝ, (n : ℝ) * (2 * n - 1) *
      ((n : ℝ) / (2 * n - 1) * A + ((n : ℝ) - 1) / (2 * n - 1) * B) =
      n * (n * A + (n - 1) * B) := by
    intro A B
    have h3 := h2.ne'
    field_simp
    exact mul_div_cancel_left₀ _ (by rwa [mul_comm] at h3)
  rw [e]
  push_cast
  ring

lemma tendsto_mul_log : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - 1 / n)) atTop (𝓝 (-1)) := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - 1 / n) + 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => 2 / (n : ℝ)) ?_
      (tendsto_const_div_atTop_nhds_zero_nat 2)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hx : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h
    have h1 := log_one_sub_two (x := 1 / (n : ℝ)) (by positivity) hx
    have e : (n : ℝ) * Real.log (1 - 1 / n) + 1 =
        n * (Real.log (1 - 1 / n) + 1 / n) := by field_simp
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos hn0]
    refine (mul_le_mul_of_nonneg_left h1 hn0.le).trans (le_of_eq ?_)
    field_simp
  have h := h0.sub_const 1
  rw [zero_sub] at h
  exact h.congr fun n => by ring

lemma tendsto_Hn : Tendsto Hn atTop (𝓝 1) := by
  have s1 : Tendsto (fun n : ℕ => (n : ℝ) * stirR n) atTop (𝓝 (1 / 12)) := tendsto_mul_stirR
  have s2 : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) * stirR (2 * n)) atTop (𝓝 (1 / 12)) :=
    tendsto_mul_stirR.comp tendsto_two_mul
  have h := (((tendsto_logPart.sub_const (1 / 4)).sub tendsto_mul_log).sub
    (s2.sub (s1.const_mul 4)))
  rw [show (0 : ℝ) - 1 / 4 - -1 - (1 / 12 - 4 * (1 / 12)) = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with n hn
  rw [Hn_eq hn]
  push_cast
  ring

/-- **The number of `n`-regular graphs on `2n` vertices**, in logarithmic form. -/
theorem tendsto_dlt : Tendsto dlt atTop (𝓝 0) := by
  have hL : (0 : ℝ) < √2 * Real.exp (-(3 / 4)) :=
    mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)
  have h := ((tendsto_Rn.log hL.ne').add tendsto_Hn).sub_const (Real.log 2 / 2 + 1 / 4)
  have e0 : Real.log (√2 * Real.exp (-(3 / 4))) + 1 - (Real.log 2 / 2 + 1 / 4) = 0 := by
    rw [Real.log_mul (Real.sqrt_pos.2 two_pos).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_sqrt (by norm_num)]
    ring
  rw [e0] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 8, tendsto_Rn.eventually_const_lt hL] with n hn hR
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := pi_pos
  have hZ := Zs_pos (show 16 ≤ 2 * n by omega)
  have hx0 : 0 < xn n := by
    unfold xn; exact div_pos (by linarith) (by linarith)
  have hx1 : 0 < 1 - xn n := by
    have : xn n < 1 := by
      unfold xn; rw [div_lt_one (by linarith)]; linarith
    linarith
  have hch : (0 : ℝ) < ((2 * n - 1).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2 * n - 1 by omega)
  have hc : (0 : ℝ) < (regs (2 * n) n).card := by
    have h1 : 0 < ((regs (2 * n) n).card : ℝ) * (2 * π) ^ (2 * n) := by
      unfold Rn at hR
      rcases div_pos_iff.1 hR with h | h
      · exact h.1
      · have : (0 : ℝ) < (2 : ℝ) ^ ((2 * n).choose 2) * Zs (2 * n) := by positivity
        linarith [h.2]
    exact pos_of_mul_pos_left h1 (by positivity)
  have a := Real.rpow_pos_of_pos hx0 (xn n)
  have b := Real.rpow_pos_of_pos hx1 (1 - xn n)
  have lR : Real.log (Rn n) = Real.log ((regs (2 * n) n).card) + (2 * n : ℕ) * Real.log (2 * π)
      - (((2 * n).choose 2 : ℝ) * Real.log 2 + Real.log (Zs (2 * n))) := by
    unfold Rn
    rw [Real.log_div (mul_ne_zero hc.ne' (by positivity)) (mul_ne_zero (by positivity) hZ.ne'),
      Real.log_mul hc.ne' (by positivity), Real.log_mul (by positivity) hZ.ne',
      Real.log_pow, Real.log_pow]
  have lB : Real.log (√2 * (xn n ^ xn n * (1 - xn n) ^ (1 - xn n)) ^ ((2 * n).choose 2) *
      ((2 * n - 1).choose n : ℝ) ^ (2 * n)) =
      Real.log 2 / 2 + ((2 * n).choose 2 : ℝ) *
        (xn n * Real.log (xn n) + (1 - xn n) * Real.log (1 - xn n))
        + (2 * n : ℕ) * Real.log ((2 * n - 1).choose n) := by
    have s : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    rw [Real.log_mul (mul_ne_zero s (pow_ne_zero _ (mul_ne_zero a.ne' b.ne')))
        (pow_ne_zero _ hch.ne'),
      Real.log_mul s (pow_ne_zero _ (mul_ne_zero a.ne' b.ne')), Real.log_pow, Real.log_pow,
      Real.log_mul a.ne' b.ne', Real.log_rpow hx0, Real.log_rpow hx1,
      Real.log_sqrt (by norm_num)]
  have hB : √2 * (xn n ^ xn n * (1 - xn n) ^ (1 - xn n)) ^ ((2 * n).choose 2) *
      ((2 * n - 1).choose n : ℝ) ^ (2 * n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.sqrt_pos.2 two_pos).ne'
      (pow_ne_zero _ (mul_ne_zero a.ne' b.ne'))) (pow_ne_zero _ hch.ne')
  unfold dlt
  rw [Real.log_div hc.ne' hB, lB, lR]
  unfold Hn
  ring

end

end OneFactorizations.MiddleDegree
