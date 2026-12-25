module

public import HyperTours.Prob.CompletionProof

/-!
# Lemma 6.2: the probabilistic part
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace HyperTours

open Tours Cyc

lemma measurable_wt' (s : ℝ) (d : ℕ) (e : Sym2 (Cube d)) :
    Measurable fun Y => wt s d Y e :=
  (measurable_const.mul ((measurable_pi_apply e).max measurable_const)).pow_const _

/-- The probability that the test (5.4) fails, for one map. -/
lemma test_prob {d : ℕ} (hd1 : 1 ≤ d) (π : Cube d → Cube d) {H u Kst c1 : ℝ} {J0 N D0 : ℕ}
    (M0 : (Sym2 (Cube d) → ℝ) → Finset (Sym2 (Cube d)))
    (hMm : ∀ e, MeasurableSet {Y | e ∈ M0 Y})
    (hMe : ∀ Y, ∀ e ∈ M0 Y, e ∈ (Q d).edgeSet) (hMd : ∀ Y v, #{e ∈ M0 Y | v ∈ e} ≤ 2)
    (hMdep : ∀ Y Y' : Sym2 (Cube d) → ℝ, (∀ e ∈ (Q d).edgeSet, Y e = Y' e) → M0 Y = M0 Y')
    (hMbd : ∀ v : Cube d, isEvenV v → ∀ Y Y' : Sym2 (Cube d) → ℝ,
      (∀ e, v ∉ e → Y e = Y' e) → #(symmDiff (M0 Y) (M0 Y')) ≤ D0)
    (hH : 0 < H) (hu : 0 < u) (hKst : H * 2 ^ J0 = Kst)
    (hN : 8 * Kst ≤ N * (u / 16))
    (hmean : ∀ q : Ed d → ℝ, (∀ a, |q a| ≤ 4 * Kst) →
      |∫ Y, ∑ a, dens (M0 Y) a * q a ∂marks d| ≤ u * (2 ^ d / 2) / 2)
    (hc1 : c1 = u ^ 2 / (8 * (4 * Kst * (D0 + 1)) ^ 2)) :
    (marks d).real {Y | ¬ Test π H u J0 (M0 Y)}
      ≤ J0 * (Real.exp (((#(univ.image π) : ℕ):ℝ) * (-Real.log (1 / (d:ℝ) ^ 2))
          + (Fintype.card (Ed d × Fin (N+1)) : ℝ) * (1 / (d:ℝ) ^ 2))
        * (2 * Real.exp (-c1 * (2 ^ d / 2)))) := by
  classical
  set m : ℝ := 2 ^ d / 2 with hm
  have hm0 : 0 < m := by positivity
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hKst0 : 0 < Kst := by rw [← hKst]; positivity
  have hγ : (0:ℝ) < u / 16 := by positivity
  -- one array
  have hone : ∀ q : Ed d → ℝ, (∀ a, |q a| ≤ 4 * Kst) →
      (marks d).real {Y | 3 * (u * m) / 4 ≤ |∑ a, dens (M0 Y) a * q a|}
        ≤ 2 * Real.exp (-c1 * m) := by
    intro q hq
    set F : (Sym2 (Cube d) → ℝ) → ℝ := fun Y => ∑ a, dens (M0 Y) a * q a with hF
    have hFm : Measurable F := by
      refine Finset.measurable_sum _ fun a _ => Measurable.mul_const ?_ _
      unfold dens
      exact (Measurable.ite (hMm _) measurable_const measurable_const).sub_const _
    have hFdep : ∀ Y Y' : Sym2 (Cube d) → ℝ, (∀ e ∈ (Q d).edgeSet, Y e = Y' e) → F Y = F Y' :=
      fun Y Y' h => by simp only [hF, hMdep Y Y' h]
    set c : ℝ := 4 * Kst * (D0 + 1) with hc
    have hc0 : 0 < c := by positivity
    have hbd : ∀ v : Cube d, isEvenV v → ∀ Y Y' : Sym2 (Cube d) → ℝ,
        (∀ e, v ∉ e → Y e = Y' e) → |F Y - F Y'| ≤ c := by
      intro v hv Y Y' h
      set S := symmDiff (M0 Y) (M0 Y') with hS
      have hSe : ∀ e ∈ S, e ∈ (Q d).edgeSet := fun e he => by
        rcases Finset.mem_symmDiff.1 he with ⟨h, -⟩ | ⟨h, -⟩
        exacts [hMe _ _ h, hMe _ _ h]
      have h1 : |F Y - F Y'| ≤ ∑ a : Ed d, (if a.ed ∈ S then 4 * Kst else 0) := by
        simp only [hF]
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
        rw [← sub_mul, abs_mul]
        unfold dens
        rw [sub_sub_sub_cancel_right]
        by_cases c1 : a.ed ∈ M0 Y <;> by_cases c2 : a.ed ∈ M0 Y'
        · have : a.ed ∉ S := fun h => by
            rcases Finset.mem_symmDiff.1 h with ⟨-, h⟩ | ⟨-, h⟩
            exacts [h c2, h c1]
          simp [c1, c2, this]
        · have : a.ed ∈ S := Finset.mem_symmDiff.2 (Or.inl ⟨c1, c2⟩)
          simp [c1, c2, this, hq a]
        · have : a.ed ∈ S := Finset.mem_symmDiff.2 (Or.inr ⟨c2, c1⟩)
          simp [c1, c2, this, hq a]
        · have : a.ed ∉ S := fun h => by
            rcases Finset.mem_symmDiff.1 h with ⟨h, -⟩ | ⟨h, -⟩
            exacts [c1 h, c2 h]
          simp [c1, c2, this]
      refine h1.trans ?_
      rw [sum_ed_mem hSe (fun _ => 4 * Kst), sum_const, nsmul_eq_mul, hc, mul_comm (4 * Kst)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := hMbd v hv Y Y' h
      exact_mod_cast le_trans this (Nat.le_succ _)
    have ha : 0 ≤ u * m / 4 := by positivity
    have e1 := block_tail hd1 F hFm hFdep hc0 hbd ha
    have e2 := block_tail hd1 (fun Y => -F Y) hFm.neg (fun Y Y' h => by rw [hFdep Y Y' h]) hc0
      (fun v hv Y Y' h => by
        have := hbd v hv Y Y' h
        rwa [neg_sub_neg, abs_sub_comm]) ha
    have hexp : Real.exp (-(2 * (u * m / 4) ^ 2) / ((2 ^ d / 2) * c ^ 2))
        = Real.exp (-c1 * m) := by
      congr 1
      rw [← hm, hc1]
      change -(2 * (u * m / 4) ^ 2) / (m * c ^ 2) = -(u ^ 2 / (8 * c ^ 2)) * m
      field_simp
      ring
    rw [hexp] at e1 e2
    have hme := hmean q hq
    rw [abs_le] at hme
    have hsub : {Y | 3 * (u * m) / 4 ≤ |F Y|}
        ⊆ {Y | u * m / 4 ≤ F Y - ∫ W, F W ∂marks d}
          ∪ {Y | u * m / 4 ≤ -F Y - ∫ W, -F W ∂marks d} := by
      intro Y hY
      simp only [Set.mem_union, Set.mem_ofPred_eq, integral_neg] at hY ⊢
      have h2 : ∫ W, F W ∂marks d ≤ u * m / 2 := hme.2
      have h3 : -(u * m / 2) ≤ ∫ W, F W ∂marks d := hme.1
      rcases le_abs.1 hY with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans ?_)
    linarith
  -- patterns
  set X := Ed d × Fin (N+1) with hX
  set k := #(univ.image π) with hk
  set τ : ℕ → X → ℝ := fun i x => -(4 * (H * 2 ^ i)) + x.2.val * (u / 16) with hτ
  set dz : (Cube d → ℝ) → Ed d → ℝ := fun z a => z (π a.src) - z (π a.tgt) with hdz
  set pat : ℕ → (Cube d → ℝ) → Finset X := fun i z => univ.filter fun x => τ i x ≤ dz z x.1
    with hpat
  set A : ℕ → Finset (Finset X) := fun i => univ.filter fun S => ∃ z, pat i z = S with hA
  have hcard : ∀ i, (#(A i) : ℝ) ≤ Real.exp ((k:ℝ) * (-Real.log (1 / (d:ℝ) ^ 2))
      + (Fintype.card X : ℝ) * (1 / (d:ℝ) ^ 2)) := by
    intro i
    set I := univ.image π with hI
    have hmemI : ∀ v, π v ∈ I := fun v => mem_image_of_mem _ (mem_univ _)
    set φ : X → (I → ℝ) →ₗ[ℝ] ℝ := fun x =>
      LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨π x.1.src, hmemI _⟩
        - LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨π x.1.tgt, hmemI _⟩ with hφ
    have h1 := card_patterns_le φ (τ i) (A i) fun S hS => by
      obtain ⟨z, hz⟩ := (mem_filter.1 hS).2
      refine ⟨fun w => z w.1, fun x => ?_⟩
      rw [← hz]
      simp only [hpat, mem_filter, mem_univ, true_and, hφ, LinearMap.sub_apply,
        LinearMap.proj_apply, hdz]
    have h2 : Module.finrank ℝ (I → ℝ) = k := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    rw [h2] at h1
    have h3 : (#(A i) : ℝ) ≤ ∑ j ∈ Finset.Iic k, ((Fintype.card X).choose j : ℝ) := by
      exact_mod_cast h1
    have hx1 : (1:ℝ) / (d:ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by exact_mod_cast hd1)
    exact h3.trans (sum_choose_le _ _ _ (by positivity) hx1)
  -- representatives
  have hrep : ∀ i, ∀ S ∈ A i, ∃ z, pat i z = S := fun i S hS => (mem_filter.1 hS).2
  choose! rep hrep using hrep
  set bad : ℕ → Finset X → Set (Sym2 (Cube d) → ℝ) := fun i S =>
    {Y | 3 * (u * m) / 4 ≤ |∑ a, dens (M0 Y) a
      * clipR (4 * (H * 2 ^ i)) (dz (rep i S) a)|} with hbad
  have hsub : {Y | ¬ Test π H u J0 (M0 Y)} ⊆ ⋃ i ∈ range J0, ⋃ S ∈ A i, bad i S := by
    intro Y hY
    simp only [Set.mem_iUnion, mem_range]
    by_contra hc
    push Not at hc
    apply hY
    intro z i hi
    have hSA : pat i z ∈ A i := mem_filter.2 ⟨mem_univ _, z, rfl⟩
    have h1 := hc i hi (pat i z) hSA
    have h2 := hrep i _ hSA
    set z' := rep i (pat i z)
    set K := H * 2 ^ i with hK
    have hK0 : 0 ≤ K := by positivity
    have hKle : K ≤ Kst := by
      rw [← hKst, hK]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hi.le) hH.le
    have hclose : ∀ a, |clipR (4 * K) (dz z a) - clipR (4 * K) (dz z' a)| ≤ u / 16 := by
      intro a
      refine clip_close hγ hK0 (N := N) (le_trans (by linarith) hN) fun j => ?_
      have h3 := Finset.ext_iff.1 h2 (a, j)
      simp only [hpat, mem_filter, mem_univ, true_and] at h3
      exact h3.symm
    change |∑ a, dens (M0 Y) a * clipR (4 * K) (dz z a)| ≤ u * m
    have h4 : |∑ a, dens (M0 Y) a * clipR (4 * K) (dz z a)
        - ∑ a, dens (M0 Y) a * clipR (4 * K) (dz z' a)| ≤ u * m / 4 := by
      rw [← sum_sub_distrib]
      have h5 : ∑ a : Ed d, |dens (M0 Y) a| ≤ 4 * m := by
        have h6 : ∀ a : Ed d, |dens (M0 Y) a| ≤ (if a.ed ∈ M0 Y then 1 else 0) + 2 / d := by
          intro a
          unfold dens
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (show (0:ℝ) ≤ if a.ed ∈ M0 Y then 1 else 0 by
            split_ifs <;> norm_num), abs_of_nonneg (show (0:ℝ) ≤ 2 / d by positivity)]
        refine (sum_le_sum fun a _ => h6 a).trans ?_
        rw [sum_add_distrib, sum_ed_mem (hMe Y) (fun _ => (1:ℝ)), sum_const, sum_const,
          card_univ, nsmul_eq_mul, nsmul_eq_mul, card_Ed hd1, ← hm, mul_one]
        have h7 : (#(M0 Y) : ℝ) ≤ 2 * m := by
          have h8 := sum_ends (fun e => if e ∈ M0 Y then (1:ℝ) else 0) (fun _ => (1:ℝ))
          simp only [one_mul] at h8
          rw [← sum_mul, sum_ed_mem (hMe Y) (fun _ => (1:ℝ)), sum_const, nsmul_eq_mul,
            mul_one] at h8
          have h9 : ∑ v : Cube d, ∑ i, (if s(v, flipAt i v) ∈ M0 Y then (1:ℝ) else 0)
              ≤ ∑ _v : Cube d, (2:ℝ) := sum_le_sum fun v _ => by
            rw [← card_incident (hMe Y)]; exact_mod_cast hMd Y v
          rw [sum_const, card_univ, nsmul_eq_mul] at h9
          have : Fintype.card (Cube d) = 2 ^ d := by
            change Fintype.card (Fin d → Bool) = 2 ^ d
            rw [Fintype.card_fun]; simp
          rw [this] at h9
          push_cast at h9
          rw [hm]; linarith
        have h10 : m * d * (2 / d) = 2 * m := by field_simp
        rw [h10]; linarith
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h11 : ∀ a : Ed d, |dens (M0 Y) a * clipR (4 * K) (dz z a)
          - dens (M0 Y) a * clipR (4 * K) (dz z' a)| ≤ u / 16 * |dens (M0 Y) a| := by
        intro a
        rw [← mul_sub, abs_mul, mul_comm (u / 16)]
        exact mul_le_mul_of_nonneg_left (hclose a) (abs_nonneg _)
      refine (sum_le_sum fun a _ => h11 a).trans ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left h5 hγ.le).trans_eq (by ring)
    have h12 := abs_sub_abs_le_abs_sub (∑ a, dens (M0 Y) a * clipR (4 * K) (dz z a))
      (∑ a, dens (M0 Y) a * clipR (4 * K) (dz z' a))
    have h13 : |∑ a, dens (M0 Y) a * clipR (4 * K) (dz z' a)| < 3 * (u * m) / 4 := by
      simp only [hbad, Set.mem_ofPred_eq, not_le] at h1
      exact h1
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h2 : ∀ i ∈ range J0, (marks d).real (⋃ S ∈ A i, bad i S)
      ≤ Real.exp ((k:ℝ) * (-Real.log (1 / (d:ℝ) ^ 2))
          + (Fintype.card X : ℝ) * (1 / (d:ℝ) ^ 2)) * (2 * Real.exp (-c1 * m)) := by
    intro i hi
    have hi' := mem_range.1 hi
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h3 : ∀ S ∈ A i, (marks d).real (bad i S) ≤ 2 * Real.exp (-c1 * m) := by
      intro S _
      refine hone _ fun a => (clip_abs (by positivity) _).trans ?_
      rw [← hKst]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hi'.le) hH.le) (by norm_num)
    refine (sum_le_sum h3).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard i) (by positivity)
  refine (sum_le_sum h2).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

set_option maxHeartbeats 2000000 in
theorem completion_of (rule : LocalRule) (prices : Prices) : Completion := by
  classical
  intro s μ P hs hP hμ ε hε
  obtain ⟨B, hB, hpr⟩ := prices s P hs hP
  set u : ℝ := ε / 8 with hu
  have hu0 : 0 < u := by positivity
  obtain ⟨H0, hH0⟩ := hpr u hu0
  set H : ℝ := max H0 1 with hH
  have hH1 : 0 < H := lt_of_lt_of_le one_pos (le_max_right _ _)
  set J0 : ℕ := ⌈64 * (48 * B) / u⌉₊ with hJ0
  have hJ0' : 64 * (48 * B) / u ≤ J0 := Nat.le_ceil _
  set Kst : ℝ := H * 2 ^ J0 with hKst
  have hKst0 : 0 < Kst := by positivity
  set e0 : ℝ := u / (16 * Kst) with he0
  have he00 : 0 < e0 := by positivity
  -- the choice of `λ`
  have hlam : ∀ᶠ lam : ℝ in atTop, 2 * Kst ≤ lam ∧ 0 < lam ∧ |alphaL s lam - 2| < e0
      ∧ |bL s lam - beta s μ| < u := by
    have h1 := (tendsto_alpha hs).eventually (Metric.ball_mem_nhds _ he00)
    have h2 := (tendsto_bL hs hμ).eventually (Metric.ball_mem_nhds _ hu0)
    filter_upwards [eventually_ge_atTop (2 * Kst), eventually_gt_atTop 0, h1, h2]
      with lam a b c d
    rw [Real.dist_eq] at c d
    exact ⟨a, b, c, d⟩
  obtain ⟨lam, hlam2, hlam0, hα, hbb⟩ := hlam.exists
  set η : ℝ := min u e0 with hη
  have hη0 : 0 < η := lt_min hu0 he00
  set L0 : ℝ := max lam 1 with hL0
  have hL01 : 1 ≤ L0 := le_max_right _ _
  refine ⟨L0, hL01, fun δ hδ => ?_⟩
  obtain ⟨D0, c, hc, hrule⟩ := rule s lam η hs hlam0 hη0
  obtain ⟨C, hC, hcen⟩ := exists_centres 1
  obtain ⟨Cc, hCc, hcond⟩ := cond_bounds P hP
  set N : ℕ := ⌈8 * Kst / (u / 16)⌉₊ with hN
  have hNγ : 8 * Kst ≤ N * (u / 16) :=
    (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _)
  set c1 : ℝ := u ^ 2 / (8 * (4 * Kst * (D0 + 1)) ^ 2) with hc1
  have hc10 : 0 < c1 := by
    have : 0 < 4 * Kst * ((D0:ℝ) + 1) := by positivity
    positivity
  -- the large `d`
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hmlim : Tendsto (fun d : ℕ => (2:ℝ) ^ d / 2) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).atTop_div_const two_pos
  have hν : P.ν < 1 := by
    have := hP.ρ1; unfold Params.ν; linarith
  have hpow1 : Tendsto (fun d : ℕ => (d:ℝ) ^ (P.ν - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 1 - P.ν by linarith)).comp hcast
    refine h.congr fun d => ?_
    simp only [Function.comp_apply]
    rw [neg_sub]
  have hsqrt : Tendsto (fun d : ℕ => Cc * (d:ℝ) ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp hcast).const_mul Cc
    rw [mul_zero] at h
    exact h
  have hlogd : Tendsto (fun d : ℕ => Real.log d / d) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hcast
    exact h
  have hinvd : Tendsto (fun d : ℕ => ((N:ℝ) + 1) / d) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  -- the exponent of the tests
  have hsmall : Tendsto (fun d : ℕ => 4 * C * (Real.log d / d) + ((N:ℝ) + 1) / d
      + Cc * (d:ℝ) ^ (-(1/2) : ℝ)) atTop (𝓝 0) := by
    have h := ((hlogd.const_mul (4 * C)).add hinvd).add hsqrt
    simpa using h
  have hexp1 : Tendsto (fun d : ℕ => 2 * J0 * Real.exp (-(c1 / 2) * (2 ^ d / 2))) atTop
      (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (hmlim.const_mul_atTop_of_neg (show -(c1/2) < 0 by linarith))).const_mul (2 * (J0:ℝ))
    rw [mul_zero] at h
    exact h
  have hexp2 : Tendsto (fun d : ℕ => Real.exp (-c * (2 ^ d / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hmlim.const_mul_atTop_of_neg (show -c < 0 by linarith))
  have hR0 : Tendsto (fun d : ℕ => (4 * lam + 32 * Kst) * (d:ℝ) ^ (P.ν - 1)) atTop (𝓝 0) := by
    have h := hpow1.const_mul (4 * lam + 32 * Kst)
    rwa [mul_zero] at h
  have h6ν : ∀ᶠ d : ℕ in atTop, 6 * (d:ℝ) ^ P.ν + 3 ≤ d := by
    filter_upwards [hpow1.eventually (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num)),
      eventually_ge_atTop 6] with d h h6
    have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [Real.rpow_sub_one hd0.ne', div_lt_iff₀ hd0] at h
    have : (6:ℝ) ≤ d := by exact_mod_cast h6
    linarith
  filter_upwards [hrule, hcen, hcond, hH0 (δ / 4) (by positivity), h6ν,
    eventually_ge_atTop (3 * P.J + 5), eventually_ge_atTop (2 + 2 * P.J),
    eventually_ge_atTop 1, hsmall.eventually (gt_mem_nhds (show (0:ℝ) < c1 / 2 by positivity)),
    hexp1.eventually (gt_mem_nhds (show (0:ℝ) < δ / 4 by positivity)),
    hsqrt.eventually (gt_mem_nhds (show (0:ℝ) < c by exact hc)),
    hexp2.eventually (gt_mem_nhds (show (0:ℝ) < δ / 4 by positivity)),
    hR0.eventually (gt_mem_nhds hu0)]
    with d hr hce hco hpd h6 hdJ hdJ' hd1 hsm he1 hsq he2 hRsm R hR
  obtain ⟨M0, hMm, hMp, hMα, hMphi, hMdep, hMbd⟩ := hr
  obtain ⟨T, _, _, π, hπ1, hπ2⟩ := hce
  obtain ⟨hpos, hbound⟩ := hco R hR
  set m : ℝ := 2 ^ d / 2 with hm
  have hm0 : 0 < m := by positivity
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h2m : (2:ℝ) ^ d = 2 * m := by rw [hm]; ring
  set ν := condMarks P d R with hνd
  have hψ := Flow.isFlow (P := P) hR h6
  set ψ := Flow.psi R
  have hMe : ∀ Y, ∀ e ∈ M0 Y, e ∈ (Q d).edgeSet := fun Y e he => ((hMp Y).1 e he).1
  have hMd : ∀ Y v, #{e ∈ M0 Y | v ∈ e} ≤ 2 := fun Y v => (hMp Y).2 v
  -- from the marks to the conditioned marks
  set Ic : Finset (Sym2 (Cube d)) := univ.image (Ed.ed (d := d)) with hIc
  have hIcard : (#Ic : ℝ) = m * d := by
    rw [hIc, card_image_of_injective _ ed_injective, card_univ, card_Ed hd1]
  have hIe : ∀ e ∈ (Q d).edgeSet, e ∈ Ic := by
    intro e he
    have h := sum_ed_mem (S := {e}) (fun e' he' => by rw [mem_singleton.1 he']; exact he)
      (fun _ => (1:ℝ))
    rw [sum_singleton] at h
    by_contra hc
    have h0 : ∑ a : Ed d, (if a.ed ∈ ({e} : Finset _) then (1:ℝ) else 0) = 0 :=
      sum_eq_zero fun a _ => if_neg fun c => hc (by
        rw [mem_singleton] at c
        exact mem_image.2 ⟨a, mem_univ _, c⟩)
    rw [h0] at h
    exact zero_ne_one h
  have htransfer : ∀ Ev : Set (Sym2 (Cube d) → ℝ), MeasurableSet Ev →
      (∀ Y Y' : Sym2 (Cube d) → ℝ, (∀ e ∈ Ic, Y e = Y' e) → (Y ∈ Ev ↔ Y' ∈ Ev)) →
      ν.real Ev ≤ (marks d).real Ev * Real.exp (Cc * (d:ℝ) ^ (-(1/2) : ℝ) * m) := by
    intro Ev hEv hdep
    refine (hbound Ic Ev hEv hdep).trans_eq ?_
    congr 2
    rw [hIcard, show (-(1/2) : ℝ) = 1 + -(3/2) by norm_num, Real.rpow_add hd0, Real.rpow_one]
    ring
  have hMI : ∀ Y Y' : Sym2 (Cube d) → ℝ, (∀ e ∈ Ic, Y e = Y' e) → M0 Y = M0 Y' :=
    fun Y Y' h => hMdep Y Y' fun e he => h e (hIe e he)
  -- the price of the local rule
  set E2 : Set (Sym2 (Cube d) → ℝ) := {Y | (bL s lam + η) * 2 ^ d < phi s lam d Y (M0 Y)}
    with hE2
  have hphim : Measurable fun Y => phi s lam d Y (M0 Y) := by
    have e : (fun Y => phi s lam d Y (M0 Y)) = fun Y =>
        (∑ e, if e ∈ M0 Y then wt s d Y e else 0)
          + lam * (2 ^ d - ∑ e, if e ∈ M0 Y then (1:ℝ) else 0) := by
      funext Y
      unfold phi
      rw [sum_ite_mem, univ_inter, sum_boole, filter_univ_mem]
    rw [e]
    exact (Finset.measurable_sum _ fun e _ => Measurable.ite (hMm e) (measurable_wt' s d e)
      measurable_const).add (((Finset.measurable_sum _ fun e _ => Measurable.ite (hMm e)
      measurable_const measurable_const).const_sub _).const_mul _)
  have hE2b : ν.real E2 ≤ δ / 4 := by
    refine (htransfer E2 (measurableSet_lt measurable_const hphim) fun Y Y' h => ?_).trans ?_
    · have h1 := hMI Y Y' h
      have h2 : phi s lam d Y (M0 Y) = phi s lam d Y' (M0 Y') := by
        unfold phi
        rw [← h1]
        congr 1
        refine sum_congr rfl fun e he => ?_
        unfold wt
        rw [h e (hIe e (hMe Y e he))]
      simp only [hE2, Set.mem_ofPred_eq, h2]
    · refine (mul_le_mul_of_nonneg_right hMphi (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      refine le_trans (Real.exp_le_exp.2 ?_) he2.le
      have h3 := mul_le_mul_of_nonneg_right hsq.le hm0.le
      rw [h2m]
      linarith
  -- the mean of the tests
  have hmean : ∀ q : Ed d → ℝ, (∀ a, |q a| ≤ 4 * Kst) →
      |∫ Y, ∑ a, dens (M0 Y) a * q a ∂marks d| ≤ u * (2 ^ d / 2) / 2 := by
    intro q hq
    have hi : ∀ a : Ed d, Integrable (fun Y => dens (M0 Y) a * q a) (marks d) := by
      intro a
      have e : (fun Y => dens (M0 Y) a * q a)
          = fun Y => ({Y | a.ed ∈ M0 Y}.indicator (fun _ => (1:ℝ)) Y - 2 / d) * q a := by
        funext Y
        unfold dens
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [e]
      exact (((integrable_const _).indicator (hMm _)).sub (integrable_const _)).mul_const _
    have hint : ∀ a : Ed d, ∫ Y, dens (M0 Y) a * q a ∂marks d
        = ((marks d).real {Y | a.ed ∈ M0 Y} - 2 / d) * q a := by
      intro a
      rw [integral_mul_const]
      congr 1
      have e : (fun Y => dens (M0 Y) a)
          = fun Y => {Y | a.ed ∈ M0 Y}.indicator (fun _ => (1:ℝ)) Y - 2 / d := by
        funext Y
        unfold dens
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [e, integral_sub ((integrable_const _).indicator (hMm _)) (integrable_const _),
        integral_indicator_const _ (hMm _), integral_const]
      simp
    rw [integral_finsetSum _ fun a _ => hi a]
    have h1 : ∀ a : Ed d, |∫ Y, dens (M0 Y) a * q a ∂marks d| ≤ 2 * e0 / d * (4 * Kst) := by
      intro a
      rw [hint, abs_mul]
      refine mul_le_mul ?_ (hq a) (abs_nonneg _) (by positivity)
      have h2 := hMα a.ed (ed_mem a)
      have h3 : |(d:ℝ) * (marks d).real {Y | a.ed ∈ M0 Y} - 2| ≤ 2 * e0 := by
        refine (abs_sub_le _ (alphaL s lam) _).trans ?_
        have h4 : η ≤ e0 := min_le_right _ _
        linarith [h2.le, hα.le]
      have e : (marks d).real {Y | a.ed ∈ M0 Y} - 2 / d
          = ((d:ℝ) * (marks d).real {Y | a.ed ∈ M0 Y} - 2) / d := by
        field_simp
      rw [e, abs_div, abs_of_pos hd0]
      exact div_le_div_of_nonneg_right h3 hd0.le
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => h1 a).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, card_Ed hd1, he0]
    field_simp
    ring
  -- the tests
  set fail : T → Set (Sym2 (Cube d) → ℝ) := fun t => {Y | ¬ Test (π t) H u J0 (M0 Y)} with hfail
  have hfm : ∀ t, MeasurableSet (fail t) := fun t =>
    measurableSet_of_finset M0 hMm fun S => ¬ Test (π t) H u J0 S
  have hfb : ∀ t, ν.real (fail t) ≤ δ / 4 := by
    intro t
    refine (htransfer _ (hfm t) fun Y Y' h => by
      simp only [hfail, Set.mem_ofPred_eq, hMI Y Y' h]).trans ?_
    have h1 := test_prob (N := N) (c1 := c1) hd1 (π t) M0 hMm hMe hMd hMdep hMbd hH1 hu0
      hKst.symm hNγ hmean hc1
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans ?_
    set k : ℝ := ((#(univ.image (π t)) : ℕ):ℝ) with hk
    have hk1 : k ≤ 2 * C * (2 * m) / (2 * d) * 1 := by
      have h2 := hπ1 t
      rw [Nat.cast_one, Real.rpow_neg_one, h2m] at h2
      refine h2.trans_eq ?_
      field_simp
    have hX : (Fintype.card (Ed d × Fin (N+1)) : ℝ) = m * d * ((N:ℝ)+1) := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, card_Ed hd1]
      push_cast; ring
    have hlog : -Real.log (1 / (d:ℝ) ^ 2) = 2 * Real.log d := by
      rw [one_div, Real.log_inv, Real.log_pow, neg_neg]; norm_num
    have hlog0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
    set E : ℝ := k * (-Real.log (1 / (d:ℝ) ^ 2))
      + (Fintype.card (Ed d × Fin (N+1)) : ℝ) * (1 / (d:ℝ) ^ 2) with hE
    have hEb : E ≤ m * (4 * C * (Real.log d / d) + ((N:ℝ) + 1) / d) := by
      rw [hE, hlog, hX]
      have h2 := mul_le_mul_of_nonneg_right hk1 (show 0 ≤ 2 * Real.log d by positivity)
      have e1 : 2 * C * (2 * m) / (2 * d) * 1 * (2 * Real.log d)
          = m * (4 * C * (Real.log d / d)) := by field_simp; ring
      have e2 : m * d * ((N:ℝ)+1) * (1 / (d:ℝ) ^ 2) = m * (((N:ℝ) + 1) / d) := by
        field_simp
      rw [e1] at h2
      rw [e2, mul_add]
      exact add_le_add h2 le_rfl
    have h3 : (J0:ℝ) * (Real.exp E * (2 * Real.exp (-c1 * (2 ^ d / 2))))
          * Real.exp (Cc * (d:ℝ) ^ (-(1/2) : ℝ) * m)
        = 2 * J0 * Real.exp (E + -c1 * m + Cc * (d:ℝ) ^ (-(1/2) : ℝ) * m) := by
      have key : ∀ a b x : ℝ, (J0:ℝ) * (Real.exp a * (2 * Real.exp b)) * Real.exp x
          = 2 * J0 * Real.exp (a + b + x) := by
        intro a b x
        rw [Real.exp_add, Real.exp_add]; ring
      rw [show (2:ℝ) ^ d / 2 = m from hm.symm]
      exact key _ _ _
    rw [h3]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) he1.le
    have h4 := mul_le_mul_of_nonneg_left hsm.le hm0.le
    linear_combination hEb + h4
  -- some map is good
  set Am : ℝ := 48 * B * m with hAm
  set E3 : Set (Sym2 (Cube d) → ℝ) := {Y | ∃ f : Cube d → ℝ,
      ∑ a : Ed d, |f a.src - f a.tgt| ≤ 6 * d * B * m ∧
      ∀ t, ¬ (∑ v, |f v - f (π t v)| ≤ Am ∧ Test (π t) H u J0 (M0 Y))} with hE3
  have hE3b : ν.real E3 ≤ δ / 2 := by
    have hn : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
    set S : Set (Sym2 (Cube d) → ℝ) :=
      {Y | (Fintype.card T : ℝ) / 2 ≤ ∑ t, (fail t).indicator (fun _ => (1:ℝ)) Y} with hS
    have hsub : E3 ⊆ S := by
      rintro Y ⟨f, hf, hall⟩
      change (Fintype.card T : ℝ) / 2 ≤ ∑ t, (fail t).indicator (fun _ => (1:ℝ)) Y
      have h1 := hπ2 f
      rw [esum_eq, Nat.cast_one] at h1
      have h2 : ∑ t, ∑ v, |f v - f (π t v)| ≤ Fintype.card T * (Am / 2) := by
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hn.le)
        rw [hAm, mul_one, mul_div_assoc', div_le_iff₀ hd0]
        linarith
      have h3 : ∀ t, 1 - (fail t).indicator (fun _ => (1:ℝ)) Y
          ≤ (∑ v, |f v - f (π t v)|) / Am := by
        intro t
        have hAm0 : 0 < Am := by positivity
        by_cases c : Y ∈ fail t
        · rw [Set.indicator_of_mem c, sub_self]
          exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hAm0.le
        · rw [Set.indicator_of_notMem c, sub_zero, le_div_iff₀ hAm0, one_mul]
          have h4 := hall t
          simp only [hfail, Set.mem_ofPred_eq, not_not] at c
          rw [not_and] at h4
          exact le_of_lt (not_le.1 fun h => h4 h c)
      have h5 := sum_le_sum (s := univ) fun t _ => h3 t
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_div] at h5
      have h6 : (∑ t, ∑ v, |f v - f (π t v)|) / Am ≤ Fintype.card T / 2 := by
        have hAm0 : 0 < Am := by positivity
        rw [div_le_iff₀ hAm0]
        exact h2.trans_eq (by ring)
      linarith
    have hZm : Measurable fun Y => ∑ t, (fail t).indicator (fun _ => (1:ℝ)) Y :=
      Finset.measurable_sum _ fun t _ => measurable_const.indicator (hfm t)
    have hfin : IsFiniteMeasure ν := by
      rw [hνd]; unfold condMarks; infer_instance
    have hi : ∀ t, Integrable ((fail t).indicator fun _ => (1:ℝ)) ν := fun t =>
      (integrable_const _).indicator (hfm t)
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := ν)
      (f := fun Y => ∑ t, (fail t).indicator (fun _ => (1:ℝ)) Y)
      (ae_of_all _ fun Y => sum_nonneg fun t _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (integrable_finsetSum _ fun t _ => hi t) ((Fintype.card T : ℝ) / 2)
    have h2 : ∫ Y, ∑ t, (fail t).indicator (fun _ => (1:ℝ)) Y ∂ν ≤ Fintype.card T * (δ / 4) := by
      rw [integral_finsetSum _ fun t _ => hi t]
      have h3 : ∀ t, ∫ Y, (fail t).indicator (fun _ => (1:ℝ)) Y ∂ν ≤ δ / 4 := by
        intro t
        rw [integral_indicator_const _ (hfm t), smul_eq_mul, mul_one]
        exact hfb t
      refine (sum_le_sum fun t _ => h3 t).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    have h4 := h1.trans h2
    change (Fintype.card T : ℝ) / 2 * ν.real S ≤ Fintype.card T * (δ / 4) at h4
    have h5 : (Fintype.card T : ℝ) * ν.real S ≤ Fintype.card T * (δ / 2) := by linarith
    exact le_of_mul_le_mul_left h5 hn
  -- conclusion
  have hsize : (4 * lam + 32 * Kst) * #R ≤ u * 2 ^ d := by
    have h1 := card_verts_adm hR
    rw [card_verts_eq hR] at h1
    have h2 : (#R : ℝ) ≤ 2 ^ d * (d:ℝ) ^ (P.ν - 1) := by
      rw [Real.rpow_sub_one hd0.ne', mul_div_assoc', le_div_iff₀ hd0]
      push_cast at h1
      have h3 : (0:ℝ) ≤ #R := Nat.cast_nonneg _
      have h4 := mul_nonneg hd0.le h3
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ 4 * lam + 32 * Kst by positivity)
    have h6 := mul_le_mul_of_nonneg_right hRsm.le (show (0:ℝ) ≤ 2 ^ d by positivity)
    linear_combination h5 + h6
  set E1 : Set (Sym2 (Cube d) → ℝ) := {Y | ¬ ∀ f : Cube d → ℝ,
      esum d (fun x y => ψ s(x, y) * |f x - f y|)
          ≤ 2 * esum d (fun x y => ψ s(x, y) * max (f x - f y) 0) →
      esum d (fun x y => if s(x, y) ∈ R then 0
          else max (f x - f y - dcost P s L0 d Y s(x, y)) 0)
        ≤ esum d (fun x y => ψ s(x, y) * max (f x - f y) 0) →
      esum d (fun x y => ψ s(x, y) * max (f x - f y) 0) ≤ B * (2 ^ d / 2) ∧
      esum d (fun x y => ψ s(x, y) * max (f x - f y - H0) 0) ≤ u * (2 ^ d / 2)} with hE1
  have hE1b : ν.real E1 ≤ δ / 4 := hpd R hR L0 hL01 ψ hψ
  have hfinal : {Y | ¬ ∃ M : Finset (Sym2 (Cube d)), Disjoint M R ∧ IsTwoFactor (Q d) (M ∪ R) ∧
      ∑ e ∈ M, dcost P s L0 d Y e ≤ (beta s μ + ε) * 2 ^ d} ⊆ E1 ∪ E2 ∪ E3 := by
    intro Y hY
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨c1', c2'⟩, c3'⟩ := hc
    apply hY
    have hPr := not_not.1 c1'
    have hb : phi s lam d Y (M0 Y) ≤ (bL s lam + η) * 2 ^ d := not_lt.1 c2'
    have hgood : ∀ f : Cube d → ℝ, ∑ a : Ed d, |f a.src - f a.tgt| ≤ 6 * d * B * (2 ^ d / 2) →
        ∃ π : Cube d → Cube d, ∑ v, |f v - f (π v)| ≤ 48 * B * (2 ^ d / 2)
          ∧ Test π H u J0 (M0 Y) := by
      intro f hf
      by_contra hno
      exact c3' ⟨f, hf, fun t ht => hno ⟨π t, ht⟩⟩
    obtain ⟨M, h1, h2, h3⟩ := completion_det (B := B) (u := u) (H0 := H0) (H := H)
      (b := bL s lam) (bet := beta s μ) (η := η) (J0 := J0) (lam := lam) (L0 := L0) (s := s)
      (R := R) (M0 := M0 Y) hR hψ Y
      hs hP.a1 hd1 hdJ hdJ' hB hu0 hH1 (le_max_left _ _) hJ0' hlam2
      (le_max_left _ _) hL01 (hMp Y).1 (hMp Y).2 hPr hgood hb
      (by linarith [(abs_lt.1 hbb).2]) (min_le_left _ _) hsize
    exact ⟨M, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (by rw [hu]; linarith)
      (by positivity))⟩
  refine (measureReal_mono hfinal ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (measureReal_union_le _ _) le_rfl).trans (by linarith)))
  have hfin : IsFiniteMeasure ν := by
    rw [hνd]; unfold condMarks; infer_instance
  exact measure_ne_top _ _

theorem completionStep : CompletionStep := fun rule prices => completion_of rule prices

end HyperTours
