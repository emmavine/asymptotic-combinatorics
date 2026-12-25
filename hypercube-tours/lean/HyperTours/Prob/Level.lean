module

public import HyperTours.Prob.EdgeSums
public import HyperTours.Prob.Centres
public import HyperTours.Prob.Borrowed

/-!
# The level estimate (article, Lemma 5.3, first part)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace HyperTours

open Cyc

variable {d : ℕ}

/-- The penalized cost as a function of the mark. -/
noncomputable def dfun (P : Params) (s L0 : ℝ) (d : ℕ) (y : ℝ) : ℝ :=
  max (((d:ℝ) * max y 0) ^ (1 / s)) (L0 ^ (1 - P.a) * (((d:ℝ) * max y 0) ^ (1 / s)) ^ P.a)

lemma dcost_eq (P : Params) (s L0 : ℝ) (Y : Sym2 (Cube d) → ℝ) (e : Sym2 (Cube d)) :
    dcost P s L0 d Y e = dfun P s L0 d (Y e) := rfl

lemma measurable_dfun (P : Params) (s L0 : ℝ) (d : ℕ) : Measurable (dfun P s L0 d) := by
  unfold dfun
  have h : Measurable fun y : ℝ => ((d:ℝ) * max y 0) ^ (1 / s) :=
    ((measurable_id.max measurable_const).const_mul _).pow_const _
  exact h.max ((h.pow_const _).const_mul _)

/-- The lower bound for the probability that an edge is cheap. -/
lemma cheap_prob {P : Params} {s L0 t : ℝ} (hs : 0 < s) (ha : 1 < P.a) (hL : 1 ≤ L0)
    (ht : 1 ≤ t) (hd : 1 ≤ d) :
    (4:ℝ) ^ (-s) / 2 * min (t ^ (s / P.a) / d) 1
      ≤ (expMeasure 1).real {y | dfun P s L0 d y ≤ t / 4} := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have ha0 : 0 < P.a := one_pos.trans ha
  have ht0 : 0 < t := one_pos.trans_le ht
  set w : ℝ := min (t / 4) ((t / 4) ^ (1 / P.a)) with hw
  have hw0 : 0 < w := lt_min (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have hsub : Set.Iic (w ^ s / d) ⊆ {y | dfun P s L0 d y ≤ t / 4} := by
    intro y hy
    set W : ℝ := ((d:ℝ) * max y 0) ^ (1 / s) with hW
    have hW0 : 0 ≤ W := Real.rpow_nonneg (mul_nonneg hd0.le (le_max_right _ _)) _
    have hWw : W ≤ w := by
      have h1 : (d:ℝ) * max y 0 ≤ w ^ s := by
        have h2 : max y 0 ≤ w ^ s / d :=
          max_le hy (div_nonneg (Real.rpow_nonneg hw0.le _) hd0.le)
        rw [le_div_iff₀ hd0] at h2
        linarith
      have h3 := Real.rpow_le_rpow (mul_nonneg hd0.le (le_max_right _ _)) h1
        (show 0 ≤ 1 / s by positivity)
      rwa [← Real.rpow_mul hw0.le, mul_one_div_cancel hs.ne', Real.rpow_one] at h3
    have hWa : W ^ P.a ≤ t / 4 := by
      have h1 : W ^ P.a ≤ ((t / 4) ^ (1 / P.a)) ^ P.a :=
        Real.rpow_le_rpow hW0 (hWw.trans (min_le_right _ _)) ha0.le
      rwa [← Real.rpow_mul (show 0 ≤ t / 4 by linarith), one_div_mul_cancel ha0.ne',
        Real.rpow_one] at h1
    refine max_le (hWw.trans (min_le_left _ _)) ?_
    have hL1 : L0 ^ (1 - P.a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hW0 _) hL1).trans hWa
  refine le_trans ?_ (measureReal_mono hsub)
  have hx0 : 0 ≤ w ^ s / d := div_nonneg (Real.rpow_nonneg hw0.le _) hd0.le
  rw [expMeasure_real_Iic hx0]
  have hexp : ∀ x : ℝ, 0 ≤ x → min x 1 / 2 ≤ 1 - Real.exp (-x) := by
    intro x hx
    set z := min x 1 with hz
    have hz0 : 0 ≤ z := le_min hx zero_le_one
    have hz1 : z ≤ 1 := min_le_right _ _
    have h1 : Real.exp (-z) ≤ (1 + z)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp z])
    have h2 : (1 + z)⁻¹ ≤ 1 - z / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : Real.exp (-x) ≤ Real.exp (-z) :=
      Real.exp_le_exp.2 (neg_le_neg (min_le_left _ _))
    linarith
  refine le_trans ?_ (hexp _ hx0)
  have hwt : t ^ (1 / P.a) / 4 ≤ w := by
    have h4a : (4:ℝ) ^ (1 / P.a) ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num)
        (show 1 / P.a ≤ 1 by rw [div_le_one ha0]; exact ha.le)
      rwa [Real.rpow_one] at this
    refine le_min ?_ ?_
    · have := Real.rpow_le_rpow_of_exponent_le ht
        (show 1 / P.a ≤ 1 by rw [div_le_one ha0]; exact ha.le)
      rw [Real.rpow_one] at this
      linarith
    · rw [Real.div_rpow ht0.le (by norm_num)]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg ht0.le _)
        (Real.rpow_pos_of_pos (by norm_num) _) h4a
  have hws : (4:ℝ) ^ (-s) * t ^ (s / P.a) ≤ w ^ s := by
    have h := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg ht0.le _) (by norm_num)) hwt hs.le
    rw [Real.div_rpow (Real.rpow_nonneg ht0.le _) (by norm_num), ← Real.rpow_mul ht0.le] at h
    rw [Real.rpow_neg (by norm_num), show s / P.a = 1 / P.a * s by ring, inv_mul_eq_div]
    exact h
  have h4 : (4:ℝ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have h40 : (0:ℝ) ≤ 4 ^ (-s) := Real.rpow_nonneg (by norm_num) _
  have hfin : (4:ℝ) ^ (-s) * min (t ^ (s / P.a) / d) 1 ≤ min (w ^ s / d) 1 := by
    refine le_min ?_ ?_
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) h40).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hws hd0.le
    · exact (mul_le_mul h4 (min_le_right _ _) (le_min (div_nonneg
        (Real.rpow_nonneg ht0.le _) hd0.le) zero_le_one) zero_le_one).trans_eq (one_mul _)
  linarith

/-- Lower tail of the number of independent events. -/
lemma lower_tail (I : Finset (Sym2 (Cube d))) (A : Set ℝ) [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) {q : ℝ} (hq : 0 ≤ q) (hp : q ≤ (expMeasure 1).real A) :
    (marks d).real {Y | (#{e ∈ I | Y e ∈ A} : ℝ) ≤ q * #I / 2} ≤ Real.exp (-(q * #I / 8)) := by
  set p := (expMeasure 1).real A with hpA
  have hp0 : 0 ≤ p := measureReal_nonneg
  set g : Sym2 (Cube d) → ℝ → ℝ := fun e y =>
    if e ∈ I then (if y ∈ A then Real.exp (-1) else 1) else 1 with hg
  have hind : ∀ y : ℝ, (if y ∈ A then Real.exp (-1) else 1)
      = 1 - A.indicator (fun _ => 1 - Real.exp (-1)) y := by
    intro y
    by_cases h : y ∈ A <;> simp [h]
  have hgint : ∀ e, ∫ y, g e y ∂expMeasure 1
      = if e ∈ I then 1 - (1 - Real.exp (-1)) * p else 1 := by
    intro e
    by_cases he : e ∈ I
    · simp only [hg, if_pos he, hind]
      rw [integral_sub (integrable_const _) ((integrable_const _).indicator hA),
        integral_indicator_const _ hA, integral_const, probReal_univ]
      simp [hpA, mul_comm]
    · simp only [hg, if_neg he, integral_const, probReal_univ, one_smul]
  have hprod : ∫ Y, ∏ e, g e (Y e) ∂marks d = (1 - (1 - Real.exp (-1)) * p) ^ #I := by
    unfold marks
    rw [integral_fintype_prod_eq_prod]
    simp only [hgint]
    rw [prod_ite_mem, univ_inter, prod_const]
  have hpt : ∀ Y : Sym2 (Cube d) → ℝ,
      ∏ e, g e (Y e) = Real.exp (-(#{e ∈ I | Y e ∈ A} : ℝ)) := by
    intro Y
    simp only [hg]
    rw [prod_ite_mem, univ_inter, prod_ite, prod_const, prod_const_one, mul_one,
      ← Real.exp_nat_mul, mul_neg_one]
  have hgm : ∀ e, Measurable (g e) := by
    intro e
    simp only [hg]
    split_ifs
    · exact Measurable.ite hA measurable_const measurable_const
    · exact measurable_const
  have hint : Integrable (fun Y => ∏ e, g e (Y e)) (marks d) := by
    refine Integrable.of_bound (Finset.measurable_prod _ fun e _ =>
      (hgm e).comp (measurable_pi_apply e)).aestronglyMeasurable 1 (ae_of_all _ fun Y => ?_)
    rw [hpt, Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg _))
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (marks d) fun Y => show 0 ≤ ∏ e, g e (Y e) by rw [hpt]; positivity) hint
    (Real.exp (-(q * #I / 2)))
  have hset : {Y : Sym2 (Cube d) → ℝ | (#{e ∈ I | Y e ∈ A} : ℝ) ≤ q * #I / 2}
      = {Y | Real.exp (-(q * #I / 2)) ≤ ∏ e, g e (Y e)} := by
    ext Y
    simp only [Set.mem_setOf_eq, hpt, Real.exp_le_exp, neg_le_neg_iff]
  rw [hset]
  rw [hprod] at hmk
  set k : ℝ := (I.card : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have he1 : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
  have hbase : 0 ≤ 1 - (1 - Real.exp (-1)) * p := by
    have h1 : p ≤ 1 := measureReal_le_one
    have h2 : (1 - Real.exp (-1)) * p ≤ 1 := by
      exact (mul_le_of_le_one_right (sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num))) h1).trans
        (sub_le_self _ (Real.exp_pos _).le)
    linarith
  have h5 : (1 - (1 - Real.exp (-1)) * p) ^ #I ≤ Real.exp (-((1 - Real.exp (-1)) * q) * k) := by
    have h6 : 1 - (1 - Real.exp (-1)) * p ≤ Real.exp (-((1 - Real.exp (-1)) * q)) := by
      have h7 := Real.add_one_le_exp (-((1 - Real.exp (-1)) * q))
      have h8 := mul_le_mul_of_nonneg_left hp
        (sub_nonneg.2 (Real.exp_le_one_iff.2 (show (-1:ℝ) ≤ 0 by norm_num)))
      linarith
    refine (pow_le_pow_left₀ hbase h6 _).trans_eq ?_
    rw [← Real.exp_nat_mul, hk, mul_comm]
  have h9 := hmk.trans h5
  rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at h9
  refine h9.trans (Real.exp_le_exp.2 ?_)
  have h10 : 0 ≤ q * k := mul_nonneg hq hk0
  have h11 := mul_le_mul_of_nonneg_right
    (show (5/8 : ℝ) ≤ 1 - Real.exp (-1) by linarith) h10
  linarith

/-- The ordinary edges. -/
noncomputable def ordE (R : Finset (Sym2 (Cube d))) : Finset (Ed d) :=
  univ.filter fun e => e.ed ∉ R

lemma card_Ed (hd : 1 ≤ d) : (Fintype.card (Ed d) : ℝ) = 2 ^ d / 2 * d := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, card_Ev hd]

/-- The sign patterns: a union bound over few sets of edges. -/
lemma patterns (R : Finset (Sym2 (Cube d))) (S : Finset (Cube d)) (π : Cube d → Cube d)
    (hS : ∀ v, π v ∈ S) (th : Ed d → ℝ) (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ A : Finset (Finset (ordE R)),
      (A.card : ℝ) ≤ Real.exp (#S * -Real.log x + Fintype.card (ordE R) * x) ∧
      ∀ z : Cube d → ℝ, (univ.filter fun e : ordE R => th e.1 ≤ z (π e.1.src) - z (π e.1.tgt)) ∈ A := by
  classical
  set φ : ordE R → ((S → ℝ) →ₗ[ℝ] ℝ) := fun e =>
    LinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) ⟨π e.1.src, hS _⟩
      - LinearMap.proj ⟨π e.1.tgt, hS _⟩ with hφ
  set A : Finset (Finset (ordE R)) :=
    univ.filter fun I => ∃ z : S → ℝ, ∀ e, e ∈ I ↔ th e.1 ≤ φ e z with hA
  refine ⟨A, ?_, fun z => ?_⟩
  · have h := card_patterns_le φ (fun e => th e.1) A fun B hB => (mem_filter.1 hB).2
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    have h2 := sum_choose_le (Fintype.card (ordE R)) #S x hx hx1
    refine le_trans ?_ h2
    exact_mod_cast h
  · refine mem_filter.2 ⟨mem_univ _, fun v => z v.1, fun e => ?_⟩
    rw [mem_filter]
    simp [hφ]

/-- The integer vectors. -/
lemma vectors (L t B : ℝ) (hL : 0 ≤ L) (ht : 0 ≤ t) (hB : 0 < B) :
    ∃ N : Finset (Cube d → ℤ),
      (N.card : ℝ) ≤ Real.exp (Real.log (Real.exp 1 + t / B) * L
        + 4 * (Real.exp 1 + t / B)⁻¹ * 2 ^ d) ∧
      ∀ n : Cube d → ℤ, ∑ v, ((n v).natAbs : ℝ) ≤ L → n ∈ N := by
  set c : ℝ := Real.exp 1 + t / B with hc
  have htB : 0 ≤ t / B := div_nonneg ht hB.le
  have hc2 : 2 ≤ c := by
    have := Real.add_one_le_exp 1
    linarith
  have hc0 : 0 < c := by linarith
  set r : ℝ := c⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hc0
  have hr2 : r ≤ 1 / 2 := by
    rw [hr, one_div]; exact inv_anti₀ two_pos hc2
  set K : ℕ := ⌊L⌋₊ with hK
  refine ⟨(Fintype.piFinset fun _ : Cube d => Finset.Icc (-(K:ℤ)) K).filter
      fun ν => ∑ i, ((ν i).natAbs : ℝ) ≤ L, ?_, fun n hn => ?_⟩
  · have h := card_small_vectors (ι := Cube d) r (by linarith) hr0 K (Real.log c)
      (by rw [Real.exp_neg, Real.exp_log hc0]) L
    refine h.trans ?_
    rw [Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hcard : Fintype.card (Cube d) = 2 ^ d := by simp
    rw [hcard]
    have h1 : (1 + r) / (1 - r) ≤ Real.exp (4 * r) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    push_cast; ring_nf
  · rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun v => ?_, hn⟩
    have h1 : ((n v).natAbs : ℝ) ≤ L :=
      (single_le_sum (f := fun v => ((n v).natAbs : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (mem_univ v)).trans hn
    have h2 : (n v).natAbs ≤ K := Nat.le_floor h1
    rw [Finset.mem_Icc]
    omega

/-- A set covered by half of the events of a finite family. -/
lemma measure_le_of_half {Ω T : Type*} [MeasurableSpace Ω] [Fintype T] [Nonempty T]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : T → Set Ω) (hU : ∀ t, MeasurableSet (U t))
    (bad : Set Ω) [∀ t, DecidablePred (· ∈ U t)]
    (h : ∀ ω ∈ bad, (Fintype.card T : ℝ) / 2 ≤ #{t | ω ∈ U t}) (b : ℝ)
    (hb : ∀ t, μ.real (U t) ≤ b) : μ.real bad ≤ 2 * b := by
  set F : Ω → ℝ := fun ω => ∑ t, (U t).indicator (fun _ => (1:ℝ)) ω with hF
  have hFc : ∀ ω, F ω = #{t | ω ∈ U t} := by
    intro ω
    simp only [hF, Set.indicator_apply]
    rw [sum_boole]
  have hint : ∀ t, Integrable ((U t).indicator fun _ => (1:ℝ)) μ := fun t =>
    (integrable_const _).indicator (hU t)
  have hFi : Integrable F μ := integrable_finsetSum _ fun t _ => hint t
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω => show 0 ≤ F ω by rw [hFc]; positivity) hFi ((Fintype.card T : ℝ) / 2)
  have hI : ∫ ω, F ω ∂μ ≤ Fintype.card T * b := by
    rw [hF, integral_finsetSum _ fun t _ => hint t]
    refine (sum_le_sum fun t _ => ?_).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
    rw [integral_indicator_const _ (hU t), smul_eq_mul, mul_one]
    exact hb t
  have hsub : μ.real bad ≤ μ.real {ω | (Fintype.card T : ℝ) / 2 ≤ F ω} :=
    measureReal_mono fun ω hω => by
      change (Fintype.card T : ℝ) / 2 ≤ F ω
      rw [hFc]; exact h ω hω
  have hT : (0:ℝ) < Fintype.card T := Nat.cast_pos.2 Fintype.card_pos
  have h2 := (mul_le_mul_of_nonneg_left hsub (half_pos hT).le).trans (hmk.trans hI)
  have h3 : (Fintype.card T : ℝ) * μ.real bad ≤ Fintype.card T * (2 * b) := by linear_combination 2 * h2
  exact le_of_mul_le_mul_left h3 hT

end HyperTours
