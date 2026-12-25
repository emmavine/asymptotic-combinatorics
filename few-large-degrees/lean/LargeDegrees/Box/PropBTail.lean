module

public import LargeDegrees.Box.PropBWick
public import LargeDegrees.Box.Diff

@[expose] public section

/-!
# Proposition B: the box has almost full measure, and `V` is close to `f₄`
-/

namespace LargeDegrees.Box

open MeasureTheory Matrix Finset BoundedDegree LargeDegrees.Spectral LargeDegrees.Constants LargeDegrees.Imported
  ProbabilityTheory
open scoped Real

noncomputable section

open scoped Classical

variable {N s d : ℕ} {H : SimpleGraph (Fin N)}

/-! ### The complement of the box -/

lemma measurableSet_box_std : MeasurableSet (boxC N) := by
  have : boxC N = ⋂ a, {g : Fin N → ℝ | |g a| ≤ Msz N} := by ext g; simp [boxC]
  rw [this]
  exact MeasurableSet.iInter fun a => measurableSet_le (by fun_prop) measurable_const

/-- Markov's inequality for the moment of order `160`. -/
lemma exists_tail : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 0 < Msz N →
    (std (Fin N)).real (boxC N)ᶜ ≤ N * K / Msz N ^ 160 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∫ x, x ^ 160 ∂gaussianReal 0 1 = K := ⟨_, rfl⟩
  have ev : ∀ x : ℝ, 0 ≤ x ^ 160 := fun x => Even.pow_nonneg (by decide) x
  refine ⟨K, hK ▸ integral_nonneg ev, fun N hM => ?_⟩
  set M := Msz N
  have i1 : ∀ a : Fin N, Integrable (fun g : Fin N → ℝ => g a ^ 160 / M ^ 160) (std (Fin N)) := fun a => by
    have h := (Generic.integrable_eval (ι := Fin N) (MvPolynomial.X a ^ 160)).div_const (M ^ 160)
    simpa only [map_pow, MvPolynomial.eval_X] using h
  have i2 : Integrable (fun g : Fin N → ℝ => ∑ a, g a ^ 160 / M ^ 160) (std (Fin N)) :=
    integrable_finsetSum _ fun a _ => i1 a
  have le : ∀ g : Fin N → ℝ, (boxC N)ᶜ.indicator (fun _ => (1 : ℝ)) g ≤ ∑ a, g a ^ 160 / M ^ 160 := by
    intro g
    have nn : ∀ a ∈ (univ : Finset (Fin N)), 0 ≤ g a ^ 160 / M ^ 160 := fun a _ => div_nonneg (ev _) (ev _)
    by_cases hg : g ∈ (boxC N)ᶜ
    · rw [Set.indicator_of_mem hg]
      have hg' : ¬ ∀ a, |g a| ≤ Msz N := hg
      push Not at hg'
      obtain ⟨a, ha⟩ := hg'
      refine le_trans ?_ (single_le_sum nn (mem_univ a))
      rw [one_le_div (pow_pos hM _), ← Even.pow_abs (by decide : Even 160) (g a)]
      exact pow_le_pow_left₀ hM.le ha.le 160
    · rw [Set.indicator_of_notMem hg]
      exact sum_nonneg nn
  have h := integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_box_std.compl) i2 le
  rw [integral_indicator_const _ measurableSet_box_std.compl, smul_eq_mul, mul_one,
    integral_finsetSum _ fun a _ => i1 a] at h
  refine h.trans (le_of_eq ?_)
  have e : ∀ a : Fin N, ∫ g : Fin N → ℝ, g a ^ 160 / M ^ 160 ∂std (Fin N) = K / M ^ 160 := fun a => by
    rw [Generic.integral_coord a (fun x => x ^ 160 / M ^ 160) (by fun_prop), integral_div, hK]
  rw [sum_congr rfl fun a _ => e a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-! ### Fourth and eighth moments -/

/-- `q = 2.3 / (Λs)` bounds the variances. -/
def qq (s d : ℕ) : ℝ := 23 / 10 / (LL s d * s)

lemma qq_pos (n : Num N s d) : 0 < qq s d := div_pos (by norm_num) n.Ls0

lemma dot_ell_le (D : Diag H s) (n : Num N s d) {e : Sym2 (Fin N)} (he : e ∈ H.edgeFinset) :
    0 ≤ ell H s d e ⬝ᵥ ell H s d e ∧ ell H s d e ⬝ᵥ ell H s d e ≤ qq s d := by
  have h : ell H s d e ⬝ᵥ ell H s d e = ∑ a, ell H s d e a ^ 2 := sum_congr rfl fun a _ => by rw [pow_two]
  rw [h]
  exact ⟨sum_nonneg fun a _ => sq_nonneg _, ell_sq D n (SimpleGraph.mem_edgeFinset.1 he)⟩

lemma integrable_Yv_pow (e : Sym2 (Fin N)) (k : ℕ) : Integrable (fun g => Yv H s d e g ^ k) (std (Fin N)) :=
  integrable_pow_std _ _

lemma integral_Yv_four (D : Diag H s) (n : Num N s d) {e : Sym2 (Fin N)} (he : e ∈ H.edgeFinset) :
    0 ≤ ∫ g, Yv H s d e g ^ 4 ∂std (Fin N) ∧ ∫ g, Yv H s d e g ^ 4 ∂std (Fin N) ≤ 3 * qq s d ^ 2 := by
  obtain ⟨h0, h1⟩ := dot_ell_le D n he
  refine ⟨integral_nonneg fun g => by positivity, ?_⟩
  simp only [Yv]
  rw [wick_four]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by norm_num)

lemma integral_Yv_eight (D : Diag H s) (n : Num N s d) {e : Sym2 (Fin N)} (he : e ∈ H.edgeFinset) :
    ∫ g, Yv H s d e g ^ 8 ∂std (Fin N) ≤ 105 * qq s d ^ 4 := by
  obtain ⟨h0, h1⟩ := dot_ell_le D n he
  have h := moment_std (ell H s d e) 4
  norm_num [Nat.doubleFactorial] at h
  simp only [Yv]
  rw [h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 4) (by norm_num)

/-- The fourth moment outside the box. -/
lemma tail_Yv_four (D : Diag H s) (n : Num N s d) {e : Sym2 (Fin N)} (he : e ∈ H.edgeFinset) :
    ∫ g in (boxC N)ᶜ, Yv H s d e g ^ 4 ∂std (Fin N)
      ≤ qq s d ^ 2 * (N * (std (Fin N)).real (boxC N)ᶜ + 105 / N) / 2 := by
  have q0 := qq_pos n
  have N0 := n.N0
  set q := qq s d
  have i4 := integrable_Yv_pow (H := H) (s := s) (d := d) e 4
  have i8 := integrable_Yv_pow (H := H) (s := s) (d := d) e 8
  have ptw : ∀ g, Yv H s d e g ^ 4 ≤ q ^ 2 * N / 2 + Yv H s d e g ^ 8 / (2 * (q ^ 2 * N)) := fun g => by
    have a : 0 < q ^ 2 * N := by positivity
    rw [← sub_nonneg]
    have e : q ^ 2 * N / 2 + Yv H s d e g ^ 8 / (2 * (q ^ 2 * N)) - Yv H s d e g ^ 4
        = (Yv H s d e g ^ 4 - q ^ 2 * N) ^ 2 / (2 * (q ^ 2 * N)) := by field_simp; ring
    rw [e]; positivity
  have ic : Integrable (fun _ : Fin N → ℝ => q ^ 2 * N / 2) ((std (Fin N)).restrict (boxC N)ᶜ) := integrable_const _
  have j8 : Integrable (fun g => Yv H s d e g ^ 8 / (2 * (q ^ 2 * N))) ((std (Fin N)).restrict (boxC N)ᶜ) :=
    i8.integrableOn.div_const _
  have h : ∫ g in (boxC N)ᶜ, Yv H s d e g ^ 4 ∂std (Fin N)
      ≤ ∫ g in (boxC N)ᶜ, (q ^ 2 * N / 2 + Yv H s d e g ^ 8 / (2 * (q ^ 2 * N))) ∂std (Fin N) :=
    integral_mono i4.integrableOn (ic.add j8) ptw
  refine h.trans ?_
  have h2 : ∫ g in (boxC N)ᶜ, Yv H s d e g ^ 8 ∂std (Fin N) ≤ 105 * q ^ 4 :=
    (setIntegral_le_integral i8 (ae_of_all _ fun g => by positivity)).trans (integral_Yv_eight D n he)
  have h3 : (∫ g in (boxC N)ᶜ, Yv H s d e g ^ 8 ∂std (Fin N)) / (2 * (q ^ 2 * N)) ≤ q ^ 2 * (105 / N) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine h2.trans (le_of_eq ?_)
    field_simp
  have h5 : ∫ g in (boxC N)ᶜ, Yv H s d e g ^ 8 / (2 * (q ^ 2 * N)) ∂std (Fin N)
      = (∫ g in (boxC N)ᶜ, Yv H s d e g ^ 8 ∂std (Fin N)) / (2 * (q ^ 2 * N)) := integral_div _ _
  rw [integral_add ic j8, h5, setIntegral_const, smul_eq_mul]
  linarith

/-! ### `V` on the box -/

lemma measurable_Vsum : Measurable (Vbox H s d) := by
  unfold Vbox
  refine Finset.measurable_sum _ fun e _ => ?_
  exact (Generic.measurable_vlog ((d : ℝ) / s)).comp (continuous_Yv e).measurable

/-- `|V - f₄| ≤ (Λ/15) |E| r⁵` on the box, `r = 6M/√(Λs) ≤ 1`. -/
lemma Vbox_sub_f4 (hH : H ∈ regs N s) (n : Num N s d) (hrow : ∀ a : Fin N, ∑ b, |Tm H s a b| ≤ 3)
    (hr : 6 * Msz N / √(LL s d * s) ≤ 1) {g : Fin N → ℝ} (hg : g ∈ boxC N) :
    ‖Vbox H s d g - (f4 H s d g : ℂ)‖
      ≤ s * N / 2 * (1 / 15 * LL s d * (6 * Msz N / √(LL s d * s)) ^ 5) := by
  have e1 : (f4 H s d g : ℂ) = ∑ e ∈ H.edgeFinset, ((c4 s d * Yv H s d e g ^ 4 : ℝ) : ℂ) := by
    rw [f4, mul_sum]; push_cast; rfl
  rw [Vbox, e1, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← card_edges (degree_of hH), ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun e he => ?_
  have hy := Yv_le n hrow (SimpleGraph.mem_edgeFinset.1 he) hg
  refine (Generic.norm_vlog_sub_le n.l0 n.l1 (hy.trans hr)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 5)
    (mul_nonneg (by norm_num) n.L0.le)

/-! ### The mean of `f₄` -/

lemma abs_c4 (n : Num N s d) : |c4 s d| ≤ LL s d / 24 := by
  have h : |1 - 6 * LL s d| ≤ 1 := abs_le.2 ⟨by linarith [n.L4], by linarith [n.L0]⟩
  rw [c4, abs_div, abs_mul, abs_of_pos n.L0, abs_of_pos (show (0 : ℝ) < 24 by norm_num)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right n.L0.le h) (by norm_num)

lemma integrable_f4 : Integrable (f4 H s d) (std (Fin N)) := by
  unfold f4
  exact (integrable_finsetSum _ fun e _ => integrable_Yv_pow e 4).const_mul _

lemma val_qq (n : Num N s d) : LL s d / 24 * (s * N / 2 * qq s d ^ 2) = 529 / 4800 * (N / (LL s d * s)) := by
  have := n.L0.ne'
  have := n.s0.ne'
  rw [qq]; field_simp; ring

/-- `|E f₄| ≤ N / (3Λs)`. -/
lemma abs_mean_f4 (hH : H ∈ regs N s) (D : Diag H s) (n : Num N s d) :
    |∫ g, f4 H s d g ∂std (Fin N)| ≤ 1 / 3 * (N / (LL s d * s)) := by
  have a0 : 0 ≤ (N : ℝ) / (LL s d * s) := div_nonneg n.N0.le n.Ls0.le
  unfold f4
  rw [integral_const_mul, integral_finsetSum _ fun e _ => integrable_Yv_pow e 4, abs_mul,
    abs_of_nonneg (sum_nonneg fun e he => (integral_Yv_four D n he).1)]
  have h : ∑ e ∈ H.edgeFinset, ∫ g, Yv H s d e g ^ 4 ∂std (Fin N) ≤ s * N / 2 * (3 * qq s d ^ 2) := by
    rw [← card_edges (degree_of hH), ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun e he => (integral_Yv_four D n he).2
  refine (mul_le_mul (abs_c4 n) h (sum_nonneg fun e he => (integral_Yv_four D n he).1)
    (div_nonneg n.L0.le (by norm_num))).trans ?_
  have := val_qq n
  linarith

/-- `f₄` outside the box. -/
lemma abs_tail_f4 (hH : H ∈ regs N s) (D : Diag H s) (n : Num N s d) :
    |∫ g in (boxC N)ᶜ, f4 H s d g ∂std (Fin N)|
      ≤ N / (LL s d * s) * (N * (std (Fin N)).real (boxC N)ᶜ + 105 / N) / 16 := by
  have a0 : 0 ≤ (N : ℝ) / (LL s d * s) := div_nonneg n.N0.le n.Ls0.le
  have p0 : 0 ≤ N * (std (Fin N)).real (boxC N)ᶜ + 105 / N :=
    add_nonneg (mul_nonneg n.N0.le measureReal_nonneg) (div_nonneg (by norm_num) n.N0.le)
  unfold f4
  have nn : ∀ e, 0 ≤ ∫ g in (boxC N)ᶜ, Yv H s d e g ^ 4 ∂std (Fin N) := fun e =>
    integral_nonneg fun g => by positivity
  rw [integral_const_mul, integral_finsetSum _ fun e _ => (integrable_Yv_pow e 4).integrableOn, abs_mul,
    abs_of_nonneg (sum_nonneg fun e _ => nn e)]
  have h : ∑ e ∈ H.edgeFinset, ∫ g in (boxC N)ᶜ, Yv H s d e g ^ 4 ∂std (Fin N)
      ≤ s * N / 2 * (qq s d ^ 2 * (N * (std (Fin N)).real (boxC N)ᶜ + 105 / N) / 2) := by
    rw [← card_edges (degree_of hH), ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun e he => tail_Yv_four D n he
  refine (mul_le_mul (abs_c4 n) h (sum_nonneg fun e _ => nn e) (div_nonneg n.L0.le (by norm_num))).trans ?_
  set w := N * (std (Fin N)).real (boxC N)ᶜ + 105 / N
  have e : LL s d / 24 * (s * N / 2 * (qq s d ^ 2 * w / 2)) = LL s d / 24 * (s * N / 2 * qq s d ^ 2) * w / 2 := by ring
  rw [e, val_qq n]
  have := mul_nonneg a0 p0
  linarith

end

end LargeDegrees.Box
