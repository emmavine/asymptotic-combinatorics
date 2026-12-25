module

public import LargeDegrees.Box.Basic
public import LargeDegrees.Generic.LogPhi

@[expose] public section

/-!
# Lemma D: bounded differences of `V` on the box

On the box `|Y_e| ≤ 6M/√(Λs) ≤ 1`, and `v` is Lipschitz there with constant `(2/3)Λ(6M/√(Λs))³`. Changing one
coordinate `g a` changes `Y_e` by at most `2M |ℓ_ea|`, and `∑_e |ℓ_ea| ≤ 3s/√(Λs)`. The constant obtained is `864`.
-/

namespace LargeDegrees.Box

open MeasureTheory Matrix Finset BoundedDegree LargeDegrees.Spectral LargeDegrees.Constants LargeDegrees.Imported
  Filter LargeDegrees.Generic
open scoped Real

noncomputable section

open scoped Classical

variable {N s d : ℕ} {H : SimpleGraph (Fin N)}

lemma Msz_nonneg (N : ℕ) : 0 ≤ Msz N := Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- `Σ_a |ℓ_{ea}| ≤ 6 / √(Λs)`. -/
lemma ell_row (n : Num N s d) (hrow : ∀ a, ∑ b, |Tm H s a b| ≤ 3) {e : Sym2 (Fin N)} (he : e ∈ H.edgeSet) :
    ∑ a, |ell H s d e a| ≤ 6 / Real.sqrt (LL s d * s) := by
  have r0 : 0 < Real.sqrt (LL s d * s) := Real.sqrt_pos.2 n.Ls0
  have each : ∀ a, |ell H s d e a| ≤ (Real.sqrt (LL s d * s))⁻¹ * ∑ v, |Tm H s a v| * inc H v e := by
    intro a
    rw [ell_apply, abs_mul, abs_of_pos (inv_pos.2 r0)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)) (inv_nonneg.2 r0.le)
    rw [abs_mul, abs_of_nonneg (inc_nonneg _ _)]
  refine (sum_le_sum fun a _ => each a).trans ?_
  rw [← mul_sum, sum_comm, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 r0.le)
  have col : ∀ v, ∑ a, |Tm H s a v| ≤ 3 := fun v => by
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) (hrow v)
    rw [← Matrix.transpose_apply (Tm H s) v a, Tm_symm]
  calc ∑ v, ∑ a, |Tm H s a v| * inc H v e = ∑ v, (∑ a, |Tm H s a v|) * inc H v e :=
        sum_congr rfl fun v _ => (sum_mul _ _ _).symm
    _ ≤ ∑ v, 3 * inc H v e := sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (col v) (inc_nonneg _ _)
    _ = 6 := by rw [← mul_sum, col_sum, if_pos he]; norm_num

/-- `|Y_e| ≤ 6M / √(Λs)` on the box. -/
lemma Yv_le (n : Num N s d) (hrow : ∀ a, ∑ b, |Tm H s a b| ≤ 3) {e : Sym2 (Fin N)} (he : e ∈ H.edgeSet)
    {g : Fin N → ℝ} (hg : g ∈ boxC N) : |Yv H s d e g| ≤ 6 * Msz N / Real.sqrt (LL s d * s) := by
  have hg' : ∀ a, |g a| ≤ Msz N := hg
  calc |Yv H s d e g| ≤ ∑ a, |ell H s d e a| * Msz N := by
        rw [Yv, dotProduct]
        refine (abs_sum_le_sum_abs (fun a => ell H s d e a * g a) univ).trans (sum_le_sum fun a _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hg' a) (abs_nonneg _)
    _ = (∑ a, |ell H s d e a|) * Msz N := (sum_mul _ _ _).symm
    _ ≤ 6 / Real.sqrt (LL s d * s) * Msz N := mul_le_mul_of_nonneg_right (ell_row n hrow he) (Msz_nonneg N)
    _ = _ := by ring

/-- `6M / √(Λs) ≤ 1`. -/
lemma radius_le (S : Sizes N s d) : 6 * Msz N / Real.sqrt (LL s d * s) ≤ 1 := by
  have n := S.num
  have r0 : 0 < Real.sqrt (LL s d * s) := Real.sqrt_pos.2 n.Ls0
  rw [div_le_one r0]
  refine Real.le_sqrt_of_sq_le (le_trans ?_ n.Lsbig)
  have h1 : (36 : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 20) := by
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 1000) ≤ (N : ℝ) ^ ((9 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le n.N1 (by norm_num)
    linarith [S.Lp, S.L4]
  have h3 : Msz N ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [Msz, ← Real.rpow_mul_natCast n.N0.le]; norm_num
  have h4 : Real.sqrt N = (N : ℝ) ^ ((9 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) := by
    rw [← Real.rpow_add n.N0, Real.sqrt_eq_rpow]; norm_num
  rw [mul_pow, h3, h4]
  norm_num
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg n.N0.le _)

/-- Lemma D for a fixed host, with the constant `864`. -/
theorem diff_fixed (S : Sizes N s d) (hH : H ∈ regs N s) (hrow : ∀ a, ∑ b, |Tm H s a b| ≤ 3) (a : Fin N)
    {g g' : Fin N → ℝ} (hg : g ∈ boxC N) (hg' : g' ∈ boxC N) (hgg : ∀ b, b ≠ a → g b = g' b) :
    ‖Vbox H s d g - Vbox H s d g'‖ ≤ 864 * Msz N ^ 4 / (LL s d * s) := by
  have n := S.num
  have M0 := Msz_nonneg N
  have L0 := n.L0
  set R := Real.sqrt (LL s d * s) with hR
  have r0 : 0 < R := Real.sqrt_pos.2 n.Ls0
  have RR : R ^ 2 = LL s d * s := Real.sq_sqrt n.Ls0.le
  set r := 6 * Msz N / R with hr
  have rn : 0 ≤ r := by positivity
  have hY : ∀ e, Yv H s d e g - Yv H s d e g' = ell H s d e a * (g a - g' a) := by
    intro e
    rw [Yv, Yv, ← dotProduct_sub, dotProduct]
    refine (sum_eq_single a (fun b _ hb => ?_) fun h => absurd (mem_univ _) h).trans rfl
    rw [Pi.sub_apply, hgg b hb, sub_self, mul_zero]
  have hga : |g a - g' a| ≤ 2 * Msz N := by
    have h1 : |g a| ≤ Msz N := hg a
    have h2 : |g' a| ≤ Msz N := hg' a
    exact (abs_sub _ _).trans (by linarith)
  have each : ∀ e ∈ H.edgeFinset, ‖vfun s d (Yv H s d e g) - vfun s d (Yv H s d e g')‖
      ≤ 2 / 3 * LL s d * r ^ 3 * (2 * Msz N) * |ell H s d e a| := by
    intro e he
    have he' := SimpleGraph.mem_edgeFinset.1 he
    have h : ‖vfun s d (Yv H s d e g) - vfun s d (Yv H s d e g')‖
        ≤ 2 / 3 * LL s d * r ^ 3 * |Yv H s d e g - Yv H s d e g'| :=
      norm_vlog_sub_vlog_le n.l0 n.l1 (radius_le S) (Yv_le n hrow he' hg) (Yv_le n hrow he' hg')
    refine h.trans ?_
    rw [hY, abs_mul, mul_assoc (2 / 3 * LL s d * r ^ 3), mul_comm (2 * Msz N)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hga (abs_nonneg _)) (by positivity)
  rw [Vbox, Vbox, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum each).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (ell_col n hH hrow a) (by positivity)).trans (le_of_eq ?_)
  rw [← hR, hr, ← RR]
  have hs : LL s d * s = R ^ 2 := RR.symm
  have hR0 := r0.ne'
  field_simp
  linear_combination (864 * Msz N ^ 4) * hs

/-- Lemma D with the constant `864`. -/
theorem diffBound_strong : Ev fun N s d H => ∀ (a : Fin N) (g g' : Fin N → ℝ), g ∈ boxC N → g' ∈ boxC N →
    (∀ b, b ≠ a → g b = g' b) → ‖Vbox H s d g - Vbox H s d g'‖ ≤ 864 * Msz N ^ 4 / (LL s d * s) := by
  intro ω hω
  obtain ⟨N₁, h1⟩ := rowBound ω hω
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop N₁, eventually_sizes hω] with N n1 h2
  intro s d hsN hd hsd H hH hsp a g g' hg hg' hgg
  exact diff_fixed (h2 s d hsN hd hsd).1 hH (h1 N n1 s d hsN hd hsd H hH hsp) a hg hg' hgg

/-- **Lemma D.** -/
theorem diffBound : DiffBound := by
  intro ω hω
  obtain ⟨N₁, h1⟩ := diffBound_strong ω hω
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop N₁, eventually_sizes hω] with N n1 h2
  intro s d hsN hd hsd H hH hsp a g g' hg hg' hgg
  refine (h1 N n1 s d hsN hd hsd H hH hsp a g g' hg hg' hgg).trans ?_
  have n := (h2 s d hsN hd hsd).1.num
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (Msz_nonneg N) 4)) n.Ls0.le

end

end LargeDegrees.Box
