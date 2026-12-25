module

public import ArcMarginals.Realization.Statement

/-!
# Local norm of a weighted graph of small degeneracy

Weighted version of `Applications.Products.localNorm_of_degenerate`: only the row sums (at most one), and not the degrees,
enter the bound.
-/

@[expose] public section

namespace Ruskey

open Finset Realization

variable {V : Type} [DecidableEq V]

/-- Quadratic form of a weighted graph, by peeling vertices of low degree. -/
lemma wt_form_le (W : V → V → ℝ) (hs : ∀ x y, W x y = W y x) (hd0 : ∀ x, W x x = 0) (h0 : ∀ x y, 0 ≤ W x y)
    {μ d l : ℝ} (hμ : 0 ≤ μ) (hW : ∀ x y, W x y ≤ μ) (hl : 0 < l) (hd : 0 ≤ d) (U : Finset V)
    (hdeg : ∀ T ⊆ U, T.Nonempty → ∃ v ∈ T, ((T.filter fun y => W v y ≠ 0).card : ℝ) ≤ d)
    (h : V → ℝ) (hh : ∀ x, 0 ≤ h x) :
    ∑ x ∈ U, ∑ y ∈ U, W x y * h x * h y ≤
      l * μ * d * ∑ x ∈ U, h x ^ 2 + l⁻¹ * ∑ x ∈ U, (∑ y ∈ U, W x y) * h x ^ 2 := by
  induction U using Finset.strongInduction with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨v, hv, hvd⟩ := hdeg U subset_rfl hne
    set T := U.erase v with hT
    have hTU : T ⊆ U := erase_subset _ _
    have hih := ih T (erase_ssubset hv) fun S hS hSne => hdeg S (hS.trans hTU) hSne
    have hsplit : ∀ F : V → ℝ, ∑ x ∈ U, F x = F v + ∑ x ∈ T, F x := fun F => (add_sum_erase U F hv).symm
    have hlhs : ∑ x ∈ U, ∑ y ∈ U, W x y * h x * h y =
        (∑ x ∈ T, ∑ y ∈ T, W x y * h x * h y) + ∑ y ∈ T, 2 * W v y * h v * h y := by
      rw [hsplit]
      simp only [hsplit fun y => W _ y * h _ * h y]
      rw [hd0, sum_add_distrib]
      have h2 : ∑ x ∈ T, W x v * h x * h v = ∑ y ∈ T, W v y * h v * h y :=
        sum_congr rfl fun x _ => by rw [hs x v]; ring
      have h3 : ∑ y ∈ T, 2 * W v y * h v * h y = ∑ y ∈ T, W v y * h v * h y + ∑ y ∈ T, W v y * h v * h y := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [h2, h3]; ring
    have hpair : ∑ y ∈ T, 2 * W v y * h v * h y ≤ l * μ * d * h v ^ 2 + l⁻¹ * ∑ y ∈ T, W v y * h y ^ 2 := by
      have h1 : ∀ y ∈ T, 2 * W v y * h v * h y ≤
          (if W v y ≠ 0 then l * μ * h v ^ 2 else 0) + l⁻¹ * (W v y * h y ^ 2) := fun y _ => by
        split_ifs with hz
        · have h2 : 0 ≤ l⁻¹ * W v y * (l * h v - h y) ^ 2 :=
            mul_nonneg (mul_nonneg (inv_nonneg.2 hl.le) (h0 _ _)) (sq_nonneg _)
          have e : l⁻¹ * W v y * (l * h v - h y) ^ 2 =
              l * W v y * h v ^ 2 + l⁻¹ * (W v y * h y ^ 2) - 2 * W v y * h v * h y := by
            field_simp
            ring
          have h3 : l * W v y * h v ^ 2 ≤ l * μ * h v ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW _ _) hl.le) (sq_nonneg _)
          linarith
        · push Not at hz
          rw [hz]; simp
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum]
      have h4 : ((T.filter fun y => W v y ≠ 0).card : ℝ) ≤ d :=
        le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ hTU)) hvd
      have := mul_le_mul_of_nonneg_right h4 (mul_nonneg (mul_nonneg hl.le hμ) (sq_nonneg (h v)))
      linarith
    have hrow : (∑ x ∈ T, (∑ y ∈ T, W x y) * h x ^ 2) + ∑ y ∈ T, W v y * h y ^ 2 ≤
        ∑ x ∈ U, (∑ y ∈ U, W x y) * h x ^ 2 := by
      rw [← sum_add_distrib, hsplit]
      refine le_add_of_nonneg_of_le (mul_nonneg (sum_nonneg fun _ _ => h0 _ _) (sq_nonneg _))
        (sum_le_sum fun x _ => ?_)
      rw [hsplit (fun y => W x y), hs v x]
      exact le_of_eq (by ring)
    rw [hlhs, hsplit (fun x => h x ^ 2)]
    have h5 := mul_le_mul_of_nonneg_left hrow (inv_nonneg.2 hl.le)
    rw [mul_add] at h5
    rw [mul_add]
    linarith

/-- A symmetric substochastic matrix with entries at most `μ`, supported on a graph of degeneracy `d` on `S ∪ T`,
has local norm at most `4 √(μ d)`. -/
lemma localNorm_of_degenerate_wt (W : V → V → ℝ) (hs : ∀ x y, W x y = W y x) (hd0 : ∀ x, W x x = 0)
    (h0 : ∀ x y, 0 ≤ W x y) {μ d : ℝ} (hμ : 0 < μ) (hW : ∀ x y, W x y ≤ μ) (hd : 0 < d) (S T : Finset V)
    (hrow : ∀ x, ∑ y ∈ S ∪ T, W x y ≤ 1)
    (hdeg : ∀ R ⊆ S ∪ T, R.Nonempty → ∃ v ∈ R, ((R.filter fun y => W v y ≠ 0).card : ℝ) ≤ d) :
    LocalNormLE W S T (4 * Real.sqrt (μ * d)) := by
  intro f g
  set U := S ∪ T with hU
  set Ac := ∑ x ∈ S, f x ^ 2 with hA
  set Bc := ∑ y ∈ T, g y ^ 2 with hB
  have hA0 : 0 ≤ Ac := sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ Bc := sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ a b : V → ℝ, ∑ x ∈ S, a x ^ 2 ≤ 1 → ∑ y ∈ T, b y ^ 2 ≤ 1 →
      |∑ x ∈ S, ∑ y ∈ T, W x y * a x * b y| ≤ 4 * Real.sqrt (μ * d) := by
    intro a b ha hb
    set h : V → ℝ := fun v => Real.sqrt ((if v ∈ S then a v ^ 2 else 0) + if v ∈ T then b v ^ 2 else 0)
      with hh
    have hh0 : ∀ v, 0 ≤ h v := fun v => Real.sqrt_nonneg _
    have hin : ∀ v, 0 ≤ ((if v ∈ S then a v ^ 2 else 0) + if v ∈ T then b v ^ 2 else 0) := fun v =>
      add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    have hha : ∀ x ∈ S, |a x| ≤ h x := fun x hx => by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [if_pos hx]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    have hhb : ∀ y ∈ T, |b y| ≤ h y := fun y hy => by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [if_pos hy]
      exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    have hsum : ∑ v ∈ U, h v ^ 2 ≤ 2 := by
      have h1 : ∀ v, h v ^ 2 = (if v ∈ S then a v ^ 2 else 0) + if v ∈ T then b v ^ 2 else 0 := fun v =>
        Real.sq_sqrt (hin v)
      simp only [h1, sum_add_distrib, sum_ite_mem]
      rw [inter_eq_right.2 (by rw [hU]; exact subset_union_left),
        inter_eq_right.2 (by rw [hU]; exact subset_union_right)]
      linarith
    have hsum0 : 0 ≤ ∑ v ∈ U, h v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    set q := Real.sqrt (μ * d) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 (mul_pos hμ hd)
    have hqq : q * q = μ * d := Real.mul_self_sqrt (mul_pos hμ hd).le
    have hform := wt_form_le W hs hd0 h0 hμ.le hW (inv_pos.2 hq0) hd.le U hdeg h hh0
    have hr : ∑ x ∈ U, (∑ y ∈ U, W x y) * h x ^ 2 ≤ ∑ x ∈ U, h x ^ 2 :=
      sum_le_sum fun x _ => mul_le_of_le_one_left (sq_nonneg _) (hrow x)
    have e1 : q⁻¹ * μ * d = q := by
      rw [mul_assoc, ← hqq, inv_mul_cancel_left₀ hq0.ne']
    have hQ : ∑ x ∈ U, ∑ y ∈ U, W x y * h x * h y ≤ 4 * q := by
      rw [e1, inv_inv] at hform
      have h2 := mul_le_mul_of_nonneg_left hr hq0.le
      have h3 := mul_le_mul_of_nonneg_left hsum hq0.le
      linarith
    refine le_trans ?_ hQ
    have h3 : ∀ x y : V, 0 ≤ W x y * h x * h y := fun x y =>
      mul_nonneg (mul_nonneg (h0 _ _) (hh0 _)) (hh0 _)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (by rw [hU]; exact subset_union_left) fun x _ _ =>
        sum_nonneg fun y _ => h3 x y))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y hy => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (by rw [hU]; exact subset_union_right) fun y _ _ => h3 x y))
    rw [abs_mul, abs_mul, abs_of_nonneg (h0 x y)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hha x hx) (h0 _ _)) (hhb y hy) (abs_nonneg _)
      (mul_nonneg (h0 _ _) (hh0 _))
  -- reduction to the normalized case
  rcases hA0.eq_or_lt with hA1 | hApos
  · have hf : ∀ x ∈ S, f x = 0 := fun x hx => by
      have := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (f x)).1 (hA.symm.trans hA1.symm) x hx
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [sum_eq_zero fun x hx => sum_eq_zero fun y _ => by rw [hf x hx, mul_zero, zero_mul], ← hA1]
    simp
  rcases hB0.eq_or_lt with hB1 | hBpos
  · have hg : ∀ y ∈ T, g y = 0 := fun y hy => by
      have := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (g y)).1 (hB.symm.trans hB1.symm) y hy
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [sum_eq_zero fun x _ => sum_eq_zero fun y hy => by rw [hg y hy, mul_zero], ← hB1]
    simp
  set sa := Real.sqrt Ac with hsa
  set sb := Real.sqrt Bc with hsb
  have hsa0 : 0 < sa := Real.sqrt_pos.2 hApos
  have hsb0 : 0 < sb := Real.sqrt_pos.2 hBpos
  have hk := key (fun x => f x / sa) (fun y => g y / sb)
    (by simp only [div_pow, ← sum_div]; rw [← hA, hsa, Real.sq_sqrt hA0, div_self hApos.ne'])
    (by simp only [div_pow, ← sum_div]; rw [← hB, hsb, Real.sq_sqrt hB0, div_self hBpos.ne'])
  have e : ∑ x ∈ S, ∑ y ∈ T, W x y * (f x / sa) * (g y / sb) =
      (∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y) / (sa * sb) := by
    simp only [sum_div]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e, abs_div, abs_of_pos (mul_pos hsa0 hsb0), div_le_iff₀ (mul_pos hsa0 hsb0)] at hk
  have h5 := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs, mul_pow _ (sa * sb), mul_pow sa, hsa, hsb, Real.sq_sqrt hA0, Real.sq_sqrt hB0] at h5
  exact h5.trans_eq (by ring)

end Ruskey
