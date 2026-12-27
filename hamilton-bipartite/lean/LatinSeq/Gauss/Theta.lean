module

public import LatinSeq.Gauss.Angle

@[expose] public section

/-!
# The bound on the angular integral
-/

namespace LatinSeq.Gauss

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate (Mat tp per card_two_values)
open scoped Classical Nat

noncomputable section

variable {n m k : ℕ}

/-- Near the all-ones matrix the weights are close to `1`. -/
lemma tp_near {x : Mat k} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : (k : ℝ) * ρ ≤ 1 / 4) (hy : ∀ p, |x p - 1| ≤ ρ) (hk : 1 ≤ k)
    (σ : Perm (Fin k)) : |tp x σ - 1| ≤ 2 * k * ρ := by
  have ρ1 : ρ ≤ 1 / 4 := (le_mul_of_one_le_left hρ (by exact_mod_cast hk)).trans h
  have kρ0 : 0 ≤ (k : ℝ) * ρ := by positivity
  have lo : (1 - ρ) ^ k ≤ tp x σ := by
    unfold tp
    rw [show (1 - ρ) ^ k = ∏ _i : Fin k, (1 - ρ) by rw [prod_const, card_univ, Fintype.card_fin]]
    exact prod_le_prod₀ (fun _ _ => by linarith) fun i _ => by
      have := (abs_le.1 (hy (i, σ i))).1; linarith
  have hi : tp x σ ≤ (1 + ρ) ^ k := by
    unfold tp
    rw [show (1 + ρ) ^ k = ∏ _i : Fin k, (1 + ρ) by rw [prod_const, card_univ, Fintype.card_fin]]
    exact prod_le_prod₀ (fun i _ => by
      have := (abs_le.1 (hy (i, σ i))).1; linarith) fun i _ => by
      have := (abs_le.1 (hy (i, σ i))).2; linarith
  have b := one_add_mul_le_pow (a := -ρ) (by linarith) k
  rw [← sub_eq_add_neg] at b
  have u : (1 + ρ) ^ k ≤ Real.exp (k * ρ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ρ]) k
  have v := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := k * ρ) (by rw [abs_of_nonneg kρ0]; linarith))).2
  have w : ((k : ℝ) * ρ) ^ 2 ≤ k * ρ := by
    rw [pow_two]; exact mul_le_of_le_one_left kρ0 (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

lemma per_near {x : Mat k} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : (k : ℝ) * ρ ≤ 1 / 4) (hy : ∀ p, |x p - 1| ≤ ρ) (hk : 1 ≤ k) :
    per x ≤ k ! * (1 + 2 * k * ρ) ∧ 0 < per x := by
  have cardU : ((univ : Finset (Perm (Fin k))).card : ℝ) = k ! := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  constructor
  · unfold per
    refine (sum_le_sum fun σ _ => (show tp x σ ≤ 1 + 2 * k * ρ by
      have := (abs_le.1 (tp_near hρ h hy hk σ)).2; linarith)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, cardU]
  · unfold per
    refine sum_pos (fun σ _ => ?_) univ_nonempty
    have := (abs_le.1 (tp_near hρ h hy hk σ)).1
    linarith

/-! ## Small angles -/

lemma normSq_Ec (x : Mat (m + 1)) (θ : Mat m) :
    ‖Ec x θ‖ ^ 2 = ∑ σ, ∑ τ, tp x σ * tp x τ * Real.cos (ph θ σ - ph θ τ) := by
  have re : (Ec x θ).re = ∑ σ, tp x σ * Real.cos (ph θ σ) := by
    unfold Ec
    rw [Complex.re_sum]
    exact sum_congr rfl fun σ _ => by rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have im : (Ec x θ).im = ∑ σ, tp x σ * Real.sin (ph θ σ) := by
    unfold Ec
    rw [Complex.im_sum]
    exact sum_congr rfl fun σ _ => by rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re, im, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun τ _ => ?_
  rw [Real.cos_sub]
  ring

lemma cos_le_near {u u0 : ℝ} (hu : |u| ≤ u0) (h1 : u0 ≤ 1) : Real.cos u ≤ 1 - (1 - u0 ^ 2) / 2 * u ^ 2 := by
  have h := (abs_le.1 (Real.cos_bound (hu.trans h1))).2
  have e : |u| ^ 4 = u ^ 2 * u ^ 2 := by rw [← sq_abs u]; ring
  have s : u ^ 2 ≤ u0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have s2 := mul_le_mul_of_nonneg_right s (sq_nonneg u)
  have s3 := mul_nonneg (sq_nonneg u) (sq_nonneg u)
  rw [e] at h
  nlinarith

lemma abs_ph_le {θ : Mat m} {r : ℝ} (hθ : ∀ q, |θ q| ≤ r) (σ : Perm (Fin (m + 1))) (hr : 0 ≤ r) :
    |ph θ σ| ≤ m * r := by
  unfold ph
  rw [Fin.sum_univ_succ, ext0_zero_left, zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i : Fin m, |ext0 θ (i.succ, σ i.succ)| ≤ r := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) (σ i.succ)
    · rw [ext0_zero_right, abs_zero]; exact hr
    · exact hθ (i, j)
  refine (sum_le_sum fun i _ => this i).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma Qa_nonneg (hm : 1 ≤ m) (θ : Mat m) : 0 ≤ Qa θ := by
  rw [← sq_Tk hm]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- The loss in the variance. -/
def lamA (m : ℕ) (r ρ : ℝ) : ℝ := 1 - (2 * m * r) ^ 2 - 8 * (m + 1) * ρ

lemma near_bound (hm : 1 ≤ m) {x : Mat (m + 1)} {ρ r : ℝ} (hρ : 0 ≤ ρ) (h : ((m + 1 : ℕ) : ℝ) * ρ ≤ 1 / 4)
    (hx : ∀ p, |x p - 1| ≤ ρ) (hr : 0 ≤ r) (hr1 : 2 * m * r ≤ 1) {θ : Mat m} (hθ : ∀ q, |θ q| ≤ r) :
    ‖Ec x θ‖ ^ 2 ≤ per x ^ 2 * Real.exp (-(lamA m r ρ * (Qa θ / m))) := by
  have hw := fun σ => abs_le.1 (tp_near hρ h hx (by omega) σ)
  obtain ⟨hp, p0⟩ := per_near hρ h hx (by omega)
  set η : ℝ := 2 * ((m + 1 : ℕ) : ℝ) * ρ with hη
  have η0 : 0 ≤ η := by positivity
  have η1 : η ≤ 1 / 2 := by rw [hη]; linarith
  set u0 : ℝ := 2 * m * r with hu0
  have u00 : 0 ≤ u0 := by positivity
  have hdiff : ∀ σ τ, |ph θ σ - ph θ τ| ≤ u0 := by
    intro σ τ
    refine (abs_sub _ _).trans ?_
    have a := abs_ph_le hθ σ hr
    have b := abs_ph_le hθ τ hr
    rw [hu0]; linarith
  have V0 : 0 ≤ Qa θ / m := div_nonneg (Qa_nonneg hm θ) (Nat.cast_nonneg _)
  set V := Qa θ / m with hV
  have u1 : 0 ≤ 1 - u0 ^ 2 := by nlinarith
  have F0 : (0 : ℝ) < ((m + 1) ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have pt : ∀ σ τ, tp x σ * tp x τ * Real.cos (ph θ σ - ph θ τ) ≤
      tp x σ * tp x τ - (1 - η) ^ 2 * ((1 - u0 ^ 2) / 2) * (ph θ σ - ph θ τ) ^ 2 := by
    intro σ τ
    have a : 1 - η ≤ tp x σ := by have := (hw σ).1; linarith
    have b : 1 - η ≤ tp x τ := by have := (hw τ).1; linarith
    have ab : (1 - η) ^ 2 ≤ tp x σ * tp x τ := by
      rw [pow_two]; exact mul_le_mul a b (by linarith) (by linarith)
    have c := cos_le_near (hdiff σ τ) hr1
    have d0 : 0 ≤ tp x σ * tp x τ := le_trans (sq_nonneg _) ab
    have d := mul_le_mul_of_nonneg_left c d0
    have e := mul_le_mul_of_nonneg_right ab
      (mul_nonneg (div_nonneg u1 two_pos.le) (sq_nonneg (ph θ σ - ph θ τ)))
    nlinarith
  have tot : ‖Ec x θ‖ ^ 2 ≤ per x ^ 2 - (1 - η) ^ 2 * (1 - u0 ^ 2) * (((m + 1) ! : ℝ) ^ 2 * V) := by
    rw [normSq_Ec]
    refine (sum_le_sum fun σ _ => sum_le_sum fun τ _ => pt σ τ).trans_eq ?_
    simp only [sum_sub_distrib]
    simp only [← mul_sum]
    rw [sum_ph_diff hm θ, ← sum_mul]
    change per x * per x - _ = _
    ring
  have hF : per x ^ 2 ≤ ((m + 1) ! : ℝ) ^ 2 * (1 + η) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ p0.le hp 2
  have hl : (1 + η) ^ 2 * lamA m r ρ ≤ (1 - η) ^ 2 * (1 - u0 ^ 2) := by
    have e : lamA m r ρ = 1 - u0 ^ 2 - 4 * η := by
      unfold lamA; rw [hη, hu0]; push_cast; ring
    have h1 : (1 + η) ^ 2 * (1 - 4 * η) ≤ (1 - η) ^ 2 := by nlinarith [pow_nonneg η0 3]
    have h2 : 1 - u0 ^ 2 - 4 * η ≤ (1 - 4 * η) * (1 - u0 ^ 2) := by nlinarith [mul_nonneg η0 (sq_nonneg u0)]
    rw [e]
    calc (1 + η) ^ 2 * (1 - u0 ^ 2 - 4 * η) ≤ (1 + η) ^ 2 * ((1 - 4 * η) * (1 - u0 ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (1 + η) ^ 2 * (1 - 4 * η) * (1 - u0 ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 u1
  have ex := Real.add_one_le_exp (-(lamA m r ρ * V))
  have main : per x ^ 2 * (lamA m r ρ * V) ≤ (1 - η) ^ 2 * (1 - u0 ^ 2) * (((m + 1) ! : ℝ) ^ 2 * V) := by
    rcases le_total 0 (lamA m r ρ) with c | c
    · calc per x ^ 2 * (lamA m r ρ * V) ≤ (((m + 1) ! : ℝ) ^ 2 * (1 + η) ^ 2) * (lamA m r ρ * V) :=
            mul_le_mul_of_nonneg_right hF (mul_nonneg c V0)
        _ = (1 + η) ^ 2 * lamA m r ρ * (((m + 1) ! : ℝ) ^ 2 * V) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg _) V0)
    · have a : per x ^ 2 * (lamA m r ρ * V) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_nonpos_of_nonpos_of_nonneg c V0)
      exact a.trans (mul_nonneg (mul_nonneg (sq_nonneg _) u1) (mul_nonneg (sq_nonneg _) V0))
  have := mul_le_mul_of_nonneg_left ex (sq_nonneg (per x))
  linarith

/-! ## A large angle -/

lemma two_terms {w w' w0 a a' : ℝ} (h0 : 0 ≤ w0) (hw : w0 ≤ w) (hw' : w0 ≤ w') (hd : |a - a'| ≤ Real.pi) :
    ‖(w : ℂ) * Complex.exp (a * Complex.I) + (w' : ℂ) * Complex.exp (a' * Complex.I)‖ ≤
      w + w' - w0 * ((a - a') ^ 2 / Real.pi ^ 2) := by
  have π0 := Real.pi_pos
  set δ := (a - a') ^ 2 / Real.pi ^ 2 with hδ
  have δ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have δ0 : 0 ≤ δ := by positivity
  have pair : ‖Complex.exp (a * Complex.I) + Complex.exp (a' * Complex.I)‖ ≤ 2 - δ := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im]
    have c := Real.cos_le_one_sub_mul_cos_sq hd
    rw [Real.cos_sub, show 2 / Real.pi ^ 2 * (a - a') ^ 2 = 2 * δ by rw [hδ]; ring] at c
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq a', sq_nonneg δ]
  have n1 : ∀ b : ℝ, ‖Complex.exp (b * Complex.I)‖ = 1 := fun b => Complex.norm_exp_ofReal_mul_I b
  have e : (w : ℂ) * Complex.exp (a * Complex.I) + (w' : ℂ) * Complex.exp (a' * Complex.I) =
      (w0 : ℂ) * (Complex.exp (a * Complex.I) + Complex.exp (a' * Complex.I)) +
        (((w - w0 : ℝ) : ℂ) * Complex.exp (a * Complex.I) + ((w' - w0 : ℝ) : ℂ) * Complex.exp (a' * Complex.I)) := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, n1, n1, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith : 0 ≤ w - w0),
    Real.norm_of_nonneg (by linarith : 0 ≤ w' - w0)]
  nlinarith [mul_le_mul_of_nonneg_left pair h0]

lemma ph_swap (θ : Mat m) (i j : Fin m) (σ : Perm (Fin (m + 1))) (h0 : σ 0 = 0) (hi : σ i.succ = j.succ) :
    ph θ σ - ph θ (σ * swap 0 i.succ) = θ (i, j) := by
  unfold ph
  rw [← sum_sub_distrib]
  have hne : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have z : ∀ a ∈ (univ : Finset (Fin (m + 1))), a ∉ ({0, i.succ} : Finset (Fin (m + 1))) →
      ext0 θ (a, σ a) - ext0 θ (a, (σ * swap 0 i.succ) a) = 0 := by
    intro a _ ha
    simp only [mem_insert, mem_singleton, not_or] at ha
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne ha.1 ha.2, sub_self]
  rw [← sum_subset (subset_univ _) z, sum_pair hne, Perm.mul_apply, Perm.mul_apply, swap_apply_left,
    swap_apply_right, h0, hi]
  simp

lemma far_bound (hm : 1 ≤ m) {x : Mat (m + 1)} {ρ r : ℝ} (hρ : 0 ≤ ρ) (h : ((m + 1 : ℕ) : ℝ) * ρ ≤ 1 / 4)
    (hx : ∀ p, |x p - 1| ≤ ρ) (hr : 0 ≤ r) {θ : Mat m} (hθ : ∀ q, |θ q| ≤ Real.pi) (q : Fin m × Fin m)
    (hq : r ≤ |θ q|) :
    ‖Ec x θ‖ ≤ per x * Real.exp (-(r ^ 2 / (60 * ((m : ℝ) + 1) ^ 2))) := by
  obtain ⟨i, j⟩ := q
  have hw : ∀ σ, 1 / 2 ≤ tp x σ := by
    intro σ
    have := (abs_le.1 (tp_near hρ h hx (by omega) σ)).1
    linarith
  obtain ⟨hp, p0⟩ := per_near hρ h hx (by omega)
  set t := swap (0 : Fin (m + 1)) i.succ with ht
  set f : Perm (Fin (m + 1)) → ℂ := fun σ => (tp x σ : ℂ) * Complex.exp (ph θ σ * Complex.I) with hf
  set S := univ.filter fun σ : Perm (Fin (m + 1)) => σ 0 = 0 ∧ σ i.succ = j.succ with hS
  set g := (θ (i, j)) ^ 2 / Real.pi ^ 2 with hg
  have g0 : 0 ≤ g := by positivity
  have sh : ∑ σ, f (σ * t) = ∑ σ, f σ := Equiv.sum_comp (Equiv.mulRight t) f
  have shw : ∑ σ, tp x (σ * t) = per x := Equiv.sum_comp (Equiv.mulRight t) (tp x)
  have two : 2 * ‖Ec x θ‖ ≤ ∑ σ, ‖f σ + f (σ * t)‖ := by
    have e : (2 : ℂ) * Ec x θ = ∑ σ, (f σ + f (σ * t)) := by
      rw [sum_add_distrib, sh, two_mul]; rfl
    calc 2 * ‖Ec x θ‖ = ‖(2 : ℂ) * Ec x θ‖ := by rw [norm_mul]; simp
      _ ≤ _ := by rw [e]; exact norm_sum_le _ _
  have pt : ∀ σ, ‖f σ + f (σ * t)‖ ≤ tp x σ + tp x (σ * t) - (if σ ∈ S then 1 / 2 * g else 0) := by
    intro σ
    split_ifs with hs
    · obtain ⟨-, h0, hi⟩ := mem_filter.1 hs
      have d := ph_swap θ i j σ h0 hi
      have := two_terms (w := tp x σ) (w' := tp x (σ * t)) (w0 := 1 / 2) (a := ph θ σ) (a' := ph θ (σ * t))
        (by norm_num) (hw _) (hw _) (by rw [d]; exact hθ _)
      rwa [d] at this
    · rw [sub_zero]
      refine (norm_add_le _ _).trans ?_
      have n1 : ∀ σ, ‖f σ‖ = tp x σ := by
        intro σ
        rw [hf]
        simp only
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
          Real.norm_of_nonneg (by linarith [hw σ])]
      rw [n1, n1]
  have s := two.trans (sum_le_sum fun σ _ => pt σ)
  rw [sum_sub_distrib, sum_add_distrib, shw, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul] at s
  change 2 * ‖Ec x θ‖ ≤ per x + per x - _ at s
  have card : (S.card : ℝ) * (((m : ℝ) + 1) * m) = (m + 1) ! := by
    have := card_two_values (k := m + 1) (i := 0) (i' := i.succ) (j := 0) (j' := j.succ)
      (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have m0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have F1 : per x ≤ (m + 1) ! * (3 / 2) := by
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)); linarith
  have S1 : per x * (2 / 3) ≤ S.card * ((m : ℝ) + 1) ^ 2 := by
    have : (S.card : ℝ) * (((m : ℝ) + 1) * m) ≤ S.card * ((m : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
    linarith
  have gr : r ^ 2 / 10 ≤ g := by
    have h1 : r ^ 2 ≤ θ (i, j) ^ 2 := by rw [← sq_abs (θ (i, j))]; exact pow_le_pow_left₀ hr hq 2
    have h2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [hg]
    exact div_le_div₀ (sq_nonneg _) h1 (by positivity) h2
  have K0 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
  have fin : per x * (r ^ 2 / (60 * ((m : ℝ) + 1) ^ 2)) ≤ S.card * (1 / 2 * g) / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have a := mul_le_mul S1 gr (by positivity) (by positivity)
    nlinarith
  have ex := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(r ^ 2 / (60 * ((m : ℝ) + 1) ^ 2)))) p0.le
  linarith

/-! ## The integral -/

lemma cubeM_const (c : ℝ) : ∫ _θ, c ∂cubeM m = (2 * Real.pi) ^ (m * m) * c := by
  have e := integral_fintype_prod_eq_prod (ι := Fin m × Fin m) (𝕜 := ℝ) (fun _ _ => 1)
    (μ := fun _ => (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi))
  have o : ∫ _x in Set.Ioc (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp; ring
  simp only [o, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, one_pow] at e
  have e' : ∫ _θ, (1 : ℝ) ∂cubeM m = (2 * Real.pi) ^ (m * m) := e
  calc ∫ _θ, c ∂cubeM m = ∫ _θ, 1 * c ∂cubeM m := by simp only [one_mul]
    _ = _ := by rw [integral_mul_const, e']

/-- The bound on the angular integral, for `x` within `ρ` of the all-ones matrix. -/
theorem theta_le (hm : 1 ≤ m) (hn : 1 ≤ n) {x : Mat (m + 1)} {ρ r : ℝ} (hρ : 0 ≤ ρ)
    (h : ((m + 1 : ℕ) : ℝ) * ρ ≤ 1 / 4) (hx : ∀ p, |x p - 1| ≤ ρ) (hr : 0 ≤ r) (hr1 : 2 * m * r ≤ 1)
    (hl : 0 < lamA m r ρ) :
    ∫ θ, ‖Ec x θ‖ ^ (2 * n) ∂cubeM m ≤ per x ^ (2 * n) *
      (((m : ℝ) + 1) ^ m * Real.sqrt (Real.pi / (n * lamA m r ρ / m)) ^ (m * m) +
        (2 * Real.pi) ^ (m * m) * Real.exp (-(n * r ^ 2 / (30 * ((m : ℝ) + 1) ^ 2)))) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, p0⟩ := per_near hρ h hx (by omega)
  set c := n * lamA m r ρ / m with hc
  have c0 : 0 < c := by positivity
  set E := Real.exp (-(n * r ^ 2 / (30 * ((m : ℝ) + 1) ^ 2))) with hE
  have iG := integrable_Qa (m := m) hm c0
  have iG' : Integrable (fun θ : Mat m => Real.exp (-c * Qa θ)) (cubeM m) := by
    rw [cubeM_eq]; exact iG.integrableOn
  have iR : Integrable (fun θ : Mat m => per x ^ (2 * n) * (Real.exp (-c * Qa θ) + E)) (cubeM m) :=
    (iG'.add (integrable_const _)).const_mul _
  have iL : Integrable (fun θ : Mat m => ‖Ec x θ‖ ^ (2 * n)) (cubeM m) := by
    rw [cubeM_eq]
    have K : IsCompact (Set.univ.pi fun _ : Fin m × Fin m => Set.Icc (-Real.pi) Real.pi) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    exact (((continuous_Ec x).norm.pow _).continuousOn.integrableOn_compact K).mono_set
      (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
  have ae : ∀ᵐ θ ∂cubeM m, ‖Ec x θ‖ ^ (2 * n) ≤ per x ^ (2 * n) * (Real.exp (-c * Qa θ) + E) := by
    rw [cubeM_eq]
    refine (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)).mono fun θ hθ => ?_
    have hπ : ∀ q, |θ q| ≤ Real.pi := fun q => by
      have := hθ q (Set.mem_univ _)
      exact abs_le.2 ⟨this.1.le, this.2⟩
    have P0 : 0 ≤ per x ^ (2 * n) := by positivity
    by_cases hc' : ∀ q, |θ q| ≤ r
    · have a := pow_le_pow_left₀ (sq_nonneg _) (near_bound hm hρ h hx hr hr1 hc') n
      rw [← pow_mul, mul_pow, ← pow_mul, ← Real.exp_nat_mul] at a
      have e : (n : ℝ) * -(lamA m r ρ * (Qa θ / m)) = -c * Qa θ := by rw [hc]; ring
      rw [e] at a
      exact a.trans (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(n * r ^ 2 / (30 * ((m : ℝ) + 1) ^ 2)))]) P0)
    · obtain ⟨q, hq⟩ := not_forall.1 hc'
      have a := pow_le_pow_left₀ (norm_nonneg _) (far_bound hm hρ h hx hr hπ q (not_le.1 hq).le) (2 * n)
      rw [mul_pow, ← Real.exp_nat_mul] at a
      have e : ((2 * n : ℕ) : ℝ) * -(r ^ 2 / (60 * ((m : ℝ) + 1) ^ 2)) = -(n * r ^ 2 / (30 * ((m : ℝ) + 1) ^ 2)) := by
        push_cast; field_simp; ring
      rw [e] at a
      exact a.trans (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-c * Qa θ)]) P0)
  refine (integral_mono_ae iL iR ae).trans ?_
  rw [integral_const_mul, integral_add iG' (integrable_const _), cubeM_const]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
  rw [← integral_Qa hm c, cubeM_eq]
  exact setIntegral_le_integral iG (Filter.Eventually.of_forall fun θ => (Real.exp_pos _).le)

end

end LatinSeq.Gauss
