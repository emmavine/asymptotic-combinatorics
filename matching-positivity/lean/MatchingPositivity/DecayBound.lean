module

public import MatchingPositivity.Coefficient

/-! # Uniform exponential decay -/

@[expose] public section


open Finset Real

namespace MatchingPositivity

/-! ### Stirling bounds -/

noncomputable def st (x : ℝ) : ℝ := x * log x - x

lemma log_factorial_bounds (m : ℕ) :
    log (m + 1) / 2 + st m ≤ log m.factorial ∧
      log m.factorial ≤ 1 + log (m + 1) / 2 + st m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [st]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS : log (Stirling.stirlingSeq m) = log m.factorial - log (2 * m) / 2 - st m := by
    rw [Stirling.log_stirlingSeq_formula, st, log_div hm'.ne' (exp_ne_zero 1), log_exp]; ring
  have hlow := Stirling.sqrt_pi_le_stirlingSeq hm.ne'
  have hup : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  have hpos : 0 < Stirling.stirlingSeq m := (by positivity : (0 : ℝ) < √π).trans_le hlow
  have e1 := log_le_log (by positivity) hlow
  have e2 := log_le_log hpos hup
  rw [hS, log_sqrt pi_pos.le] at e1
  rw [hS, Stirling.log_stirlingSeq_formula] at e2
  have e3 : log (2 * m : ℝ) = log 2 + log m := log_mul (by norm_num) hm'.ne'
  have e4 : log ((m : ℝ) + 1) ≤ log 2 + log m := by
    rw [← e3]; exact log_le_log (by positivity) (by linarith)
  have e5 : log (m : ℝ) ≤ log (m + 1) := log_le_log hm' (by linarith)
  have e6 : 0 ≤ log π := log_nonneg (by linarith [pi_gt_three])
  constructor
  · linarith
  · simp at e2; linarith

/-! ### The exponent -/

noncomputable def xx (d u : ℝ) : ℝ := d * u ^ 2 / (d - 1 + u ^ 2)

noncomputable def ee (d σ u : ℝ) : ℝ :=
  -(d - xx d u) / 2 * log (d - 1) - (d - 2) / 2 * log (d - 1 + u ^ 2) +
    (d - 1 - xx d u) * log (d - 1 + σ * u) - (1 - xx d u) * log (1 + σ * u)

/-- the rate: `log (d / (2 √(d-1)))` -/
noncomputable def rate (d : ℝ) : ℝ := log d - log 2 - log (d - 1) / 2

lemma rate_pos {d : ℝ} (hd : 3 ≤ d) : 0 < rate d := by
  have h : log (2 ^ 2 * (d - 1)) < log (d ^ 2) :=
    log_lt_log (by nlinarith) (by nlinarith [sq_nonneg (d - 2)])
  rw [log_mul (by norm_num) (by linarith), log_pow, log_pow] at h
  push_cast at h; unfold rate; linarith

lemma ee_le {d σ u : ℝ} (hd : 3 ≤ d) (hσ : σ ^ 2 = 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ee d σ u ≤ -(rate d * xx d u) := by
  have hσ' : σ = 1 ∨ σ = -1 := by
    have : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  have hσl : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → -1 ≤ σ * v ∧ σ * v ≤ 1 := by
    intro v h0 h1; rcases hσ' with rfl | rfl <;> constructor <;> linarith
  set h : ℝ → ℝ := fun u => ee d σ u + rate d * xx d u with hh
  have hS : ∀ v : ℝ, d - 1 + v ^ 2 ≠ 0 := fun v => by nlinarith [sq_nonneg v]
  have hcx : Continuous (xx d) := by
    unfold xx; exact (by fun_prop : Continuous fun u : ℝ => d * u ^ 2).div (by fun_prop) hS
  have hcont : ContinuousOn h (Set.Icc 0 1) := by
    have e : ∀ v ∈ Set.Icc (0 : ℝ) 1, h v =
        -(d - xx d v) / 2 * log (d - 1) - (d - 2) / 2 * log (d - 1 + v ^ 2) +
        (d - 1 - xx d v) * log (d - 1 + σ * v) -
        (d - 1) * (1 - σ * v) / (d - 1 + v ^ 2) * ((1 + σ * v) * log (1 + σ * v)) +
        rate d * xx d v := by
      intro v _
      have : 1 - xx d v = (d - 1) * (1 - σ * v) / (d - 1 + v ^ 2) * (1 + σ * v) := by
        have hSv := hS v
        rw [xx]; field_simp; linear_combination ((d - 1) * v ^ 2) * hσ
      simp only [hh, ee]; rw [this]; ring
    refine ContinuousOn.congr ?_ e
    have c1 : ContinuousOn (fun v : ℝ => log (d - 1 + v ^ 2)) (Set.Icc 0 1) :=
      ContinuousOn.log (by fun_prop) fun v _ => hS v
    have c2 : ContinuousOn (fun v : ℝ => log (d - 1 + σ * v)) (Set.Icc 0 1) :=
      ContinuousOn.log (by fun_prop) fun v hv => by
        have := hσl v hv.1 hv.2; exact (by linarith : (0 : ℝ) < d - 1 + σ * v).ne'
    have c3 : Continuous (fun v : ℝ => (1 + σ * v) * log (1 + σ * v)) :=
      continuous_mul_log.comp (by fun_prop : Continuous fun v : ℝ => 1 + σ * v)
    have c4 : Continuous (fun v : ℝ => (d - 1) * (1 - σ * v) / (d - 1 + v ^ 2)) :=
      (by fun_prop : Continuous fun v : ℝ => (d - 1) * (1 - σ * v)).div (by fun_prop) hS
    have c5 := hcx.continuousOn (s := Set.Icc (0 : ℝ) 1)
    have c3' := c3.continuousOn (s := Set.Icc (0 : ℝ) 1)
    have c4' := c4.continuousOn (s := Set.Icc (0 : ℝ) 1)
    fun_prop
  have hder : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h
      ((2 * d * v * (d - 1) / (d - 1 + v ^ 2) ^ 2) *
        (log d - log 2 - log (d - 1 + σ * v) + log (1 + σ * v))) v := by
    intro v hv
    have p1 : 0 < 1 + σ * v := by
      rcases hσ' with rfl | rfl
      · linarith [hv.1]
      · linarith [hv.2]
    have p2 : 0 < d - 1 + σ * v := by linarith
    have p3 : 0 < d - 1 + v ^ 2 := by nlinarith [sq_nonneg v]
    have dx : HasDerivAt (xx d) (2 * d * v * (d - 1) / (d - 1 + v ^ 2) ^ 2) v := by
      have a := ((hasDerivAt_pow 2 v).const_mul d).div ((hasDerivAt_pow 2 v).const_add (d - 1)) p3.ne'
      refine a.congr_deriv ?_
      field_simp; push_cast; ring
    have l1 : HasDerivAt (fun v : ℝ => log (d - 1 + v ^ 2)) (2 * v / (d - 1 + v ^ 2)) v := by
      have a := ((hasDerivAt_pow 2 v).const_add (d - 1)).log p3.ne'
      refine a.congr_deriv ?_; simp
    have lin : ∀ c : ℝ, HasDerivAt (fun v : ℝ => c + σ * v) σ v := fun c => by
      have := ((hasDerivAt_id v).const_mul σ).const_add c; simpa using this
    have l2 := (lin (d - 1)).log p2.ne'
    have l3 := (lin 1).log p1.ne'
    have t1 := ((dx.const_sub d).neg.div_const 2).mul_const (log (d - 1))
    have t2 := l1.const_mul ((d - 2) / 2)
    have t3 := (dx.const_sub (d - 1)).mul l2
    have t4 := (dx.const_sub 1).mul l3
    have t5 := dx.const_mul (rate d)
    have t := (((t1.sub t2).add t3).sub t4).add t5
    refine t.congr_deriv ?_
    have key : -((d - 2) / 2 * (2 * v / (d - 1 + v ^ 2))) + (d - 1 - xx d v) * (σ / (d - 1 + σ * v)) -
        (1 - xx d v) * (σ / (1 + σ * v)) = 0 := by
      have e1 : d - 1 - xx d v = (d - 1 + σ * v) * (d - 1 - σ * v) / (d - 1 + v ^ 2) := by
        rw [xx, eq_div_iff p3.ne', sub_mul, div_mul_cancel₀ _ p3.ne']
        linear_combination (v ^ 2) * hσ
      have e2 : 1 - xx d v = (1 + σ * v) * ((d - 1) * (1 - σ * v)) / (d - 1 + v ^ 2) := by
        rw [xx, eq_div_iff p3.ne', sub_mul, div_mul_cancel₀ _ p3.ne']
        linear_combination ((d - 1) * v ^ 2) * hσ
      have p1' := p1.ne'
      have p2' := p2.ne'
      have f1 : (d - 1 - xx d v) * (σ / (d - 1 + σ * v)) = (d - 1 - σ * v) * σ / (d - 1 + v ^ 2) := by
        rw [e1, div_mul_div_comm, div_eq_div_iff (mul_ne_zero p3.ne' p2') p3.ne']; ring
      have f2 : (1 - xx d v) * (σ / (1 + σ * v)) =
          (d - 1) * (1 - σ * v) * σ / (d - 1 + v ^ 2) := by
        rw [e2, div_mul_div_comm, div_eq_div_iff (mul_ne_zero p3.ne' p1') p3.ne']; ring
      rw [f1, f2]
      have p3' := p3.ne'
      field_simp
      linear_combination ((d - 2) * v) * hσ
    simp only [rate]
    linear_combination key
  have hanti : AntitoneOn h (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv
      exact (hder v hv).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(hder v hv).deriv]
      have p1 : 0 < 1 + σ * v := by
        rcases hσ' with rfl | rfl
        · linarith [hv.1]
        · linarith [hv.2]
      have p2 : 0 < d - 1 + σ * v := by linarith
      have p4 := (hσl v hv.1.le hv.2.le).2
      refine mul_nonpos_of_nonneg_of_nonpos ?_ ?_
      · have := hv.1; have : 0 ≤ d - 1 := by linarith
        positivity
      · have : log (d * (1 + σ * v)) ≤ log (2 * (d - 1 + σ * v)) :=
          log_le_log (mul_pos (by linarith) p1) (by nlinarith)
        rw [log_mul (by linarith) p1.ne', log_mul (by norm_num) p2.ne'] at this
        linarith
  have h0 : h 0 = 0 := by simp [hh, ee, xx]; ring
  have := hanti (Set.mem_Icc.2 ⟨le_rfl, zero_le_one⟩) (Set.mem_Icc.2 ⟨hu0, hu1⟩) hu0
  rw [h0] at this
  simp only [hh] at this; linarith

/-! ### The maximum on a circle -/

lemma circle_bound {q β ρ : ℝ} (hq : 0 < q) (hβ : 0 < β) (hρ : 0 < ρ) (h1 : q * ρ < 1)
    (h2 : β * ρ < 1) (p s : ℕ) {w : ℂ} (hw : ‖w‖ = ρ) {B : ℝ}
    (hp : -(p * log (1 + q * ρ) + s * log (1 - β * ρ)) ≤ B)
    (hm : -(p * log (1 - q * ρ) + s * log (1 + β * ρ)) ≤ B) :
    ‖(1 + q * w)⁻¹ ^ p * (1 - β * w)⁻¹ ^ s‖ ≤ exp B := by
  have hre : |w.re| ≤ ρ := hw ▸ Complex.abs_re_le_norm w
  have hn : w.re ^ 2 + w.im ^ 2 = ρ ^ 2 := by
    rw [← hw, Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨hr1, hr2⟩ := abs_le.1 hre
  set t : ℝ := (w.re + ρ) / (2 * ρ)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have htr : w.re = t * ρ + (1 - t) * (-ρ) := by simp only [t]; field_simp; ring
  have n1 : ‖(1 : ℂ) + q * w‖ ^ 2 = t * (1 + q * ρ) ^ 2 + (1 - t) * (1 - q * ρ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
    linear_combination q ^ 2 * hn + 2 * q * htr
  have n2 : ‖(1 : ℂ) - β * w‖ ^ 2 = t * (1 - β * ρ) ^ 2 + (1 - t) * (1 + β * ρ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    linear_combination β ^ 2 * hn - 2 * β * htr
  have a1 : 0 < 1 - q * ρ := by linarith
  have a2 : 0 < 1 + q * ρ := by positivity
  have a3 : 0 < 1 - β * ρ := by linarith
  have a4 : 0 < 1 + β * ρ := by positivity
  have conc := strictConcaveOn_log_Ioi.concaveOn
  have c1 := conc.2 (x := (1 + q * ρ) ^ 2) (y := (1 - q * ρ) ^ 2) (Set.mem_Ioi.2 (by positivity))
    (Set.mem_Ioi.2 (by positivity)) ht0 (sub_nonneg.2 ht1) (by ring)
  have c2 := conc.2 (x := (1 - β * ρ) ^ 2) (y := (1 + β * ρ) ^ 2) (Set.mem_Ioi.2 (by positivity))
    (Set.mem_Ioi.2 (by positivity)) ht0 (sub_nonneg.2 ht1) (by ring)
  simp only [smul_eq_mul, log_pow] at c1 c2
  rw [← n1, log_pow] at c1
  rw [← n2, log_pow] at c2
  push_cast at c1 c2
  have np : ∀ (a b : ℝ), 0 < a → 0 < b → 0 < t * a ^ 2 + (1 - t) * b ^ 2 := by
    intro a b ha hb
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h]; simp; positivity
    · have : 0 ≤ (1 - t) * b ^ 2 := mul_nonneg (by linarith) (by positivity)
      have : 0 < t * a ^ 2 := by positivity
      linarith
  have m1 : 0 < ‖(1 : ℂ) + q * w‖ := by
    have := np _ _ a2 a1; rw [← n1] at this
    exact (norm_nonneg _).lt_of_ne' (sq_pos_iff.1 this)
  have m2 : 0 < ‖(1 : ℂ) - β * w‖ := by
    have := np _ _ a3 a4; rw [← n2] at this
    exact (norm_nonneg _).lt_of_ne' (sq_pos_iff.1 this)
  have e : ‖(1 + q * w)⁻¹ ^ p * (1 - β * w)⁻¹ ^ s‖ =
      exp (-(p * log ‖(1 : ℂ) + q * w‖ + s * log ‖(1 : ℂ) - β * w‖)) := by
    rw [norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, neg_add, exp_add, ← mul_neg, ← mul_neg,
      ← log_inv, ← log_inv, exp_nat_mul, exp_nat_mul, exp_log (by positivity), exp_log (by positivity)]
  rw [e, exp_le_exp]
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have d1 := mul_le_mul_of_nonneg_left c1 hp0
  have d2 := mul_le_mul_of_nonneg_left c2 hs0
  have d3 := mul_le_mul_of_nonneg_left hp ht0
  have d4 := mul_le_mul_of_nonneg_left hm (sub_nonneg.2 ht1)
  nlinarith

end MatchingPositivity
