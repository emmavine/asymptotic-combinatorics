module

public import GrayFine.Defs

/-!
# Proposition 3.1: the regular tree

The solution `phi d s` of `1/φ = 1 + (d-1)/d s φ`, the pressure `tree d s` of the tree, its derivative (3.5), and its value for
large `s`.
-/

@[expose] public section

open Real

noncomputable section

namespace GrayFine

variable {d : ℕ} {s : ℝ}

/-- The ratio `(d-1)/d`. -/
def aa (d : ℕ) : ℝ := ((d : ℝ) - 1) / d

def phi (d : ℕ) (s : ℝ) : ℝ := 2 / (1 + √(1 + 4 * aa d * s))

lemma aa_pos (hd : 2 ≤ d) : 0 < aa d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (by linarith) (by linarith)

lemma aa_lt (hd : 2 ≤ d) : aa d < 1 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact (div_lt_one (by linarith)).mpr (by linarith)

lemma phi_pos : 0 < phi d s := by unfold phi; positivity

lemma phi_fixed (hd : 2 ≤ d) (hs : 0 ≤ s) : aa d * (s * phi d s ^ 2) = 1 - phi d s := by
  have ha := aa_pos hd
  set r := √(1 + 4 * aa d * s) with hr
  have h : r ^ 2 = 1 + 4 * aa d * s := sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have : phi d s = 2 / (1 + r) := rfl
  rw [this]
  field_simp
  linear_combination (-1 : ℝ) * h

lemma phi_lt_one (hd : 2 ≤ d) (hs : 0 < s) : phi d s < 1 := by
  have h := phi_fixed hd hs.le
  have := mul_pos (aa_pos hd) (mul_pos hs (pow_pos (phi_pos (d := d) (s := s)) 2))
  linarith

lemma phi_le_one (hd : 2 ≤ d) (hs : 0 ≤ s) : phi d s ≤ 1 := by
  have h := phi_fixed hd hs
  have := mul_nonneg (aa_pos hd).le (mul_nonneg hs (sq_nonneg (phi d s)))
  linarith

lemma phi_low (hd : 2 ≤ d) (hs : 0 ≤ s) : (phi d s)⁻¹ ≤ 1 + s := by
  have h := phi_fixed hd hs
  have hp := phi_pos (d := d) (s := s)
  have h1 := phi_le_one hd hs
  have ha := aa_lt hd
  rw [inv_le_iff_one_le_mul₀ hp]
  have h2 : aa d * (s * phi d s ^ 2) ≤ s * phi d s := by
    have h3 : 0 ≤ s * phi d s := by positivity
    calc aa d * (s * phi d s ^ 2) = (aa d * phi d s) * (s * phi d s) := by ring
      _ ≤ 1 * (s * phi d s) := by gcongr; nlinarith [aa_pos hd]
      _ = _ := one_mul _
  linarith

lemma phi_anti (hd : 2 ≤ d) {s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') : phi d s' ≤ phi d s := by
  have := aa_pos hd
  unfold phi
  gcongr

/-- `φ` as a function of `s`, and `s` as a function of `φ`. -/
lemma phi_eq (hd : 2 ≤ d) {φ : ℝ} (hφ : 0 < φ) (hφ1 : φ < 1) (h : aa d * (s * φ ^ 2) = 1 - φ) : phi d s = φ := by
  have ha := aa_pos hd
  have hs : 1 + 4 * aa d * s = (2 / φ - 1) ^ 2 := by
    field_simp
    linear_combination 4 * h
  have h2 : 1 ≤ 2 / φ := by rw [le_div_iff₀ hφ]; linarith
  rw [phi, hs, sqrt_sq (by linarith)]
  field_simp
  ring

def rootT (d : ℕ) (s : ℝ) : ℝ := (1 + s * phi d s)⁻¹

/-- Pressure of the tree, (3.5). -/
def tree (d : ℕ) (s : ℝ) : ℝ := log (1 + s * phi d s) - d / 2 * log (1 + s * phi d s ^ 2 / d)

lemma tree_zero : tree d 0 = 0 := by simp [tree]

lemma phi_hasDeriv (hd : 2 ≤ d) (hs : 0 ≤ s) : ∃ φ', HasDerivAt (phi d) φ' s := by
  have ha := aa_pos hd
  have h1 : HasDerivAt (fun s => 1 + 4 * aa d * s) (4 * aa d) s := by
    simpa using ((hasDerivAt_id s).const_mul (4 * aa d)).const_add 1
  have h2 := h1.sqrt (by positivity : (1 + 4 * aa d * s) ≠ 0)
  have h3 := (h2.const_add 1).fun_inv (by positivity)
  exact ⟨_, h3.const_mul 2⟩

lemma phi_continuousAt (hd : 2 ≤ d) (hs : 0 ≤ s) : ContinuousAt (phi d) s :=
  (phi_hasDeriv hd hs).choose_spec.continuousAt

lemma tree_continuousAt (hd : 2 ≤ d) (hs : 0 ≤ s) : ContinuousAt (tree d) s := by
  have h := phi_continuousAt hd hs
  have hp := phi_pos (d := d) (s := s)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ContinuousAt.sub (ContinuousAt.log (continuousAt_const.add (continuousAt_id.mul h)) ?_)
    (continuousAt_const.mul (ContinuousAt.log (continuousAt_const.add
      ((continuousAt_id.mul (h.pow 2)).div_const _)) ?_))
  · have : 0 ≤ id s * phi d s := mul_nonneg hs hp.le
    positivity
  · have : 0 ≤ id s * phi d s ^ 2 / d := div_nonneg (mul_nonneg hs (by positivity)) hd0.le
    exact (by linarith : (0 : ℝ) < 1 + id s * phi d s ^ 2 / d).ne'

/-- The derivative of the pressure of the tree. -/
theorem tree_hasDeriv (hd : 2 ≤ d) (hs : 0 < s) : HasDerivAt (tree d) ((1 - rootT d s) / (2 * s)) s := by
  obtain ⟨φ', h⟩ := phi_hasDeriv hd hs.le
  have hp := phi_pos (d := d) (s := s)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hf := phi_fixed hd hs.le
  set φ := phi d s with hφ
  have h1 : HasDerivAt (fun s => 1 + s * phi d s) (1 * φ + s * φ') s :=
    (((hasDerivAt_id s).mul h).const_add 1)
  have h2 : HasDerivAt (fun s => 1 + s * phi d s ^ 2 / d) ((1 * φ ^ 2 + s * (2 * φ * φ')) / d) s := by
    have h3 : HasDerivAt (fun s => phi d s ^ 2) (2 * φ * φ') s := by simpa using h.fun_pow 2
    exact ((((hasDerivAt_id s).mul h3).div_const _).const_add 1)
  have hA : 0 < 1 + s * φ := by positivity
  have hB : 0 < 1 + s * φ ^ 2 / d := by positivity
  have h4 := (h1.log hA.ne').sub ((h2.log hB.ne').const_mul (d / 2 : ℝ))
  -- the relation `φ (1 + s φ) = 1 + s φ^2 / d`
  have hrel : 1 + s * φ ^ 2 / d = φ * (1 + s * φ) := by
    rw [aa] at hf
    field_simp at hf ⊢
    linear_combination -hf
  refine h4.congr_deriv ?_
  rw [rootT, ← hφ]
  rw [hrel]
  field_simp
  ring

/-- The pressure of the tree for large `s`. -/
theorem tree_end (hd : 2 ≤ d) (hs : 0 < s) (hφ : phi d s ≤ 1 / 2) :
    tree d s - log s / 2 + log d / 2 ≤ beta d + 2 * phi d s := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hN : (0 : ℝ) < d - 1 := by linarith
  have hp := phi_pos (d := d) (s := s)
  have hf := phi_fixed hd hs.le
  set φ := phi d s with hφd
  set ω := s * φ ^ 2 / d with hω
  have hω0 : 0 < ω := by positivity
  have hωN : (d - 1) * ω = 1 - φ := by rw [← hf, aa, hω]; field_simp
  have hrel : 1 + s * φ = (1 + ω) / φ := by
    rw [aa] at hf
    rw [hω]
    field_simp at hf ⊢
    linear_combination hf
  have hsω : s = d * ω / φ ^ 2 := by rw [hω]; field_simp
  have h1 : tree d s - log s / 2 + log d / 2 = -(d / 2 - 1) * log (1 + ω) - log ω / 2 := by
    have e1 : log (1 + s * φ) = log (1 + ω) - log φ := by rw [hrel, log_div (by positivity) hp.ne']
    have e2 : log s = log d + log ω - 2 * log φ := by
      conv_lhs => rw [hsω]
      rw [log_div (by positivity) (by positivity), log_mul hd0.ne' hω0.ne', log_pow]
      norm_num
    rw [tree, ← hφd, ← hω, e1, e2]
    ring
  rw [h1]
  -- comparison with the value at `1/(d-1)`
  set w := 1 / ((d : ℝ) - 1) with hw
  have hw0 : 0 < w := by positivity
  have hωw : ω = (1 - φ) * w := by rw [hw]; field_simp; linarith
  have h2 : beta d = -(d / 2 - 1) * log (1 + w) - log w / 2 := by
    have e : 1 + w = d / (d - 1) := by rw [hw]; field_simp; ring
    rw [e, log_div hd0.ne' hN.ne', hw, one_div, log_inv, beta]
    ring
  rw [h2]
  have h3 : log w - 2 * φ ≤ log ω := by
    rw [hωw, log_mul (by linarith) hw0.ne']
    have : -(2 * φ) ≤ log (1 - φ) := by
      have h := one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - φ)
      have h' : (1 - φ)⁻¹ ≤ 1 + 2 * φ := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      linarith
    linarith
  have h4 : log (1 + w) ≤ log (1 + ω) + φ * w := by
    have h := log_le_sub_one_of_pos (div_pos (by positivity : 0 < 1 + w) (by positivity : 0 < 1 + ω))
    rw [log_div (by positivity) (by positivity)] at h
    have : (1 + w) / (1 + ω) - 1 ≤ φ * w := by
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      have : 1 + w - (1 + ω) = φ * w := by rw [hωw]; ring
      rw [this]
      have : 0 ≤ φ * w * ω := by positivity
      linarith
    linarith
  have h5 : (d / 2 - 1) * (φ * w) ≤ φ := by
    have : (d / 2 - 1) * w ≤ 1 := by
      rw [hw, mul_one_div, div_le_one hN]; linarith
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ (d : ℝ) / 2 - 1)
  nlinarith

end GrayFine
