module

public import Mathlib

/-!
# The exponent of the first moment is negative

`F x y p q` is the exponential rate of the expected number of balanced configurations, relative
to `4 ^ (6 m)`.  Here `x, y` are the proportions of type A groups occupied on the left and on the
right, `p, q` the same for the type B groups.  `F_le` : on the balanced domain,
`F ≤ log (9993 / 10000)`.

The proof first symmetrises (`F - G ≤ 0`, by the scaling of the function `J`), then uses that the
two-variable function `G` lies below its tangent plane at one rational point; the plane is
controlled by three comparisons of rational numbers.
-/

@[expose] public section

namespace IndepGray

open Real Set

/-- `v log v`. -/
noncomputable def L (v : ℝ) : ℝ := v * log v

@[simp] theorem L_zero : L 0 = 0 := by simp [L]

theorem continuous_L : Continuous L := by unfold L; exact continuous_mul_log

theorem hasDerivAt_L_affine (a c : ℝ) {z : ℝ} (h : a + c * z ≠ 0) :
    HasDerivAt (fun z => L (a + c * z)) (c * (log (a + c * z) + 1)) z := by
  have h1 : HasDerivAt (fun z : ℝ => a + c * z) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).const_add a
  have := (hasDerivAt_mul_log h).comp z h1
  rw [mul_comm c]; exact this

theorem hasDerivAt_log_affine (a c : ℝ) {z : ℝ} (h : a + c * z ≠ 0) :
    HasDerivAt (fun z => log (a + c * z)) (c / (a + c * z)) z := by
  have h1 : HasDerivAt (fun z : ℝ => a + c * z) c z := by
    simpa using ((hasDerivAt_id z).const_mul c).const_add a
  exact h1.log h

/-- A function with nonpositive second derivative lies below its tangents. -/
theorem tangent_bound {f f' f'' : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Ioo a b)
    (hf : ContinuousOn f (Icc a b)) (h1 : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x) (h3 : ∀ x ∈ Ioo a b, f'' x ≤ 0)
    {x : ℝ} (hx : x ∈ Icc a b) : f x ≤ f c + f' c * (x - c) := by
  have anti : AntitoneOn f' (Ioo a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo a b)
    · exact fun y hy => (h2 y hy).continuousAt.continuousWithinAt
    · rw [interior_Ioo]; exact fun y hy => (h2 y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]; intro y hy; rw [(h2 y hy).deriv]; exact h3 y hy
  rcases lt_trichotomy x c with h | h | h
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f f' h
      (hf.mono (Icc_subset_Icc hx.1 hc.2.le)) (fun y hy => h1 y ⟨hx.1.trans_lt hy.1, hy.2.trans hc.2⟩)
    have := anti ⟨hx.1.trans_lt hξ.1, hξ.2.trans hc.2⟩ hc hξ.2.le
    rw [e, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f f' h
      (hf.mono (Icc_subset_Icc hc.1.le hx.2)) (fun y hy => h1 y ⟨hc.1.trans hy.1, hy.2.trans_le hx.2⟩)
    have := anti hc ⟨hc.1.trans hξ.1, hξ.2.trans_le hx.2⟩ hξ.1.le
    rw [e, div_le_iff₀ (by linarith)] at this
    linarith

/-! ### The symmetric second difference -/

/-- Symmetric second difference of `L`. -/
noncomputable def J (s v : ℝ) : ℝ := L (s + v) + L (s - v) - 2 * L s

theorem J_neg (s v : ℝ) : J s (-v) = J s v := by unfold J; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring

theorem J_abs (s v : ℝ) : J s |v| = J s v := by
  rcases abs_choice v with h | h <;> rw [h]; exact J_neg s v

theorem J_zero (s : ℝ) : J s 0 = 0 := by unfold J; simp; ring

theorem J_anti {s t v : ℝ} (hv : |v| ≤ s) (hst : s ≤ t) : J t v ≤ J s v := by
  rw [← J_abs t, ← J_abs s]
  set w := |v|
  have hw : 0 ≤ w := abs_nonneg v
  have anti : AntitoneOn (fun s => J s w) (Ici w) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici w)
    · unfold J; have := continuous_L; fun_prop
    · rw [interior_Ici]; intro y hy
      have hy : w < y := hy
      apply DifferentiableAt.differentiableWithinAt
      unfold J L
      have h1 : y + w ≠ 0 := by linarith
      have h2 : y - w ≠ 0 := by linarith
      have h3 : y ≠ 0 := by linarith
      fun_prop (disch := assumption)
    · rw [interior_Ici]; intro y hy
      have hy : w < y := hy
      have d1 := hasDerivAt_L_affine w 1 (z := y) (by linarith)
      have d2 := hasDerivAt_L_affine (-w) 1 (z := y) (by linarith)
      have d3 := hasDerivAt_L_affine 0 1 (z := y) (by linarith)
      have d := (d1.add d2).sub (d3.const_mul 2)
      have e : (fun s => J s w) = ((fun z => L (w + 1 * z)) + fun z => L (-w + 1 * z)) -
          fun z => 2 * L (0 + 1 * z) := by
        funext s; simp only [J, Pi.sub_apply, Pi.add_apply]
        rw [show w + 1 * s = s + w by ring, show -w + 1 * s = s - w by ring,
          show 0 + 1 * s = s by ring]
      rw [e, d.deriv]
      have : log (w + 1 * y) + log (-w + 1 * y) ≤ 2 * log (0 + 1 * y) := by
        rw [← log_mul (by linarith) (by linarith), two_mul, ← log_mul (by linarith) (by linarith)]
        apply log_le_log (mul_pos (by linarith) (by linarith))
        nlinarith
      linarith
  exact anti hv (hv.trans hst) hst

theorem J_nonneg {s v : ℝ} (hv : |v| ≤ s) : 0 ≤ J s v := by
  -- convexity of `v log v`
  have m1 : s + v ∈ Ici (0 : ℝ) := by have := (abs_le.1 hv).1; simp only [mem_Ici]; linarith
  have m2 : s - v ∈ Ici (0 : ℝ) := by have := (abs_le.1 hv).2; simp only [mem_Ici]; linarith
  have h := (Real.convexOn_mul_log).2 m1 m2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * (s + v) + 1 / 2 * (s - v) = s by ring] at h
  unfold J L; linarith

theorem log_ratio_scale {s c v : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hv : 0 ≤ v) (hs : v < s) :
    log (s + c * v) - log (s - c * v) ≤ c * (log (s + v) - log (s - v)) := by
  have hs0 : 0 < s := by linarith
  have hcv : c * v ≤ v := mul_le_of_le_one_left hv hc1
  have hcv0 : 0 ≤ c * v := mul_nonneg hc hv
  have key : ∀ w, 0 ≤ w → w < s → HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * (w / s) ^ (2 * k + 1))
      (log (s + w) - log (s - w)) := by
    intro w hw hws
    have h := hasSum_log_sub_log_of_abs_lt_one (x := w / s) (by
      rw [abs_of_nonneg (by positivity), div_lt_one hs0]; exact hws)
    have e1 : log (s + w) = log s + log (1 + w / s) := by
      rw [← log_mul hs0.ne' (by positivity)]; congr 1; field_simp
    have h1 : 0 < 1 - w / s := by rw [sub_pos, div_lt_one hs0]; exact hws
    have e2 : log (s - w) = log s + log (1 - w / s) := by
      rw [← log_mul hs0.ne' h1.ne']; congr 1; field_simp
    rw [e1, e2, add_sub_add_left_eq_sub]; exact h
  refine hasSum_le (fun k => ?_) (key _ hcv0 (by linarith)) ((key v hv hs).mul_left c)
  rw [mul_div_assoc, mul_pow]
  have h1 : c ^ (2 * k + 1) ≤ c := by
    calc c ^ (2 * k + 1) = c ^ (2 * k) * c := pow_succ _ _
      _ ≤ 1 * c := by gcongr; exact pow_le_one₀ hc hc1
      _ = c := one_mul c
  have h2 : (0 : ℝ) ≤ 2 * (1 / (2 * k + 1)) * (v / s) ^ (2 * k + 1) := by positivity
  nlinarith

theorem J_scale_aux {s c v : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hv : 0 ≤ v) (hs : v ≤ s) :
    J s (c * v) ≤ c ^ 2 * J s v := by
  have mono : MonotoneOn (fun v => c ^ 2 * J s v - J s (c * v)) (Icc 0 s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
    · unfold J; have := continuous_L; fun_prop
    all_goals
      rw [interior_Icc]; intro y hy
      have hy1 : 0 < y := hy.1
      have hy2 : y < s := hy.2
      have hcy : c * y ≤ y := mul_le_of_le_one_left hy1.le hc1
      have hcy0 : 0 ≤ c * y := mul_nonneg hc hy1.le
      have d1 := hasDerivAt_L_affine s 1 (z := y) (by linarith)
      have d2 := hasDerivAt_L_affine s (-1) (z := y) (by linarith)
      have d3 := hasDerivAt_L_affine s c (z := y) (by linarith)
      have d4 := hasDerivAt_L_affine s (-c) (z := y) (by linarith)
      have d := (((d1.add d2).sub_const (2 * L s)).const_mul (c ^ 2)).sub
        ((d3.add d4).sub_const (2 * L s))
      have e : (fun v => c ^ 2 * J s v - J s (c * v)) = (fun y => c ^ 2 *
          (((fun z => L (s + 1 * z)) + fun z => L (s + -1 * z)) y - 2 * L s)) - fun y =>
          (((fun z => L (s + c * z)) + fun z => L (s + -c * z)) y - 2 * L s) := by
        funext v; simp only [J, Pi.sub_apply, Pi.add_apply]
        rw [show s + 1 * v = s + v by ring, show s + -1 * v = s - v by ring,
          show s + -c * v = s - c * v by ring]
    · rw [e]; exact d.differentiableAt.differentiableWithinAt
    · rw [e, d.deriv]
      have h := log_ratio_scale hc hc1 hy1.le hy2
      rw [show s + 1 * y = s + y by ring, show s + -1 * y = s - y by ring,
          show s + -c * y = s - c * y by ring]
      nlinarith [mul_le_mul_of_nonneg_left h hc]
  have := mono (left_mem_Icc.2 (hv.trans hs)) ⟨hv, hs⟩ hv
  simp only [mul_zero, J_zero, sub_zero] at this
  linarith

/-- `J s (c v) ≤ c² J s v` for `|c| ≤ 1`. -/
theorem J_scale {s c v : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hs : |v| ≤ s) :
    J s (c * v) ≤ c ^ 2 * J s v := by
  rw [← J_abs s (c * v), ← J_abs s v, abs_mul, abs_of_nonneg hc]
  exact J_scale_aux hc hc1 (abs_nonneg v) hs

/-! ### The rate function -/

/-- The exponential rate. -/
noncomputable def F (x y p q : ℝ) : ℝ :=
  -L x - L y - 5 * L p - 5 * L q + 6 * L (1 - x) + 6 * L (1 - y) + 30 * L (1 - p) + 30 * L (1 - q)
    + 4 * L (1 - x / 4) + 4 * L (1 - y / 4) - 2 * L (1 - x - y) - 4 * L (1 - (x + y) / 4)
    - 30 * L (1 - p - q) - 5 * L (1 - x - q) - 5 * L (1 - p - y)
    + (x + y) * log 4 + (1 - x - y) * log 2 + 5 * (p + q) * log 5 - 6 * log 4

theorem F_sub (z b u : ℝ) : F (z + b) (z - b) (u - b / 5) (u + b / 5) - F z z u u =
    -J z b - 5 * J u (b / 5) + 6 * J (1 - z) b + 30 * J (1 - u) (b / 5) + 4 * J (1 - z / 4) (b / 4)
      - 5 * J (1 - z - u) (6 / 5 * b) := by
  unfold F J
  rw [show 1 - (z + b) = 1 - z - b by ring, show 1 - (z - b) = 1 - z + b by ring,
    show 1 - (u - b / 5) = 1 - u + b / 5 by ring, show 1 - (u + b / 5) = 1 - u - b / 5 by ring,
    show 1 - (z + b) / 4 = 1 - z / 4 - b / 4 by ring, show 1 - (z - b) / 4 = 1 - z / 4 + b / 4 by ring,
    show 1 - z - b - (z - b) = 1 - z - z by ring, show z + b + (z - b) = z + z by ring,
    show 1 - u + b / 5 - (u + b / 5) = 1 - u - u by ring,
    show 1 - z - b - (u + b / 5) = 1 - z - u - 6 / 5 * b by ring,
    show 1 - u + b / 5 - (z - b) = 1 - z - u + 6 / 5 * b by ring,
    show 1 - u - z = 1 - z - u by ring]
  ring

theorem F_le_symm {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : x + y ≤ 1) (h2 : p + q ≤ 1) (h3 : x + q ≤ 1) (h4 : p + y ≤ 1)
    (h : x - y + 5 * (p - q) = 0) :
    F x y p q ≤ F ((x + y) / 2) ((x + y) / 2) ((p + q) / 2) ((p + q) / 2) := by
  set z := (x + y) / 2 with hz
  set u := (p + q) / 2 with hu
  set b := (x - y) / 2 with hb
  have e1 : x = z + b := by rw [hz, hb]; ring
  have e2 : y = z - b := by rw [hz, hb]; ring
  have e3 : p = u - b / 5 := by rw [hu, hb]; linarith
  have e4 : q = u + b / 5 := by rw [hu, hb]; linarith
  have hd := F_sub z b u
  rw [← e1, ← e2, ← e3, ← e4] at hd
  set w := 1 - z - u with hw
  have bz : |b| ≤ z := abs_le.2 ⟨by linarith, by linarith⟩
  have bu : |b / 5| ≤ u := abs_le.2 ⟨by linarith, by linarith⟩
  have bw : |6 / 5 * b| ≤ w := abs_le.2 ⟨by linarith, by linarith⟩
  have bw' : |b| ≤ w := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5)] at bw
    nlinarith [abs_nonneg b]
  have bw5 : |b / 5| ≤ w := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]; linarith [abs_nonneg b]
  have bw4 : |b / 4| ≤ w := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith [abs_nonneg b]
  have i1 : J (1 - z) b ≤ J z b := J_anti bz (by linarith)
  have i2 : J (1 - u) (b / 5) ≤ J u (b / 5) := J_anti bu (by linarith)
  have i3 : J (1 - z) b ≤ J w b := J_anti bw' (by linarith)
  have i4 : J (1 - u) (b / 5) ≤ J w (b / 5) := J_anti bw5 (by linarith)
  have i5 : J (1 - z / 4) (b / 4) ≤ J w (b / 4) := J_anti bw4 (by linarith)
  have j1 : J w (b / 5) ≤ (1 / 5) ^ 2 * J w b := by
    rw [show b / 5 = 1 / 5 * b by ring]; exact J_scale (by norm_num) (by norm_num) bw'
  have j2 : J w (b / 4) ≤ (1 / 4) ^ 2 * J w b := by
    rw [show b / 4 = 1 / 4 * b by ring]; exact J_scale (by norm_num) (by norm_num) bw'
  have j3 : J w b ≤ (5 / 6) ^ 2 * J w (6 / 5 * b) := by
    have := J_scale (c := 5 / 6) (by norm_num) (by norm_num) bw
    rwa [show 5 / 6 * (6 / 5 * b) = b by ring] at this
  have j0 := J_nonneg bw'
  nlinarith

/-! ### The tangent plane -/

/-- The part of `F z z u u` depending on `z` alone, without the linear terms. -/
noncomputable def g₁ (z : ℝ) : ℝ :=
  -2 * L (0 + 1 * z) - 2 * L (1 + -2 * z) + 12 * L (1 + -1 * z) + 8 * L (1 + -(1 / 4) * z)
    - 4 * L (1 + -(1 / 2) * z)

/-- The same for `u`. -/
noncomputable def g₂ (u : ℝ) : ℝ :=
  -10 * L (0 + 1 * u) - 30 * L (1 + -2 * u) + 60 * L (1 + -1 * u)

theorem g₁_tangent {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    g₁ z ≤ g₁ c + (-2 * (1 * (log (0 + 1 * c) + 1)) - 2 * (-2 * (log (1 + -2 * c) + 1))
      + 12 * (-1 * (log (1 + -1 * c) + 1)) + 8 * (-(1 / 4) * (log (1 + -(1 / 4) * c) + 1))
      - 4 * (-(1 / 2) * (log (1 + -(1 / 2) * c) + 1))) * (z - c) := by
  refine tangent_bound (f := g₁) (f' := fun c => -2 * (1 * (log (0 + 1 * c) + 1))
      - 2 * (-2 * (log (1 + -2 * c) + 1))
      + 12 * (-1 * (log (1 + -1 * c) + 1)) + 8 * (-(1 / 4) * (log (1 + -(1 / 4) * c) + 1))
      - 4 * (-(1 / 2) * (log (1 + -(1 / 2) * c) + 1)))
      (f'' := fun c => -2 * (1 * (1 / (0 + 1 * c))) - 2 * (-2 * (-2 / (1 + -2 * c)))
      + 12 * (-1 * (-1 / (1 + -1 * c))) + 8 * (-(1 / 4) * (-(1 / 4) / (1 + -(1 / 4) * c)))
      - 4 * (-(1 / 2) * (-(1 / 2) / (1 + -(1 / 2) * c)))) hc ?_ ?_ ?_ ?_ hz
  · unfold g₁; have := continuous_L; fun_prop
  · rintro x ⟨h0, h1⟩
    exact ((((hasDerivAt_L_affine 0 1 (by linarith)).const_mul _).sub
      ((hasDerivAt_L_affine 1 (-2) (by linarith)).const_mul _)).add
      ((hasDerivAt_L_affine 1 (-1) (by linarith)).const_mul _)).add
      ((hasDerivAt_L_affine 1 (-(1 / 4)) (by linarith)).const_mul _) |>.sub
      ((hasDerivAt_L_affine 1 (-(1 / 2)) (by linarith)).const_mul _)
  · rintro x ⟨h0, h1⟩
    exact ((((((hasDerivAt_log_affine 0 1 (by linarith)).add_const 1).const_mul _).const_mul _).sub
      ((((hasDerivAt_log_affine 1 (-2) (by linarith)).add_const 1).const_mul _).const_mul _)).add
      ((((hasDerivAt_log_affine 1 (-1) (by linarith)).add_const 1).const_mul _).const_mul _)).add
      ((((hasDerivAt_log_affine 1 (-(1 / 4)) (by linarith)).add_const 1).const_mul _).const_mul _)
      |>.sub
      ((((hasDerivAt_log_affine 1 (-(1 / 2)) (by linarith)).add_const 1).const_mul _).const_mul _)
  · rintro x ⟨h0, h1⟩
    have p1 : 0 < 1 - 2 * x := by linarith
    have p2 : 0 < 1 - x := by linarith
    have p3 : 0 < 1 - x / 4 := by linarith
    have p4 : 0 < 1 - x / 2 := by linarith
    have a1 : -2 / x - 8 / (1 - 2 * x) + 12 / (1 - x) ≤ 0 := by
      have : -2 / x - 8 / (1 - 2 * x) + 12 / (1 - x) =
          (-2 + 10 * x - 20 * x ^ 2) / (x * (1 - 2 * x) * (1 - x)) := by field_simp; ring
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - 1 / 4)]) (by positivity)
    have a2 : (1 / 2) / (1 - x / 4) - 1 / (1 - x / 2) ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ p3 p4]; linarith
    have e : -2 * (1 * (1 / (0 + 1 * x))) - 2 * (-2 * (-2 / (1 + -2 * x)))
        + 12 * (-1 * (-1 / (1 + -1 * x))) + 8 * (-(1 / 4) * (-(1 / 4) / (1 + -(1 / 4) * x)))
        - 4 * (-(1 / 2) * (-(1 / 2) / (1 + -(1 / 2) * x))) =
        (-2 / x - 8 / (1 - 2 * x) + 12 / (1 - x)) + ((1 / 2) / (1 - x / 4) - 1 / (1 - x / 2)) := by
      rw [show 0 + 1 * x = x by ring, show 1 + -2 * x = 1 - 2 * x by ring,
        show 1 + -1 * x = 1 - x by ring, show 1 + -(1 / 4) * x = 1 - x / 4 by ring,
        show 1 + -(1 / 2) * x = 1 - x / 2 by ring]
      ring
    simp only [e]; linarith

theorem g₂_tangent {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    g₂ u ≤ g₂ c + (-10 * (1 * (log (0 + 1 * c) + 1)) - 30 * (-2 * (log (1 + -2 * c) + 1))
      + 60 * (-1 * (log (1 + -1 * c) + 1))) * (u - c) := by
  refine tangent_bound (f := g₂) (f' := fun c => -10 * (1 * (log (0 + 1 * c) + 1))
      - 30 * (-2 * (log (1 + -2 * c) + 1)) + 60 * (-1 * (log (1 + -1 * c) + 1)))
      (f'' := fun c => -10 * (1 * (1 / (0 + 1 * c))) - 30 * (-2 * (-2 / (1 + -2 * c)))
      + 60 * (-1 * (-1 / (1 + -1 * c)))) hc ?_ ?_ ?_ ?_ hu
  · unfold g₂; have := continuous_L; fun_prop
  · rintro x ⟨h0, h1⟩
    exact ((((hasDerivAt_L_affine 0 1 (by linarith)).const_mul _).sub
      ((hasDerivAt_L_affine 1 (-2) (by linarith)).const_mul _)).add
      ((hasDerivAt_L_affine 1 (-1) (by linarith)).const_mul _))
  · rintro x ⟨h0, h1⟩
    exact ((((((hasDerivAt_log_affine 0 1 (by linarith)).add_const 1).const_mul _).const_mul _).sub
      ((((hasDerivAt_log_affine 1 (-2) (by linarith)).add_const 1).const_mul _).const_mul _)).add
      ((((hasDerivAt_log_affine 1 (-1) (by linarith)).add_const 1).const_mul _).const_mul _))
  · rintro x ⟨h0, h1⟩
    have p1 : 0 < 1 - 2 * x := by linarith
    have p2 : 0 < 1 - x := by linarith
    have a1 : 0 < 10 / x := by positivity
    have a2 : 60 / (1 - x) ≤ 120 / (1 - 2 * x) := by
      rw [div_le_div_iff₀ p2 p1]; linarith
    have e : -10 * (1 * (1 / (0 + 1 * x))) - 30 * (-2 * (-2 / (1 + -2 * x)))
        + 60 * (-1 * (-1 / (1 + -1 * x))) = -(10 / x) - 120 / (1 - 2 * x) + 60 / (1 - x) := by
      rw [show 0 + 1 * x = x by ring, show 1 + -2 * x = 1 - 2 * x by ring,
        show 1 + -1 * x = 1 - x by ring]
      ring
    simp only [e]; linarith

/-- Gibbs' inequality for one term. -/
theorem neg_L_le {w c : ℝ} (hw : 0 ≤ w) (hc : 0 < c) : -L w ≤ -(w * log c) + (c - w) := by
  rcases hw.eq_or_lt with h | h
  · subst h; simp; exact hc.le
  · have := log_le_sub_one_of_pos (div_pos hc h)
    rw [log_div hc.ne' h.ne'] at this
    have h2 := mul_le_mul_of_nonneg_left this hw
    have : w * (c / w - 1) = c - w := by field_simp
    unfold L; nlinarith

theorem cert_z : log 2 + 2 * log (66374 / 100000) + 5 * log (58088 / 100000)
    + log (183187 / 200000) ≤ log (16813 / 100000) + 6 * log (83187 / 100000)
    + log (383187 / 400000) := by
  have key : ∀ a b c d e f g : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f → 0 < g →
      a * b ^ 2 * c ^ 5 * d ≤ e * f ^ 6 * g →
      log a + 2 * log b + 5 * log c + log d ≤ log e + 6 * log f + log g := by
    intro a b c d e f g ha hb hc hd he hf hg h
    have := log_le_log (by positivity) h
    rwa [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at this
  apply key <;> norm_num

theorem cert_u : log 5 + 6 * log (49802 / 100000) + log (58088 / 100000)
    ≤ log (25099 / 100000) + 6 * log (74901 / 100000) := by
  have key : ∀ a b c d e : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e →
      a * b ^ 6 * c ≤ d * e ^ 6 → log a + 6 * log b + log c ≤ log d + 6 * log e := by
    intro a b c d e ha hb hc hd he h
    have := log_le_log (by positivity) h
    rwa [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow] at this
  apply key <;> norm_num

theorem cert_value : 12 * log (83187 / 100000) + 8 * log (383187 / 400000)
    + 60 * log (74901 / 100000) ≤ log (9993 / 10000) + 11 * log 2 + 2 * log (66374 / 100000)
    + 4 * log (183187 / 200000) + 30 * log (49802 / 100000) + 10 * log (58088 / 100000) := by
  have key : ∀ a b c d e f g h i : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f → 0 < g →
      0 < h → 0 < i →
      a ^ 12 * b ^ 8 * c ^ 60 ≤ d * e ^ 11 * f ^ 2 * g ^ 4 * h ^ 30 * i ^ 10 →
      12 * log a + 8 * log b + 60 * log c ≤
        log d + 11 * log e + 2 * log f + 4 * log g + 30 * log h + 10 * log i := by
    intro a b c d e f g h i ha hb hc hd he hf hg hh hi H
    have := log_le_log (by positivity) H
    rwa [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow, log_pow,
      log_pow, log_pow, log_pow] at this
  apply key <;> norm_num

theorem G_le {z u : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    F z z u u ≤ log (9993 / 10000) := by
  have t1 := g₁_tangent (z := z) ⟨hz, hz'⟩ (c := 16813 / 100000) ⟨by norm_num, by norm_num⟩
  have t2 := g₂_tangent (u := u) ⟨hu, hu'⟩ (c := 25099 / 100000) ⟨by norm_num, by norm_num⟩
  have t3 := neg_L_le (w := 1 - z - u) (c := 58088 / 100000) (by linarith) (by norm_num)
  have e : F z z u u = g₁ z + g₂ u + 10 * (-L (1 - z - u)) + 2 * z * log 4 + (1 - 2 * z) * log 2
      + 10 * u * log 5 - 6 * log 4 := by
    unfold F g₁ g₂
    rw [show 0 + 1 * z = z by ring, show 1 + -2 * z = 1 - z - z by ring,
      show 1 + -1 * z = 1 - z by ring, show 1 + -(1 / 4) * z = 1 - z / 4 by ring,
      show 1 + -(1 / 2) * z = 1 - (z + z) / 4 by ring, show 0 + 1 * u = u by ring,
      show 1 + -2 * u = 1 - u - u by ring, show 1 + -1 * u = 1 - u by ring,
      show 1 - u - z = 1 - z - u by ring]
    ring
  have l4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have c1 := cert_z
  have c2 := cert_u
  have c3 := cert_value
  unfold g₁ L at t1
  unfold g₂ L at t2
  unfold L at t3
  norm_num at t1 t2 t3
  norm_num at c1 c2 c3
  rw [e, l4]
  unfold g₁ g₂ L
  norm_num
  have m1 := mul_nonneg hz (sub_nonneg.2 c1)
  have m2 := mul_nonneg hu (sub_nonneg.2 c2)
  linarith

/-- **The exponent is negative on the balanced domain.** -/
theorem F_le {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : x + y ≤ 1) (h2 : p + q ≤ 1) (h3 : x + q ≤ 1) (h4 : p + y ≤ 1)
    (h : x - y + 5 * (p - q) = 0) : F x y p q ≤ log (9993 / 10000) :=
  (F_le_symm hx hy hp hq h1 h2 h3 h4 h).trans
    (G_le (by linarith) (by linarith) (by linarith) (by linarith))

end IndepGray
