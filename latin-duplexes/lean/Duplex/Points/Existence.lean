module

public import Duplex.Points.Split

@[expose] public section

/-!
# A stationary point near every point of large value

The modulus of the cubic form is maximized on a closed ball. The decrease `rigid` puts the maximum inside the ball, after a
change of phases. A small rotation of one block then gives the stationary equations.
-/

namespace Duplex.Points
open Finset Function Duplex.Signs Duplex.Gains Duplex.Words
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d lam : ℝ} {u : Vect m}

lemma size_add_orth {x y : Fin m → ℂ} (h : ∑ a, conj (x a) * y a = 0) :
    size (fun a => x a + y a) ^ 2 = size x ^ 2 + size y ^ 2 := by
  rw [size_sq, size_sq, size_sq, ← add_div, ← sum_add_distrib]
  congr 1
  have e : ∀ a, ‖x a + y a‖ ^ 2 = ‖x a‖ ^ 2 + ‖y a‖ ^ 2 + 2 * (conj (x a) * y a).re := by
    intro a
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    congr 2
    rw [← Complex.conj_re, map_mul, Complex.conj_conj]
  simp only [e]
  rw [sum_add_distrib, ← mul_sum, ← Complex.re_sum, h]; simp

lemma conj_phase_mul (z : ℂ) : conj (phase z) * z = (‖z‖ : ℂ) := by
  linear_combination (-(conj (phase z))) * phase_mul z + (‖z‖ : ℂ) * phase_conj z

lemma cubic_line (μ : Triple m → ℝ) (u : Vect m) (i : Fin 3) (s t : ℂ) (x y : Fin m → ℂ) :
    cubic μ (update u i fun a => s * x a + t * y a) = s * cubic μ (update u i x) + t * cubic μ (update u i y) := by
  simp only [cubic_update, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

/-- A rotation of one block in an orthogonal direction. -/
theorem rotation (hm : 0 < m) (hu : Unit u) {s M : ℝ} (hs : 0 < s)
    (hM : ∀ x, Unit x → gapSq 1 x u ≤ 4 * s ^ 2 → ‖cubic μ x‖ ≤ M) (i : Fin 3) {h : Fin m → ℂ} (h1 : size h = 1)
    (ho : ∑ a, conj (u i a) * h a = 0) :
    (1 - s ^ 2) * ‖cubic μ u‖ + 2 * s * ‖cubic μ (update u i h)‖ ≤ (1 + s ^ 2) * M := by
  have hu' := (unit_iff hm u).mp hu
  set A := cubic μ u
  set H := cubic μ (update u i h)
  have q : 0 < 1 + s ^ 2 := by positivity
  set c : ℝ := (1 - s ^ 2) / (1 + s ^ 2) with hc
  set r : ℝ := 2 * s / (1 + s ^ 2) with hr
  have cr : c ^ 2 + r ^ 2 = 1 := by rw [hc, hr]; field_simp; ring
  set ψ : ℂ := phase A * conj (phase H) with hψ
  have nψ : ‖ψ‖ = 1 := by rw [hψ, norm_mul, Complex.norm_conj, norm_phase, norm_phase, one_mul]
  have orth : ∀ s t : ℂ, ∑ a, conj (s * u i a) * (t * h a) = 0 := fun s t => by
    have : ∑ a, conj (s * u i a) * (t * h a) = conj s * t * ∑ a, conj (u i a) * h a := by
      rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [map_mul]; ring
    rw [this, ho, mul_zero]
  set x : Vect m := update u i fun a => (c : ℂ) * u i a + (r * ψ) * h a with hx
  have nr : ‖(r : ℂ) * ψ‖ ^ 2 = r ^ 2 := by rw [norm_mul, nψ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have ux : Unit x := by
    rw [unit_iff hm]
    intro j
    by_cases hj : j = i
    · subst hj
      have h2 := size_add_orth (orth c (r * ψ))
      rw [size_smul, size_smul, hu' j, h1, mul_one, mul_one, nr, Complex.norm_real, Real.norm_eq_abs, sq_abs, cr] at h2
      rw [hx, update_self]
      nlinarith [size_nonneg fun a => (c : ℂ) * u j a + (r * ψ) * h a]
    · rw [hx, update_of_ne hj, hu' j]
  have gx : gapSq 1 x u ≤ 4 * s ^ 2 := by
    rw [gapSq_eq, sum_eq_single i]
    · have e : (fun a => x i a - (1 : Fin 3 → ℂ) i * u i a) = fun a => ((c - 1 : ℝ) : ℂ) * u i a + (r * ψ) * h a := by
        funext a; rw [hx, update_self]; push_cast; simp; ring
      rw [e, size_add_orth (orth _ _), size_smul, size_smul, hu' i, h1, mul_one, mul_one, nr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have e2 : (c - 1) ^ 2 + r ^ 2 = 4 * s ^ 2 / (1 + s ^ 2) := by
        have : (c - 1) ^ 2 + r ^ 2 = 2 - 2 * c := by linear_combination cr
        rw [this, hc]; field_simp; ring
      rw [e2, div_le_iff₀ q]; nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
    · intro j _ hj
      have : (fun a => x j a - (1 : Fin 3 → ℂ) j * u j a) = fun _ => 0 := by funext a; rw [hx, update_of_ne hj]; simp
      rw [this]; simp [size]
    · simp
  have v1 := hM x ux gx
  have v2 : cubic μ x = phase A * ((c * ‖A‖ + r * ‖H‖ : ℝ) : ℂ) := by
    rw [hx, cubic_line, update_eq_self]
    change (c : ℂ) * A + r * ψ * H = _
    have e1 := phase_mul A
    have e2 := conj_phase_mul H
    push_cast
    rw [hψ]
    linear_combination (-(c : ℂ)) * e1 + (r * phase A) * e2
  rw [v2, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs] at v1
  have v3 := (le_abs_self _).trans v1
  have v4 := mul_le_mul_of_nonneg_left v3 q.le
  refine le_of_eq_of_le ?_ v4
  rw [hc, hr]; field_simp

lemma flat1_of_unit (hm : 0 < m) {ε : ℝ}
    (hf : ∀ i (h : Fin m → ℂ), size h = 1 → ∑ a, conj (u i a) * h a = 0 → ‖cubic μ (update u i h)‖ ≤ ε) : Flat1 μ u ε := by
  intro i h ho
  by_cases h0 : size h = 0
  · have h1 := (size_zero_iff hm h).mp h0
    have h2 : h = fun a => (0 : ℂ) * u i a + 0 * u i a := by funext a; rw [h1 a]; ring
    rw [h2, cubic_line, ← h2, h0]; simp
  · have hp : 0 < size h := (size_nonneg h).lt_of_ne' h0
    have hpc : (size h : ℂ) ≠ 0 := by exact_mod_cast h0
    set k : Fin m → ℂ := fun a => ((size h)⁻¹ : ℝ) * h a with hk
    have h1 := hf i k (by rw [hk, size_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ h0]) (by
      have : ∑ a, conj (u i a) * k a = ((size h)⁻¹ : ℝ) * ∑ a, conj (u i a) * h a := by
        rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [hk]; ring
      rw [this, ho, mul_zero])
    have h2 : h = fun a => (size h : ℂ) * k a + 0 * k a := by
      funext a; rw [hk]; push_cast; field_simp; ring
    have h3 : cubic μ (update u i h) = size h * cubic μ (update u i k) := by
      conv_lhs => rw [h2]
      rw [cubic_line]; ring
    rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hp.le

/-- The linear terms at a point of value close to one. -/
theorem linear_le (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hu : High g μ u lam) (hl : 0 ≤ lam) {s : ℝ} (hs : 0 < s)
    (h1 : 1 - lam ≤ s ^ 2) (h2 : 24 / g * s ^ 2 ≤ (g / 50) ^ 2) : Flat1 μ u (3 / 2 * s) := by
  refine flat1_of_unit hm fun i k hk ho => ?_
  have hM : ∀ x, Unit x → gapSq 1 x u ≤ 4 * s ^ 2 → ‖cubic μ x‖ ≤ 1 := by
    intro x hx hxu
    have hd : deficit x ≤ (g / 50) ^ 2 := by
      have a1 := deficit_near hm hu.unit hx
      have a2 := hu.deficit_le hm h hg hg1
      have a3 : 4 / g * (1 - lam) ≤ 4 / g * s ^ 2 := by gcongr
      have a4 : 8 * s ^ 2 ≤ 8 / g * s ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
        rw [le_div_iff₀ hg]; linarith
      have a5 : 8 / g * s ^ 2 + 4 * (4 / g * s ^ 2) = 24 / g * s ^ 2 := by ring
      linarith
    have b1 := (norm_cubic_le h x).trans (fine_bound hm h hg hg1 hx hd)
    have b2 : 0 ≤ deficit x := by rw [deficit_sizes hm hx]; positivity
    have := mul_nonneg (by linarith : 0 ≤ g / 4) b2
    linarith
  have r := rotation hm hu.unit hs hM i hk ho
  rw [hu.value, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl] at r
  have t0 := mul_nonneg (sq_nonneg s) (hu.tau_nonneg hm h hg hg1)
  have : s * (2 * ‖cubic μ (update u i k)‖) ≤ s * (3 * s) := by nlinarith
  have := le_of_mul_le_mul_left this hs
  linarith

/-- A local maximum of the modulus has no linear terms. -/
theorem flat_of_max (hm : 0 < m) (hu : Unit u) {r : ℝ} (hr : 0 < r)
    (hM : ∀ x, Unit x → gapSq 1 x u ≤ r ^ 2 → ‖cubic μ x‖ ≤ ‖cubic μ u‖) : Flat1 μ u 0 := by
  refine flat1_of_unit hm fun i k hk ho => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set A := ‖cubic μ u‖
  have A0 : 0 ≤ A := norm_nonneg _
  set s := min (r / 2) (ε / (A + 1)) with hs
  have s0 : 0 < s := lt_min (by positivity) (by positivity)
  have s1 : s ≤ r / 2 := min_le_left _ _
  have s2 : s * (A + 1) ≤ ε := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have := rotation hm hu s0 (fun x hx hxu => hM x hx (hxu.trans (by nlinarith))) i hk ho
  have h1 : s * (2 * ‖cubic μ (update u i k)‖) ≤ s * (2 * s * A) := by nlinarith
  have h2 := le_of_mul_le_mul_left h1 s0
  nlinarith

/-- The stationary equations. -/
theorem stationary_of_flat (hm : 0 < m) (hu : Unit u) (hl : 0 < lam) (hv : cubic μ u = (lam : ℂ)) (hf : Flat1 μ u 0) :
    Duplex.Stationary μ u lam := by
  refine ⟨hu, hl, fun i a => ?_⟩
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set k : Fin m → ℂ := fun b => (1 : ℂ) * (if b = a then 1 else 0) + (-(conj (u i a) / m)) * u i b with hk
  have huu : ∑ b, conj (u i b) * u i b = m := by
    simp only [Complex.conj_mul']; exact_mod_cast hu i
  have ho : ∑ b, conj (u i b) * k b = 0 := by
    have : ∑ b, conj (u i b) * k b = ∑ b, conj (u i b) * (if b = a then 1 else 0) - conj (u i a) / m * ∑ b, conj (u i b) * u i b := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun b _ => by rw [hk]; ring
    rw [this, huu, div_mul_cancel₀ _ hm']; simp
  have h1 := hf i k ho
  rw [zero_mul, norm_le_zero_iff, hk, cubic_line, update_eq_self, hv, one_mul] at h1
  have h2 : ∑ e : Triple m with e i = a, (μ e : ℂ) * ∏ j ∈ univ.erase i, u j (e j) =
      cubic μ (update u i fun b => if b = a then 1 else 0) := by
    rw [cubic_update, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    rw [prod_others i fun j => u j (e j)]
    split_ifs <;> simp
  rw [h2]
  have h3 : cubic μ (update u i fun b => if b = a then 1 else 0) = conj (u i a) / m * lam := by linear_combination h1
  rw [h3]; field_simp

/-- The closed ball is compact. -/
lemma compact_ball (u : Vect m) (r : ℝ) : IsCompact {x : Vect m | Unit x ∧ gapSq 1 x u ≤ r} := by
  refine (isCompact_closedBall (0 : Vect m) √m).of_isClosed_subset ?_ ?_
  · have hc : Continuous fun x : Vect m => gapSq 1 x u := by unfold gapSq; fun_prop
    change IsClosed ({x : Vect m | Unit x} ∩ {x | gapSq 1 x u ≤ r})
    refine IsClosed.inter ?_ (isClosed_le hc continuous_const)
    simp only [Duplex.Unit, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro a
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hx.1 i]
    exact single_le_sum (f := fun a => ‖x i a‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)

/-- **A stationary point near every point of value close to one.** -/
theorem exists_stationary (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 1 ≤ d) (hu : High g μ u lam) (hl : 0 < lam)
    (ht : Tight g d lam) {s : ℝ} (hs : 0 < s) (h1 : 1 - lam ≤ s ^ 2) (h2 : s ≤ g ^ 2 / 10000) :
    ∃ v L, Duplex.Stationary μ v L ∧ lam ≤ L ∧ deficit v ≤ (g / 50) ^ 2 ∧ ∃ z, Phases z ∧ gapSq z u v ≤ 648 / g ^ 2 * s ^ 2 := by
  have s1 : s ≤ 1 / 10000 := h2.trans (by nlinarith)
  have gs : 24 / g * s ^ 2 ≤ (g / 50) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hg]
    have : s ^ 2 ≤ g ^ 2 / 10000 * (1 / 10000) := by rw [sq]; exact mul_le_mul h2 s1 hs.le (by positivity)
    have : s ^ 2 ≤ (g ^ 2 / 10000) ^ 2 := by gcongr
    have : g ^ 4 ≤ g ^ 3 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
    nlinarith
  have hf := linear_le hm h hg hg1 hu hl.le hs h1 gs
  have hcont : Continuous fun x : Vect m => ‖cubic μ x‖ := by unfold cubic; fun_prop
  have self : gapSq 1 u u = 0 := by simp [gapSq]
  obtain ⟨x, hx, hmax⟩ := (compact_ball u ((g / 100) ^ 2)).exists_isMaxOn ⟨u, hu.unit, by rw [self]; positivity⟩ hcont.continuousOn
  have hmax' : ∀ y, Unit y → gapSq 1 y u ≤ (g / 100) ^ 2 → ‖cubic μ y‖ ≤ ‖cubic μ x‖ := fun y h1 h2 => hmax ⟨h1, h2⟩
  obtain ⟨z, D, hz, hD, hzD, hval⟩ := rigid hm h hg hg1 hd hu hl.le ht (by positivity) hf hx.1 phases_one
    (hx.2.trans (by nlinarith))
  have hux := hmax' u hu.unit (by rw [self]; positivity)
  rw [hu.value, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl] at hux
  have hD1 : D ≤ 18 * s / g := by
    rw [le_div_iff₀ hg]
    rcases hD.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have : D * (D * g) ≤ D * (18 * s) := by nlinarith
      exact le_of_mul_le_mul_left this h0
  have hρ : 2 * D ^ 2 ≤ 648 / g ^ 2 * s ^ 2 := by
    have : D ^ 2 ≤ (18 * s / g) ^ 2 := by gcongr
    have e : 2 * (18 * s / g) ^ 2 = 648 / g ^ 2 * s ^ 2 := by ring
    linarith
  have hρ2 : 648 / g ^ 2 * s ^ 2 ≤ (g / 100) ^ 2 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : s ^ 2 ≤ (g ^ 2 / 10000) ^ 2 := by gcongr
    nlinarith [pow_pos hg 4]
  -- the maximum without its phases
  set y : Vect m := fun i a => conj (z i) * x i a with hy
  have uy : Unit y := unit_rotate (phases_conj hz) hx.1
  have gy : gapSq 1 y u ≤ 648 / g ^ 2 * s ^ 2 := by
    rw [hy, gapSq_left (phases_conj hz)]
    simp only [Complex.conj_conj, Pi.one_apply, mul_one]
    exact hzD.trans hρ
  have vy : ‖cubic μ y‖ = ‖cubic μ x‖ := norm_rotate (phases_conj hz) x
  have fy : Flat1 μ y 0 := by
    refine flat_of_max hm uy (r := g / 200) (by positivity) fun x' hx' hn => ?_
    rw [vy]
    refine hmax' x' hx' ?_
    have := gapSq_triangle x' y u
    nlinarith
  have dy : deficit y ≤ (g / 50) ^ 2 := by
    have a1 := deficit_near hm hu.unit uy
    have a2 := hu.deficit_le hm h hg hg1
    have a3 : 4 / g * (1 - lam) ≤ 4 / g * s ^ 2 := by gcongr
    have a4 : 4 * (4 / g * s ^ 2) = 2 / 3 * (24 / g * s ^ 2) := by ring
    nlinarith
  -- a positive value
  set L := ‖cubic μ y‖ with hL
  have L0 : lam ≤ L := by rw [vy]; exact hux
  set y' : Fin 3 → ℂ := fun i => if i = 0 then conj (phase (cubic μ y)) else 1 with hy'
  have py : Phases y' := fun i => by
    simp only [hy']; split_ifs
    · rw [Complex.norm_conj, norm_phase]
    · simp
  have pr : ∏ i, y' i = conj (phase (cubic μ y)) := by simp [hy']
  have val : cubic μ (fun i a => y' i * y i a) = (L : ℂ) := by
    rw [cubic_rotate, pr, conj_phase_mul]
  refine ⟨fun i a => y' i * y i a, L, ?_, L0, ?_, ?_⟩
  · refine stationary_of_flat hm (unit_rotate py uy) (hl.trans_le L0) val fun i k ho => ?_
    have e1 : update (fun i a => y' i * y i a) i k = fun j a => y' j * update y i (fun a => conj (y' i) * k a) j a := by
      funext j a
      by_cases hj : j = i
      · subst hj; rw [update_self, update_self, ← mul_assoc, unit_mul_conj (py j), one_mul]
      · rw [update_of_ne hj, update_of_ne hj]
    rw [e1, norm_rotate py]
    have := fy i (fun a => conj (y' i) * k a) (by
      rw [← ho]
      refine sum_congr rfl fun a _ => ?_
      rw [map_mul (starRingEnd ℂ) (y' i) (y i a)]; ring)
    simpa using this
  · have : deficit (fun i a => y' i * y i a) = deficit y := by
      simp only [deficit, norm_mul, py _, one_mul]
    rw [this]; exact dy
  · refine ⟨fun i => conj (y' i), phases_conj py, ?_⟩
    rw [gapSq_right]
    have : (fun i => conj (y' i) * y' i) = 1 := by funext i; rw [mul_comm, unit_mul_conj (py i)]; rfl
    have one : (fun i => conj ((1 : Fin 3 → ℂ) i)) = 1 := by funext i; simp
    rw [this, gapSq_swap phases_one, one]
    exact gy

end

end Duplex.Points
