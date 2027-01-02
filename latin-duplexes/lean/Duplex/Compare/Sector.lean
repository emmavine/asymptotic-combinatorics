module

public import Duplex.Compare.Limit

@[expose] public section

/-!
# The value of a sector

At a stationary point which counts, the sector is `lam ^ m` times `exp (-energy / 2)` times the sum of the common factor, up to a small
relative error. The cut of the sums depends on the error only, before the closeness of the amplitudes and the order.
-/

namespace Duplex.Compare
open Finset NearTransversals Duplex.Words Duplex.Gains Duplex.Pairs Duplex.Scales Duplex.Points
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {u : Point m} {g C E κ η δ lam d : ℝ}

/-- A dominated sum whose terms are small on a finite set. -/
lemma dominated_sum {ι : Type} {b : ι → ℝ} (hb : Summable b) {ε : ℝ} (hε : 0 < ε) : ∃ s : Finset ι, ∀ (F : ι → ℂ) (S : ℂ), HasSum F S →
    (∀ z, ‖F z‖ ≤ b z) → (∀ z ∈ s, ‖F z‖ ≤ ε / (2 * (#s + 1))) → ‖S‖ ≤ ε := by
  obtain ⟨s, hs⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero b)).2 (ε / 2) (by positivity)).exists
  refine ⟨s, fun F S hS h1 h2 => ?_⟩
  have sF : Summable fun z => ‖F z‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 hb
  rw [← hS.tsum_eq]
  refine (norm_tsum_le_tsum_norm sF).trans ?_
  rw [← sF.sum_add_tsum_compl (s := s)]
  have a1 : ∑ z ∈ s, ‖F z‖ ≤ ε / 2 := by
    refine (sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [(Nat.cast_nonneg #s : (0 : ℝ) ≤ #s)]
  have a2 : ∑' z : ↑((s : Set ι)ᶜ), ‖F z‖ ≤ ∑' z : {z // z ∉ s}, b z :=
    Summable.tsum_le_tsum (fun z => h1 z) (sF.subtype _) (hb.subtype _)
  linarith

/-- The limit of the term. -/
def target (μ : Triple m → ℝ) (z : ℕ × ℕ) : ℂ := weight (Duplex.energy μ) z.1 * PowerSeries.coeff z.2 (factor (base μ))

/-- The sum of the common factor. -/
def common (μ : Triple m → ℝ) : ℂ := ∑' h, PowerSeries.coeff h (factor (base μ))

lemma weight_sum (σ : ℝ) : HasSum (weight σ) (Real.exp (-σ / 2)) := by
  have h1 : HasSum (fun k => weight σ (2 * k)) (Real.exp (-σ / 2)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-σ / 2)
    rw [← Real.exp_eq_exp_ℝ] at this
    convert this using 2 with k
    rw [weight, if_pos (even_two_mul k), Nat.mul_div_cancel_left k two_pos]
  have h2 : HasSum (fun k => weight σ (2 * k + 1)) 0 := by
    convert hasSum_zero using 2 with k
    rw [weight, if_neg]; simp
  simpa using h1.even_add_odd h2

lemma weight_le {σ A : ℝ} (h0 : 0 ≤ σ) (h2 : σ ≤ 2) (hA : 1 ≤ A) (j : ℕ) : |weight σ j| ≤ series A j ∧ |weight σ j| ≤ 1 := by
  rw [weight]
  split_ifs with h
  swap
  · rw [abs_zero]; exact ⟨series_nonneg (by linarith) j, zero_le_one⟩
  obtain ⟨l, rfl⟩ := h
  have e : (l + l) / 2 = l := by omega
  rw [e, abs_div, abs_pow, Nat.abs_cast, neg_div, abs_neg, abs_of_nonneg (by linarith : 0 ≤ σ / 2)]
  have p1 : (σ / 2) ^ l ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have f1 : (1 : ℝ) ≤ l.factorial := by exact_mod_cast l.factorial_pos
  have f0 : (0 : ℝ) < l.factorial := by linarith
  constructor
  · rw [series, e]
    have h1 := single_le_sum (f := fun i => 1 ^ i / (i.factorial : ℝ) * (1 / (2 * A)) ^ (l + l - 2 * i)) (fun i _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_self l))
    have e2 : l + l - 2 * l = 0 := by omega
    simp only [e2, one_pow, pow_zero, mul_one] at h1
    calc (σ / 2) ^ l / l.factorial ≤ 1 / l.factorial := by gcongr
      _ = 1 * (1 / l.factorial) := by ring
      _ ≤ _ := by
        have S0 : 0 ≤ ∑ x ∈ range (l + 1), 1 / (x.factorial : ℝ) * (1 / (2 * A)) ^ (l + l - 2 * x) := sum_nonneg fun i _ => by positivity
        simp only [one_pow]
        exact mul_le_mul (one_le_pow₀ hA) h1 (by positivity) (by positivity)
  · rw [div_le_one f0]; linarith

lemma base_coeff (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff n (factor (base μ))‖ ≤ factorCost (8 / 5) (1 - g) (ray (1 - g)) * ((ray (1 - g))⁻¹) ^ n := by
  have t0 : 0 ≤ 1 - g := by linarith
  have t1 : 1 - g < 1 := by linarith
  have r1 := one_lt_ray t0 t1
  have rt := ray_mul t0 t1
  have b := factor_bound (base_small h hg1) (base_symm μ) (base_trace μ) t0 (by linarith) rt (n + 1)
  have h1 := (single_le_sum (fun q _ => mul_nonneg (norm_nonneg (PowerSeries.coeff q (factor (base μ)))) (pow_nonneg (by linarith : 0 ≤ ray (1 - g)) q))
    (mem_range.mpr (Nat.lt_succ_self n))).trans b
  have rp : 0 < ray (1 - g) ^ n := pow_pos (by linarith) n
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ rp]
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have i : 0 ≤ (1 - ray (1 - g) * (1 - g))⁻¹ := inv_nonneg.2 (by linarith)
  have := base_energy hm h
  gcongr

lemma product_sum {a c : ℕ → ℂ} {s t : ℂ} (ha : HasSum a s) (hc : HasSum c t) (na : Summable fun j => ‖a j‖) (nc : Summable fun j => ‖c j‖) :
    HasSum (fun z : ℕ × ℕ => a z.1 * c z.2) (s * t) := ha.mul hc (summable_mul_of_summable_norm na nc)

lemma target_sum (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) :
    HasSum (target μ) ((Real.exp (-Duplex.energy μ / 2) : ℝ) * common μ) := by
  have s1 := (factor_lower (base_small h hg1) (base_symm μ) (base_trace μ) (by linarith) (by linarith)).1
  have w := weight_sum (Duplex.energy μ)
  have w' : HasSum (fun j => (weight (Duplex.energy μ) j : ℂ)) (Real.exp (-Duplex.energy μ / 2) : ℝ) := Complex.hasSum_ofReal.mpr w
  have wn : Summable fun j => ‖(weight (Duplex.energy μ) j : ℂ)‖ := by
    have := w.summable.abs
    simpa only [Complex.norm_real, Real.norm_eq_abs] using this
  exact product_sum w' s1.of_norm.hasSum wn s1

/-- The ratio of a falling factorial and a power, with the powers of the value. -/
lemma ratio_near {q : ℕ} {x : ℝ} (hm : 0 < m) (hq : q ≤ m) (hx : 1 - lam ≤ x) (x0 : 0 ≤ x) (hl : 0 < lam) (hl1 : lam ≤ 1) (hxm : 1 / (m : ℝ) ≤ x)
    (hxq : 2 * ((q : ℝ) + 1) ^ 2 * x ≤ 1) : |(m.descFactorial q : ℝ) / m ^ q * (lam⁻¹) ^ q - 1| ≤ 2 * (q + 1) ^ 2 * x := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  set a := (m.descFactorial q : ℝ) / m ^ q with ha
  have a1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; exact_mod_cast Nat.descFactorial_le_pow m q
  have a2 : 1 - q ^ 2 * x ≤ a := by
    have h1 : (((m - q : ℕ) : ℝ)) ^ q ≤ m.descFactorial q := by
      have := Nat.pow_sub_le_descFactorial m q
      exact_mod_cast (Nat.pow_le_pow_left (by omega) q).trans this
    rw [Nat.cast_sub hq] at h1
    have h2 : (1 - (q : ℝ) / m) ^ q ≤ a := by
      rw [ha, le_div_iff₀ (by positivity), ← mul_pow]
      refine le_trans (le_of_eq ?_) h1
      congr 1; field_simp
    have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((q : ℝ) / m) by
      have : (q : ℝ) / m ≤ 1 := by rw [div_le_one m0]; exact_mod_cast hq
      linarith) q
    rw [← sub_eq_add_neg] at h3
    have h4 : (q : ℝ) / m ≤ q * x := by rw [div_eq_mul_one_div]; gcongr
    have h5 := mul_le_mul_of_nonneg_left h4 q0
    nlinarith
  have p1 : lam ^ q ≤ 1 := pow_le_one₀ hl.le hl1
  have p2 : 1 - q * x ≤ lam ^ q := by
    have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ lam - 1 by linarith) q
    rw [add_sub_cancel] at h3
    have := mul_le_mul_of_nonneg_left hx q0
    nlinarith
  have p0 : 0 < lam ^ q := pow_pos hl q
  have qx : q * x ≤ 1 / 2 := by nlinarith [mul_nonneg q0 x0, mul_nonneg (mul_nonneg q0 q0) x0]
  have a0 : 0 ≤ a := by positivity
  rw [inv_pow, ← div_eq_mul_inv, abs_le]
  have sq : 0 ≤ (q : ℝ) ^ 2 * x := by positivity
  have qx0 : 0 ≤ (q : ℝ) * x := by positivity
  constructor
  · have : a ≤ a / lam ^ q := by rw [le_div_iff₀ p0]; exact mul_le_of_le_one_right a0 p1
    nlinarith
  · have : a / lam ^ q ≤ 1 + 2 * (q * x) := by
      rw [div_le_iff₀ p0]
      refine a1.trans ?_
      have := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 1 + 2 * (q * x) by positivity)
      nlinarith
    nlinarith

lemma choose_product (m j h : ℕ) : (m.choose (j + h) * (j + h).choose j * h.factorial : ℂ) * j.factorial = m.descFactorial (j + h) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j h)
  rw [Nat.add_sub_cancel_left] at h1
  have h2 := Nat.descFactorial_eq_factorial_mul_choose m (j + h)
  have : m.choose (j + h) * (j + h).choose j * h.factorial * j.factorial = m.descFactorial (j + h) := by rw [h2, ← h1]; ring
  exact_mod_cast this

/-- **The limit of one term.** -/
theorem term_limit (hg : 0 < g) (hg1 : g ≤ 1) (hC : 0 ≤ C) (E : ℝ) (hη : 0 < η) (hκ : 600 * η ≤ κ) (hκ1 : κ ≤ 1) (z : ℕ × ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (d δ : ℝ) (μ : Triple m → ℝ) (u : Point m) (lam : ℝ), 1 ≤ d → d ≤ m ^ᵣ η → Regular g d μ →
      0 ≤ δ → δ ≤ δ₀ → Site g C E κ η δ μ u lam → ‖term μ u lam (cutoff κ m) z / (lam : ℂ) ^ m - target μ z‖ ≤ ε := by
  obtain ⟨j, h⟩ := z
  obtain ⟨δ₀, d0, m₁, hW⟩ := words_limit hg hg1 hC E hη hκ hκ1 j h (show 0 < ε / 4 by positivity)
  set c₀ := factorCost (8 / 5) (1 - g) (ray (1 - g)) * ((ray (1 - g))⁻¹) ^ h with hc₀
  have r1 := one_lt_ray (show 0 ≤ 1 - g by linarith) (by linarith)
  have c0 : 0 < c₀ := mul_pos (Real.exp_pos _) (pow_pos (inv_pos.mpr (by linarith)) h)
  set q := j + h with hq
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨m₂, hL⟩ := exists_large (η := 1 / 4) (by norm_num) (max (2 * (q + 1) ^ 2) (max (2 * (2 * (q + 1) ^ 2) * c₀ / ε) (3 * j + 2 * h)))
  refine ⟨δ₀, d0, max m₁ m₂, ?_⟩
  intro m hm d δ μ u lam hd hdm hr δ0 hδ s
  have hLm := hL m (le_of_max_le_right hm)
  have V := hW m (le_of_max_le_left hm) d δ μ u lam hd hdm hr δ0 hδ s
  have m0 : 0 < m := hLm.one
  have m1 : (0 : ℝ) < m := hLm.n_pos
  have lam0 : 0 < lam := s.stat.2.1
  have lam1 : lam ≤ 1 := s.stat.2.2.1
  set x := m ^ᵣ (-(1 / 2)) with hx
  have x0 : 0 < x := hLm.pos _
  have hK : 3 * j + 2 * h ≤ cutoff κ m := by
    have h1 : 3 * j + 2 * h ≤ m ^ᵣ (1 - κ / 2) := hLm.const_le ((le_max_right _ _).trans (le_max_right _ _)) (by linarith)
    exact Nat.le_floor (by push_cast; exact h1)
  have cm : cutoff κ m ≤ m := by
    have h1 : (cutoff κ m : ℝ) ≤ m := (Nat.floor_le (hLm.pos _).le).trans ((hLm.mono (by linarith : 1 - κ / 2 ≤ 1)).trans hLm.self.ge)
    exact_mod_cast h1
  have qm : q ≤ m := by omega
  have x1 : 2 * ((q : ℝ) + 1) ^ 2 * x ≤ 1 := by
    have := hLm.absorb (a := -(1 / 2)) (b := 0) (le_max_left (2 * ((q : ℝ) + 1) ^ 2) _) (by norm_num)
    rwa [Real.rpow_zero] at this
  have x2 : 2 * ((q : ℝ) + 1) ^ 2 * x * c₀ ≤ ε / 2 := by
    have := hLm.absorb (a := -(1 / 2)) (b := 0) ((le_max_left (2 * (2 * ((q : ℝ) + 1) ^ 2) * c₀ / ε) _).trans (le_max_right _ _)) (by norm_num)
    rw [Real.rpow_zero, div_mul_eq_mul_div, div_le_one hε] at this
    linarith
  have xm : 1 / (m : ℝ) ≤ x := by
    rw [one_div, ← Real.rpow_neg_one]; exact hLm.mono (by norm_num)
  have near := ratio_near m0 qm s.tau x0.le lam0 lam1 xm x1
  set γ := (m.descFactorial q : ℝ) / m ^ q * (lam⁻¹) ^ q with hγ
  have γ2 : |γ| ≤ 2 := by
    have := abs_add_le (γ - 1) 1
    rw [sub_add_cancel, abs_one] at this; linarith
  set v := (-1) ^ j * ((m : ℂ) ^ j / j.factorial) * (allPhases (scaled u) * wordSum μ u lam (cutoff κ m) j h) with hv
  have mc : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  have lc : (lam : ℂ) ≠ 0 := by exact_mod_cast lam0.ne'
  have jc : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have key : term μ u lam (cutoff κ m) (j, h) / (lam : ℂ) ^ m = (γ : ℂ) * v := by
    rw [term, if_pos hK]
    dsimp only
    have e1 : (lam : ℂ) ^ m = (lam : ℂ) ^ (m - q) * (lam : ℂ) ^ q := by rw [← pow_add, Nat.sub_add_cancel qm]
    have e2 : (m : ℂ) ^ q = (m : ℂ) ^ j * (m : ℂ) ^ h := by rw [hq, pow_add]
    have e3 := choose_product m j h
    rw [← hq] at e3
    rw [hγ, hv, e1]
    push_cast
    rw [← hq, ← e3, e2, inv_pow]
    field_simp
  have nt : ‖target μ (j, h)‖ ≤ c₀ := by
    rw [target, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have e0 : 0 ≤ Duplex.energy μ := by unfold Duplex.energy; positivity
    have e2 : Duplex.energy μ ≤ 2 := by have := Signs.energy_regular m0 hr; norm_num at this; linarith
    exact (mul_le_mul (weight_le e0 e2 le_rfl j).2 (base_coeff m0 hr hg hg1 h) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [key]
  have e : (γ : ℂ) * v - target μ (j, h) = (γ : ℂ) * (v - target μ (j, h)) + ((γ - 1 : ℝ) : ℂ) * target μ (j, h) := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul γ2 V (norm_nonneg _) (by norm_num)
  have h2 := mul_le_mul near nt (norm_nonneg _) (by positivity)
  change |γ| * ‖v - target μ (j, h)‖ ≤ _ at h1
  linarith

/-- **The value of a sector.** -/
theorem sector_limit (hg : 0 < g) (hg1 : g ≤ 1) (hC : 0 ≤ C) (E : ℝ) (hη : 0 < η) (hκ : 600 * η ≤ κ) (hκ1 : κ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (d δ : ℝ) (μ : Triple m → ℝ) (u : Point m) (lam : ℝ), 1 ≤ d → d ≤ m ^ᵣ η → Regular g d μ →
      0 ≤ δ → δ ≤ δ₀ → Site g C E κ η δ μ u lam →
        ‖pairing (partialForm (table μ) m) (sectorTotal (cutoff κ m) u) - (lam : ℂ) ^ m * ((Real.exp (-Duplex.energy μ / 2) : ℝ) * common μ)‖ ≤
          ε * lam ^ m := by
  have t0 : 0 ≤ 1 - g / 2 := by linarith
  have t1 : 1 - g / 2 < 1 := by linarith
  obtain ⟨A, y, A2, y0, y1, m₁, hB⟩ := term_bound (E := E) t0 t1 hC hη hκ hκ1
  have r1 := one_lt_ray (show 0 ≤ 1 - g by linarith) (by linarith)
  set c₁ := factorCost (8 / 5) (1 - g) (ray (1 - g)) with hc₁
  have c1 : 0 < c₁ := Real.exp_pos _
  set b : ℕ × ℕ → ℝ := fun z => 9 * A * (series A z.1 * y ^ z.2) + c₁ * (series A z.1 * ((ray (1 - g))⁻¹) ^ z.2) with hb
  have sA := series_summable (A := A) (by linarith)
  have sb : Summable b := by
    refine Summable.add (Summable.mul_left _ ?_) (Summable.mul_left _ ?_)
    · exact sA.mul_of_nonneg (summable_geometric_of_lt_one y0 y1) (series_nonneg (by linarith)) fun n => pow_nonneg y0 n
    · exact sA.mul_of_nonneg (summable_geometric_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ r1)) (series_nonneg (by linarith))
        fun n => pow_nonneg (inv_nonneg.2 (by linarith)) n
  obtain ⟨S, hS⟩ := dominated_sum sb hε
  choose δf hδf mf hmf using fun z => term_limit hg hg1 hC E hη hκ hκ1 z (show 0 < ε / (2 * (#S + 1)) by positivity)
  obtain ⟨δ₀, d0, hδ₀⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ z ∈ S, δ₀ ≤ δf z := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · exact ⟨S.inf' hne δf, (lt_inf'_iff hne).2 fun z _ => hδf z, fun z hz => inf'_le δf hz⟩
  obtain ⟨m₂, hL⟩ := exists_large hη 1
  refine ⟨δ₀, d0, max m₁ (max (S.sup mf) m₂), ?_⟩
  intro m hm d δ μ u lam hd hdm hr δ0 hδ s
  have hLm := hL m (le_trans (le_max_right _ _) (le_of_max_le_right hm))
  have m0 : 0 < m := hLm.one
  have lam0 : 0 < lam := s.stat.2.1
  have lp : 0 < lam ^ m := pow_pos lam0 m
  have lc : (lam : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast lam0.ne')
  have cm : cutoff κ m ≤ m := by
    have h1 : (cutoff κ m : ℝ) ≤ m := (Nat.floor_le (hLm.pos _).le).trans ((hLm.mono (by linarith : 1 - κ / 2 ≤ 1)).trans hLm.self.ge)
    exact_mod_cast h1
  have X1 : m ^ᵣ (-κ / 8) * ∑ v, drop (amps (scaled u)) v ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left s.drops (hLm.pos _).le).trans ?_
    rw [hLm.mul]; exact hLm.pow_le_one (by linarith)
  have dom := hB m (le_of_max_le_left hm) g d μ u lam hd hdm hr s.stat s.tau s.axis X1
  have sum1 := (term_tsum s.stat m0 cm).div_const ((lam : ℂ) ^ m)
  have sum2 := sum1.sub (target_sum m0 hr hg hg1)
  have e0 : 0 ≤ Duplex.energy μ := by unfold Duplex.energy; positivity
  have e2 : Duplex.energy μ ≤ 2 := by have := Signs.energy_regular m0 hr; norm_num at this; linarith
  have fin := hS _ _ sum2 (fun z => by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos lam0, div_le_iff₀ lp]
        refine (dom z).trans_eq ?_; ring
      · rw [target, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul (weight_le e0 e2 (by linarith : 1 ≤ A) z.1).1 (base_coeff m0 hr hg hg1 z.2) (norm_nonneg _)
          (series_nonneg (by linarith) _)).trans_eq ?_
        ring) fun z hz => hmf z m (le_trans (le_sup hz) (le_trans (le_max_left _ _) (le_of_max_le_right hm))) d δ μ u lam hd hdm hr δ0
          (hδ.trans (hδ₀ z hz)) s
  have e : pairing (partialForm (table μ) m) (sectorTotal (cutoff κ m) u) - (lam : ℂ) ^ m * ((Real.exp (-Duplex.energy μ / 2) : ℝ) * common μ) =
      (lam : ℂ) ^ m * (pairing (partialForm (table μ) m) (sectorTotal (cutoff κ m) u) / (lam : ℂ) ^ m -
        (Real.exp (-Duplex.energy μ / 2) : ℝ) * common μ) := by field_simp
  rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos lam0, mul_comm]
  exact mul_le_mul_of_nonneg_right fin lp.le

end

end Duplex.Compare
