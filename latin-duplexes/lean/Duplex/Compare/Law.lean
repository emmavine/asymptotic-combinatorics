module

public import Duplex.Compare.Sector
public import Duplex.Localize.Main
public import Duplex.Points.Constant

@[expose] public section

/-!
# The sum over diagonals of one law

The normalized sum over diagonals is, up to a small relative error, the product of `exp (-energy / 2)`, of the sum of the common factor and
of the sum of the powers of the values of the stationary points which count.
-/

namespace Duplex.Compare
open Finset NearTransversals Duplex.Words Duplex.Gains Duplex.Pairs Duplex.Scales Duplex.Points
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d δ lam : ℝ} {u : Vect m}

/-- The value of the stationary points which count. -/
def High (m : ℕ) (lam : ℝ) : Prop := m * (1 - lam) ≤ 30 * Real.log m

/-- The sum of the powers of the values. -/
def total (S : Finset (Vect m)) (val : Vect m → ℝ) : ℝ := ∑ u ∈ S with High m (val u), val u ^ m

/-- The normalized sum over diagonals. -/
def normal (μ : Triple m → ℝ) : ℝ := (m : ℝ) ^ (3 * m) * Duplex.diagonals μ / (m.factorial : ℝ) ^ 2

/-- The sum of the common factor is real and bounded below. -/
theorem common_real (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) :
    ∃ r : ℝ, common μ = r ∧ (factorCost (8 / 5) (1 - g) 1)⁻¹ ≤ |r| := by
  have e : ∀ n, PowerSeries.coeff n (factor (base μ)) = ((PowerSeries.coeff n (factor (flat μ)) : ℝ) : ℂ) := by
    intro n
    have h1 : base μ = (flat μ).map Complex.ofRealHom := by rw [base_eq]; rfl
    rw [h1, factor_map, PowerSeries.coeff_map]; rfl
  have c : common μ = ((∑' n, PowerSeries.coeff n (factor (flat μ)) : ℝ) : ℂ) := by
    rw [common, Complex.ofReal_tsum]
    exact tsum_congr e
  refine ⟨_, c, ?_⟩
  have low := (factor_lower (base_small h hg1) (base_symm μ) (base_trace μ) (by linarith) (by linarith)).2.2
  have e2 : ‖∑' n, PowerSeries.coeff n (factor (base μ))‖ = |∑' n, PowerSeries.coeff n (factor (flat μ))| := by
    change ‖common μ‖ = _
    rw [c, Complex.norm_real, Real.norm_eq_abs]
  rw [e2] at low
  refine le_trans (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.2 ?_)) low
  have i : 0 ≤ (1 - 1 * (1 - g))⁻¹ := inv_nonneg.2 (by linarith)
  have := base_energy hm h
  gcongr

/-- The data at a point which counts. -/
theorem site_of_near {C E κ η : ℝ} (hη : 0 < η) (hκ : 600 * η ≤ κ) (hκ1 : κ ≤ 1) (hL : Large η (30 * C + 30) m) (hC : 0 < C)
    (hs : Duplex.Stationary μ u lam) (ht : High m lam) (l1 : lam ≤ 1)
    (ax : Axis Prod.fst (amps (scaled (point u))) (pairMatrix (table μ) (scaled (point u)) lam) (1 - g / 2) E (C * m ^ᵣ (2 * η - 1)))
    (dr : ∑ v, drop (amps (scaled (point u))) v ≤ C * m ^ᵣ η * (m * (1 - lam)))
    (en : Pairs.energy (pairMatrix (table μ) (scaled (point u)) lam - base μ) ≤ C * m ^ᵣ η * (1 - lam))
    (co : ‖(∏ i, ∏ a, conj (u i a)) - 1‖ ≤ δ ∧ (∀ i a, |‖u i a‖ - 1| ≤ δ) ∧ ∀ e, μ e ≠ 0 → ‖(∏ i, u i (e i)) - 1‖ ≤ δ) :
    Site g C E κ η δ μ (point u) lam := by
  have m0 : 0 < m := hL.one
  have m1 := hL.n_pos
  have pη := hL.pos η
  have lg : Real.log m ≤ m ^ᵣ η := by linarith [hL.log]
  have q1 : 30 * C ≤ 30 * C + 30 := by linarith
  have q2 : 30 ≤ 30 * C + 30 := by linarith
  have a1 : m * (1 - lam) ≤ 30 * m ^ᵣ η := ht.trans (by linarith)
  have a2 : 1 - lam ≤ 30 * m ^ᵣ (η - 1) := by
    rw [Real.rpow_sub m1, Real.rpow_one, ← mul_div_assoc, le_div_iff₀ m1, mul_comm]; exact a1
  have sc := scaled_point m0 u
  refine ⟨(stationary_table m0 μ u lam).mpr ⟨hs, l1⟩, ax, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ C * m ^ᵣ η * (30 * m ^ᵣ η) := dr.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
      _ = 30 * C * m ^ᵣ (η + η) := by rw [← hL.mul]; ring
      _ ≤ _ := hL.absorb q1 (by linarith)
  · calc _ ≤ C * m ^ᵣ η * (30 * m ^ᵣ (η - 1)) := en.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
      _ = 30 * C * m ^ᵣ (η + (η - 1)) := by rw [← hL.mul]; ring
      _ ≤ _ := hL.absorb q1 (by linarith)
  · exact a2.trans (hL.absorb q2 (by linarith))
  · rw [sc, Fintype.prod_prod_type]; exact co.1
  · intro v; rw [sc]; exact co.2.1 v.1 v.2
  · intro e he; rw [sc]; exact co.2.2 e he

/-- The sector of a point which does not count. -/
lemma low_sector {C C' X D : ℝ} (hC' : 0 ≤ C') (hL : Large (1 / 10 ^ 7) (4 * C) m) (hl0 : 0 < lam) (ht : ¬ High m lam)
    (hX : X ≤ C' * lam ^ m * Real.exp (2 * (m ^ᵣ (-(1 / 400) / 8) * D))) (hD : D ≤ C * m ^ᵣ (1 / 10 ^ 7) * (m * (1 - lam))) (l1 : lam ≤ 1) :
    X ≤ C' * (m : ℝ)⁻¹ ^ 15 := by
  have m1 := hL.n_pos
  have t0 : 0 ≤ m * (1 - lam) := mul_nonneg m1.le (by linarith)
  have h1 : 2 * (m ^ᵣ (-(1 / 400) / 8) * D) ≤ m * (1 - lam) / 2 := by
    have p := hL.pos (-(1 / 400) / 8)
    have h2 : 4 * C * m ^ᵣ (-(1 / 400) / 8 + 1 / 10 ^ 7) ≤ 1 := by
      have := hL.absorb (a := -(1 / 400) / 8 + 1 / 10 ^ 7) (b := 0) (le_refl (4 * C)) (by norm_num)
      rwa [Real.rpow_zero] at this
    rw [← hL.mul] at h2
    have h3 := mul_le_mul_of_nonneg_left hD p.le
    have h4 := mul_le_mul_of_nonneg_right h2 t0
    nlinarith
  have h2 : lam ^ m ≤ Real.exp (-(m * (1 - lam))) := by
    have : lam ≤ Real.exp (-(1 - lam)) := by have := Real.add_one_le_exp (-(1 - lam)); linarith
    refine (pow_le_pow_left₀ hl0.le this m).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : 30 * Real.log m < m * (1 - lam) := not_le.mp ht
  calc X ≤ C' * Real.exp (-(m * (1 - lam))) * Real.exp (m * (1 - lam) / 2) := by
        refine hX.trans ?_
        gcongr
    _ = C' * Real.exp (-(m * (1 - lam)) / 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ C' * Real.exp (-(15 * Real.log m)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC'
    _ = _ := by
        rw [Real.exp_neg, show (15 : ℝ) * Real.log m = ((15 : ℕ) : ℝ) * Real.log m by norm_num, Real.exp_nat_mul, Real.exp_log m1, inv_pow]

/-- **The sum over diagonals of one law.** -/
theorem law_value (hg : 0 < g) (hg1 : g ≤ 1) : ∃ c : ℝ, 0 < c ∧
    (∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (d : ℝ) (μ : Triple m → ℝ), 1 ≤ d → d ≤ m ^ᵣ (1 / 10 ^ 7) → Regular g d μ →
      ∀ θ, m ^ᵣ (-(1 / 400) / 2) ≤ θ → FewPhases c θ μ → ∃ S val, Net (g / 100) (m ^ᵣ (-(1 / 400))) c μ S val) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (d : ℝ) (μ : Triple m → ℝ), 1 ≤ d → d ≤ m ^ᵣ (1 / 10 ^ 7) → Regular g d μ →
      Coherent (g / 100) δ μ → ∀ S val, Net (g / 100) (m ^ᵣ (-(1 / 400))) c μ S val →
        1 ≤ total S val ∧
          ‖(normal μ : ℂ) - ((Real.exp (-Duplex.energy μ / 2) : ℝ) * common μ) * total S val‖ ≤ ε * total S val := by
  obtain ⟨c, C, E, hc, hC, hP⟩ := pointTarget g (1 / 400) hg hg1 (by norm_num) (by norm_num)
  obtain ⟨m₁, h₁⟩ := hP (1 / 10 ^ 7) (by norm_num) (by norm_num)
  refine ⟨c, hc, ⟨m₁, fun m hm d μ hd hdm hr => (h₁ m hm d μ hd hdm hr).2.2.2.1⟩, fun ε hε => ?_⟩
  obtain ⟨m₂, h₂⟩ := Localize.localTarget g (1 / 10 ^ 7) hg hg1 (by norm_num) (by norm_num) c hc
  obtain ⟨δ, δ0, m₃, h₃⟩ := sector_limit (κ := 1 / 400) (η := 1 / 10 ^ 7) hg hg1 hC.le E (by norm_num) (by norm_num) (by norm_num)
    (show 0 < ε / 2 by positivity)
  obtain ⟨ζ, C', ζ0, C'0, m₄, h₄⟩ := sector_bound (κ := 1 / 400) (η := 1 / 10 ^ 7) (E := E) (show 0 ≤ 1 - g / 2 by linarith) (by linarith) hC.le
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m₅, h₅⟩ := exists_large (η := 1 / 10 ^ 7) (by norm_num) (max (30 * C + 30) (max (4 * C) (max ζ⁻¹ (2 * (C' + 1) / ε))))
  refine ⟨δ, δ0, max (max m₁ m₂) (max (max m₃ m₄) m₅), ?_⟩
  intro m hm d μ hd hdm hr co S val hS
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hm
  have hL := h₅ m a5
  have m0 : 0 < m := hL.one
  have m1 := hL.n_pos
  have L1 := hL.mono_right le_rfl (le_max_left (30 * C + 30) _)
  have L2 := hL.mono_right le_rfl ((le_max_left (4 * C) _).trans (le_max_right (30 * C + 30) _))
  have pt := (h₁ m a1 d μ hd hdm hr).2.2.1
  have loc := h₂ m a2 d μ hd hdm hr S val hS
  set F := fun u : Vect m => pairing (partialForm (table μ) m) (sectorTotal (cutoff (1 / 400) m) (point u)) with hF
  set Z : ℂ := (Real.exp (-Duplex.energy μ / 2) : ℝ) * common μ with hZ
  have pos : ∀ u ∈ S, 0 < val u := fun u hu => (hS.near u hu).1.2.1
  -- the constant point
  have one : 1 ≤ total S val := by
    obtain ⟨v, hv, -, hval⟩ := hS.cover 1 1 (constant_near m0 hr _ (hL.pos _).le)
    have hp : High m (val v) := by
      rw [High, ← hval, sub_self, mul_zero]; exact mul_nonneg (by norm_num) hL.log_nonneg
    have := single_le_sum (s := S.filter fun u => High m (val u)) (f := fun u => val u ^ m) (fun u hu => (pow_pos (pos u (mem_filter.mp hu).1) m).le) (mem_filter.mpr ⟨hv, hp⟩)
    rwa [← hval, one_pow] at this
  refine ⟨one, ?_⟩
  -- the points which count
  have top : ‖∑ u ∈ S with High m (val u), F u - Z * total S val‖ ≤ ε / 2 * total S val := by
    have e : ∑ u ∈ S with High m (val u), F u - Z * total S val = ∑ u ∈ S with High m (val u), (F u - (val u : ℂ) ^ m * Z) := by
      rw [sum_sub_distrib, ← sum_mul, total]; push_cast; ring
    rw [e, total, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
    obtain ⟨hu, hh⟩ := mem_filter.mp hu
    have nr := hS.near u hu
    obtain ⟨l1, ax, dr, en⟩ := pt u (val u) nr
    have s := site_of_near (g := g) (κ := 1 / 400) (by norm_num) (by norm_num) (by norm_num) L1 hC nr.1 hh l1 ax dr en
      (co u (val u) ⟨nr.1, hh, nr.2.2⟩)
    exact h₃ m a3 d δ μ (point u) (val u) hd hdm hr δ0.le le_rfl s
  -- the other points
  have bot : ‖∑ u ∈ S with ¬ High m (val u), F u‖ ≤ C' * (m : ℝ)⁻¹ := by
    have each : ∀ u ∈ S.filter (fun u => ¬ High m (val u)), ‖F u‖ ≤ C' * (m : ℝ)⁻¹ ^ 15 := by
      intro u hu
      obtain ⟨hu, hh⟩ := mem_filter.mp hu
      have nr := hS.near u hu
      obtain ⟨l1, ax, dr, -⟩ := pt u (val u) nr
      have zl : 1 - ζ ≤ val u := by
        have h1 := hL.le_inv_const (a := -(1 / 400)) (((le_max_left ζ⁻¹ _).trans (le_max_right (4 * C) _)).trans (le_max_right (30 * C + 30) _))
          (inv_pos.mpr ζ0) (by norm_num)
        rw [inv_inv] at h1
        linarith [nr.2.1]
      have b := h₄ m a4 g d μ (point u) (val u) hd hdm hr ((stationary_table m0 μ u (val u)).mpr ⟨nr.1, l1⟩) zl ax
      exact low_sector C'0.le L2 (pos u hu) hh b dr l1
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
    rw [nsmul_eq_mul]
    have c3 : (#(S.filter fun u => ¬ High m (val u)) : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast (card_filter_le _ _).trans hS.card
    have i1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL.one_le
    have i0 : 0 < (m : ℝ)⁻¹ := inv_pos.mpr m1
    calc _ ≤ (m : ℝ) ^ 3 * (C' * (m : ℝ)⁻¹ ^ 15) := by gcongr
      _ = C' * (m : ℝ)⁻¹ ^ 12 := by
        have : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ m1.ne'
        calc _ = C' * ((m : ℝ) * (m : ℝ)⁻¹) ^ 3 * (m : ℝ)⁻¹ ^ 12 := by ring
          _ = _ := by rw [this]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one i0.le i1 (by norm_num)) C'0.le
  have small : (C' + 1) * (m : ℝ)⁻¹ ≤ ε / 2 := by
    have h1 := hL.le_inv_const (a := -1) (((le_max_right ζ⁻¹ (2 * (C' + 1) / ε)).trans (le_max_right (4 * C) _)).trans (le_max_right (30 * C + 30) _))
      (by positivity) (by norm_num)
    rw [Real.rpow_neg_one, inv_div, le_div_iff₀ (by positivity)] at h1
    linarith
  have split := sum_filter_add_sum_filter_not S (fun u => High m (val u)) F
  have en : (normal μ : ℂ) = (m : ℂ) ^ (3 * m) * Duplex.diagonals μ / (m.factorial : ℂ) ^ 2 := by rw [normal]; push_cast; rfl
  rw [en]
  have e : (m : ℂ) ^ (3 * m) * Duplex.diagonals μ / (m.factorial : ℂ) ^ 2 - Z * total S val =
      ((m : ℂ) ^ (3 * m) * Duplex.diagonals μ / (m.factorial : ℂ) ^ 2 - ∑ u ∈ S, F u) + ∑ u ∈ S with ¬ High m (val u), F u +
        (∑ u ∈ S with High m (val u), F u - Z * total S val) := by rw [← split]; ring
  rw [e]
  refine norm_add₃_le.trans ?_
  have : ε / 2 ≤ ε / 2 * total S val := le_mul_of_one_le_right (by positivity) one
  linarith

end

end Duplex.Compare
