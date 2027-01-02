module

public import Duplex.Compare.Full
public import Duplex.Compare.Mass

@[expose] public section

/-!
# The limit of one term

For fixed numbers of triples and pairs, the term of a sector divided by `lam ^ m` tends to the product of a term of the series of
`exp (-energy / 2)` and a coefficient of the common factor.
-/

namespace Duplex.Compare
open Finset NearTransversals PerfectCovers.Full Duplex.Words Duplex.Gains Duplex.Pairs Duplex.Scales Duplex.Points
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {u : Point m} {g C E κ η δ lam d : ℝ}

/-- The words which are not entirely in isolated pairs. -/
theorem rest_small (hg : 0 < g) (hg1 : g ≤ 1) (hC : 0 ≤ C) (E : ℝ) (hη : 0 < η) (hκ : 600 * η ≤ κ) (hκ1 : κ ≤ 1) (j h : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (d δ : ℝ) (μ : Triple m → ℝ) (u : Point m) (lam : ℝ), 1 ≤ d → d ≤ m ^ᵣ η → Regular g d μ →
      Site g C E κ η δ μ u lam → (m : ℝ) ^ j / j.factorial * ∑ f : Fin j → Box m with #(twins f) ≠ j,
        (∏ t, μ (f t)) * ‖rows (table μ) (scaled u) lam (cutoff κ m) h f‖ ≤ Q * m ^ᵣ (-κ / 100) := by
  have t0 : 0 ≤ 1 - g / 2 := by linarith
  have t1 : 1 - g / 2 < 1 := by linarith
  obtain ⟨r, Cw, r1, Cw0, m₁, hw⟩ := word_bound_scaled (E := E) t0 t1 hC hη (by linarith) hκ1
  obtain ⟨m₂, hl⟩ := layer_scaled hη hκ hκ1
  obtain ⟨m₃, hL⟩ := exists_large hη (3 * j + 2 * h + 2)
  set L := 2 + Real.log (2 ^ 20) with hLdef
  refine ⟨Real.exp (Cw * (1 + j : ℕ) + 1) * ((j / 2 + 1 : ℕ) * Real.exp (L * (1 + j : ℕ) + 1)), by positivity, max m₁ (max m₂ m₃), ?_⟩
  intro m hm d δ μ u lam hd hdm hr s
  have hLm := hL m (le_trans (le_max_right _ _) (le_of_max_le_right hm))
  have h1m := hw m (le_of_max_le_left hm)
  have h2m := hl m (le_trans (le_max_left _ _) (le_of_max_le_right hm))
  have m0 : 0 < m := hLm.one
  have m1 : (0 : ℝ) < m := hLm.n_pos
  set a := amps (scaled u)
  have Kbig : 3 * j + 2 * h + 2 ≤ cutoff κ m := by
    have h1 : 3 * j + 2 * h + 2 ≤ m ^ᵣ (1 - κ / 2) := hLm.const_le le_rfl (by linarith)
    exact Nat.le_floor (by push_cast; exact h1)
  have cardσ : Fintype.card (Coord m) = 3 * m := by simp [Fintype.card_prod]
  have D0 : ∀ v, 0 ≤ drop a v := fun v => abs_nonneg _
  have D3 : ∀ v, drop a v ≤ 3 := fun v => abs_le.mpr ⟨by nlinarith [s.axis.nonneg v], by nlinarith [s.axis.nonneg v, s.axis.le v]⟩
  have X1 : m ^ᵣ (-κ / 8) * ∑ v, drop a v ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left s.drops (hLm.pos _).le).trans ?_
    rw [hLm.mul]; exact hLm.pow_le_one (by linarith)
  have law : RowLaw (m ^ᵣ η) μ := rowLaw_of_regular m0 (hd.trans hdm)
    (⟨hr.nonneg, hr.uniform, fun i j hij a b => (hr.bounded i j hij a b).trans hdm, hr.close, hr.gap, hr.norm⟩ : Regular g (m ^ᵣ η) μ)
  set c : Coord m → ℝ := fun v => drop a v + m ^ᵣ η * √((1 + j : ℕ) / m) with hc
  have c0 : ∀ v, 0 ≤ c v := fun v => by have := D0 v; have := hLm.pos η; positivity
  have P0 : ∀ f : Fin j → Box m, 0 ≤ ∏ t, μ (f t) := fun f => prod_nonneg fun _ _ => hr.nonneg _
  have row : ∀ f : Fin j → Box m, ‖rows (table μ) (scaled u) lam (cutoff κ m) h f‖ ≤ Real.exp (Cw * (1 + j : ℕ) + 1) * charge c f := by
    intro f
    refine (h1m (Coord m) Prod.fst a _ cardσ s.axis (1 + j) h (tally f) (by omega) (by omega) (by omega)
      (fun i => by rw [tally_block]; omega)).trans ?_
    rw [charge_ones c f]
    refine mul_le_mul_of_nonneg_right ?_ (charge_nonneg c0 f)
    calc _ ≤ 1 * Real.exp (Cw * (1 + j : ℕ) + 1) := by
          refine mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ r1.le)) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _
  have layers : ∑ f : Fin j → Box m with #(twins f) ≠ j, (∏ t, μ (f t)) * charge c f ≤
      ∑ l ∈ range (j / 2 + 1), if 2 * l = j then 0 else layer μ c (Fin j) l := by
    have e : ∀ l, (if 2 * l = j then 0 else layer μ c (Fin j) l) =
        ∑ f : Fin j → Box m, if 2 * l = j then 0 else if #(twins f) = 2 * l then (∏ t, μ (f t)) * charge c f else 0 := by
      intro l; split_ifs
      · simp
      · rfl
    simp only [e]
    rw [sum_comm, sum_filter]
    refine sum_le_sum fun f _ => ?_
    obtain ⟨l, hl⟩ := twins_even _ (Fin j) rfl f
    have h0 : ∀ l, 0 ≤ if 2 * l = j then 0 else if #(twins f) = 2 * l then (∏ t, μ (f t)) * charge c f else 0 := fun l => by
      have := mul_nonneg (P0 f) (charge_nonneg c0 f)
      split_ifs <;> first | exact le_rfl | exact this
    split_ifs with hf
    · have hle : #(twins f) ≤ j := (card_le_univ _).trans_eq (Fintype.card_fin j)
      have := single_le_sum (fun l _ => h0 l) (mem_range.mpr (show l < j / 2 + 1 by omega))
      rwa [if_neg (by omega), if_pos hl] at this
    · exact sum_nonneg fun l _ => h0 l
  have s1 : (m : ℝ) ^ 2 * (∑ v, μ v ^ 2) / 2 ≤ 1 := by
    have := Signs.energy_regular m0 hr
    unfold Duplex.energy at this
    norm_num at this ⊢; linarith
  have s0 : 0 ≤ (m : ℝ) ^ 2 * (∑ v, μ v ^ 2) / 2 := by positivity
  have ε0 := hLm.pos (-κ / 100)
  have ε1 : m ^ᵣ (-κ / 100) ≤ 1 := hLm.pow_le_one (by linarith)
  have w0 : 0 ≤ (m : ℝ) ^ j / j.factorial := by positivity
  have one : ∀ l ∈ range (j / 2 + 1), (m : ℝ) ^ j / j.factorial * (if 2 * l = j then 0 else layer μ c (Fin j) l) ≤
      Real.exp (L * (1 + j : ℕ) + 1) * m ^ᵣ (-κ / 100) := by
    intro l hlr
    split_ifs with h2
    · rw [mul_zero]; positivity
    · have hle : 2 * l + (j - 2 * l) = j := by have := mem_range.mp hlr; omega
      have h3 := h2m μ (drop a) law D0 D3 (1 + j) l (j - 2 * l) (by omega) (by omega) (by omega) (Fin j) (by rw [Fintype.card_fin, hle])
      rw [hle] at h3
      refine h3.trans ?_
      have h4 : ((m : ℝ) ^ 2 * (∑ v, μ v ^ 2) / 2) ^ l / l.factorial ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact (pow_le_one₀ s0 s1).trans (by exact_mod_cast l.factorial_pos)
      have h5 : (m ^ᵣ (-κ / 100)) ^ (j - 2 * l) ≤ m ^ᵣ (-κ / 100) := pow_le_of_le_one ε0.le ε1 (by have := mem_range.mp hlr; omega)
      have h6 : Real.exp ((2 + Real.log (2 ^ 20)) * (1 + j : ℕ) + m ^ᵣ (-κ / 8) * ∑ v, drop a v) ≤ Real.exp (L * (1 + j : ℕ) + 1) :=
        Real.exp_le_exp.mpr (by rw [hLdef]; linarith)
      calc _ ≤ 1 * m ^ᵣ (-κ / 100) * Real.exp (L * (1 + j : ℕ) + 1) := by gcongr
        _ = _ := by ring
  calc _ ≤ (m : ℝ) ^ j / j.factorial * ∑ f : Fin j → Box m with #(twins f) ≠ j,
        Real.exp (Cw * (1 + j : ℕ) + 1) * ((∏ t, μ (f t)) * charge c f) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun f _ => ?_) w0
        exact (mul_le_mul_of_nonneg_left (row f) (P0 f)).trans_eq (by ring)
    _ = Real.exp (Cw * (1 + j : ℕ) + 1) * ((m : ℝ) ^ j / j.factorial * ∑ f : Fin j → Box m with #(twins f) ≠ j, (∏ t, μ (f t)) * charge c f) := by
        rw [← mul_sum]; ring
    _ ≤ Real.exp (Cw * (1 + j : ℕ) + 1) * ∑ l ∈ range (j / 2 + 1), Real.exp (L * (1 + j : ℕ) + 1) * m ^ᵣ (-κ / 100) := by
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left layers w0).trans ?_) (Real.exp_pos _).le
        rw [mul_sum]; exact sum_le_sum one
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The terms of the series of `exp (-σ / 2)`, indexed by the number of triples. -/
def weight (σ : ℝ) (j : ℕ) : ℝ := if Even j then (-σ / 2) ^ (j / 2) / (j / 2).factorial else 0

lemma line_square (hm : 0 < m) (h : Regular g d μ) (i : Fin 3) (a : Fin m) : ∑ v : Box m with v i = a, μ v ^ 2 ≤ d / m ^ 3 := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have one : ∀ v, μ v ≤ d / m ^ 2 := by
    intro v
    have h1 := h.bounded 0 1 (by decide) (v 0) (v 1)
    rw [pair] at h1
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1
    exact single_le_sum (f := μ) (fun e _ => h.nonneg e) (mem_filter.mpr ⟨mem_univ v, rfl, rfl⟩)
  calc _ ≤ ∑ v : Box m with v i = a, d / m ^ 2 * μ v := sum_le_sum fun v _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (one v) (h.nonneg v)
    _ = _ := by rw [← mul_sum, show ∑ v : Box m with v i = a, μ v = 1 / m from h.uniform i a]; field_simp

/-- **The sum over the words, normalized.** -/
theorem words_limit (hg : 0 < g) (hg1 : g ≤ 1) (hC : 0 ≤ C) (E : ℝ) (hη : 0 < η) (hκ : 600 * η ≤ κ) (hκ1 : κ ≤ 1) (j h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (d δ : ℝ) (μ : Triple m → ℝ) (u : Point m) (lam : ℝ), 1 ≤ d → d ≤ m ^ᵣ η → Regular g d μ →
      0 ≤ δ → δ ≤ δ₀ → Site g C E κ η δ μ u lam →
        ‖(-1) ^ j * ((m : ℂ) ^ j / j.factorial) * (allPhases (scaled u) * wordSum μ u lam (cutoff κ m) j h) -
          weight (Duplex.energy μ) j * PowerSeries.coeff h (factor (base μ))‖ ≤ ε := by
  obtain ⟨Q, Q0, m₁, hQ⟩ := rest_small hg hg1 hC E hη hκ hκ1 j h
  obtain ⟨δ₀, d0, m₂, hF⟩ := full_value hg hg1 hC E hη hκ hκ1 j h (show 0 < ε / 3 by positivity)
  obtain ⟨Cf, Cf0, hf⟩ := factor_near (max E 2) h
  obtain ⟨m₃, hL⟩ := exists_large (η := κ / 200) (by linarith) (max (3 * (Q + 1) / ε) (3 * ((3 * j ^ 2 + 1) * (Cf + 1)) / ε))
  refine ⟨δ₀, d0, max m₁ (max m₂ m₃), ?_⟩
  intro m hm d δ μ u lam hd hdm hr δ0 hδ s
  have hLm := hL m (le_trans (le_max_right _ _) (le_of_max_le_right hm))
  have m0 : 0 < m := hLm.one
  have m1 : (0 : ℝ) < m := hLm.n_pos
  have rest := hQ m (le_of_max_le_left hm) d δ μ u lam hd hdm hr s
  have full := hF m (le_trans (le_max_left _ _) (le_of_max_le_right hm)) d δ μ u lam hr δ0 hδ s
  have f1 := (hf (Coord m) _ (base μ) (s.near m0 hr hg hg1)).1
  have P0 : ∀ f : Fin j → Box m, 0 ≤ ∏ t, μ (f t) := fun f => prod_nonneg fun _ _ => hr.nonneg _
  have rest' : Q * m ^ᵣ (-κ / 100) ≤ ε / 3 := by
    have h1 := hLm.le_inv_const (a := -κ / 100) (le_max_left (3 * (Q + 1) / ε) _) (by positivity) (by linarith)
    rw [inv_div, le_div_iff₀ (by positivity)] at h1
    have := hLm.pos (-κ / 100)
    nlinarith
  have near1 : (3 * j ^ 2 * (d / m)) * Cf ≤ ε / 3 := by
    have h1 := hLm.le_inv_const (a := η - 1) (le_max_right (3 * (Q + 1) / ε) (3 * ((3 * j ^ 2 + 1) * (Cf + 1)) / ε)) (by positivity) (by linarith)
    rw [inv_div, le_div_iff₀ (by positivity)] at h1
    have h2 : d / m ≤ m ^ᵣ (η - 1) := by
      rw [Real.rpow_sub m1, Real.rpow_one]; gcongr
    have h3 := hLm.pos (η - 1)
    have j0 : (0 : ℝ) ≤ 3 * j ^ 2 := by positivity
    calc _ ≤ ((3 * j ^ 2 + 1) * m ^ᵣ (η - 1)) * (Cf + 1) := by gcongr <;> linarith
      _ ≤ _ := by linarith
  set Φ := allPhases (scaled u)
  set D := PowerSeries.coeff h (factor (base μ))
  set w : ℝ := (m : ℝ) ^ j / j.factorial with hw
  have w0 : 0 ≤ w := by positivity
  have nΦ : ‖Φ‖ = 1 := by
    change ‖allPhases (scaled u)‖ = 1
    rw [allPhases, norm_prod]; exact prod_eq_one fun v _ => by rw [RCLike.norm_conj, norm_phase]
  have wc : (m : ℂ) ^ j / j.factorial = (w : ℂ) := by rw [hw]; push_cast; rfl
  -- one word
  have sp : Φ * wordSum μ u lam (cutoff κ m) j h = ∑ f : Fin j → Box m, ((∏ t, μ (f t) : ℝ) : ℂ) *
      (Φ * (∏ t, ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam (cutoff κ m) h f) := by
    rw [wordSum, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    simp only [probability_table m0]
    rw [prod_mul_distrib]; push_cast; ring
  have n1 : ‖((-1 : ℂ)) ^ j‖ = 1 := by rw [norm_pow, norm_neg, norm_one, one_pow]
  -- the rest
  have R1 : ‖(w : ℂ) * ∑ f : Fin j → Box m with #(twins f) ≠ j, ((∏ t, μ (f t) : ℝ) : ℂ) *
      (Φ * (∏ t, ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam (cutoff κ m) h f)‖ ≤ ε / 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w0]
    refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (sum_congr rfl fun f _ => ?_)) w0) (rest.trans rest')
    have n2 : ‖∏ t, ∏ i, phase (scaled u (i, f t i))‖ = 1 := by
      rw [norm_prod]; exact prod_eq_one fun t _ => by rw [norm_prod]; exact prod_eq_one fun i _ => norm_phase _
    rw [norm_mul, norm_mul, norm_mul, nΦ, n2, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P0 f)]
  have split := sum_filter_add_sum_filter_not univ (fun f : Fin j → Box m => #(twins f) = j) fun f => ((∏ t, μ (f t) : ℝ) : ℂ) *
      (Φ * (∏ t, ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam (cutoff κ m) h f)
  rw [wc, sp, ← split]
  rcases Nat.even_or_odd' j with ⟨l, hl | hl⟩
  · -- an even number of triples
    set N : ℝ := w * ∑ f : Fin j → Box m with #(twins f) = j, ∏ t, μ (f t) with hN
    have tb := mass_near m0 hr.nonneg (line_square m0 hr) (by positivity) (s := Duplex.energy μ) rfl
      (by have := Signs.energy_regular m0 hr; norm_num at this; linarith) l (Fin j) (by rw [Fintype.card_fin, hl])
    have eN : (m : ℝ) ^ (2 * l) / (2 * l).factorial * mass μ (Fin j) l = N := by
      rw [hN, hw, mass_eq, sum_filter, hl]
    rw [eN] at tb
    have lj : (l : ℝ) ≤ j := by exact_mod_cast (show l ≤ j by omega)
    have tb1 : |N - (Duplex.energy μ / 2) ^ l / l.factorial| ≤ 3 * j ^ 2 * (d / m) := by
      have e : (m : ℝ) ^ 2 * (d / m ^ 3) = d / m := by field_simp
      rw [e] at tb
      have : 3 * (l : ℝ) ^ 2 * (d / m) ≤ 3 * j ^ 2 * (d / m) := by gcongr
      have : 0 ≤ 3 * (j : ℝ) ^ 2 * (d / m) := by positivity
      rw [abs_le]; constructor <;> linarith [tb.1, tb.2]
    have N1 : N ≤ 1 := by
      refine tb.2.trans ?_
      rw [div_le_one (by positivity)]
      have h1 : 0 ≤ Duplex.energy μ / 2 := by unfold Duplex.energy; positivity
      have h2 : Duplex.energy μ / 2 ≤ 1 := by have := Signs.energy_regular m0 hr; norm_num at this; linarith
      exact (pow_le_one₀ h1 h2).trans (by exact_mod_cast l.factorial_pos)
    have R2 : ‖(w : ℂ) * ∑ f : Fin j → Box m with #(twins f) = j, ((∏ t, μ (f t) : ℝ) : ℂ) *
        (Φ * (∏ t, ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam (cutoff κ m) h f) - (N : ℂ) * ((-1) ^ l * D)‖ ≤ ε / 3 := by
      have e : (w : ℂ) * ∑ f : Fin j → Box m with #(twins f) = j, ((∏ t, μ (f t) : ℝ) : ℂ) *
          (Φ * (∏ t, ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam (cutoff κ m) h f) - (N : ℂ) * ((-1) ^ l * D) =
          (w : ℂ) * ∑ f : Fin j → Box m with #(twins f) = j, ((∏ t, μ (f t) : ℝ) : ℂ) *
          (Φ * (∏ t, ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam (cutoff κ m) h f - (-1) ^ l * D) := by
        simp only [mul_sub, sum_sub_distrib]
        rw [hN, ← sum_mul]; push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w0]
      have h1 : ‖∑ f : Fin j → Box m with #(twins f) = j, ((∏ t, μ (f t) : ℝ) : ℂ) *
          (Φ * (∏ t, ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam (cutoff κ m) h f - (-1) ^ l * D)‖ ≤
          (∑ f : Fin j → Box m with #(twins f) = j, ∏ t, μ (f t)) * (ε / 3) := by
        rw [sum_mul]
        refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P0 f)]
        rcases eq_or_ne (∏ t, μ (f t)) 0 with hz | hz
        · rw [hz, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (P0 f)
          have h2 := (mem_filter.mp hf).2
          have h3 := full f h2 fun t => prod_ne_zero_iff.mp hz t (mem_univ t)
          have h4 : #(twos (tally f)) = 2 * l + l := by have := twos_card h2; omega
          rwa [h4, pow_add, pow_mul, neg_one_sq, one_pow, one_mul] at h3
      refine (mul_le_mul_of_nonneg_left h1 w0).trans ?_
      rw [← mul_assoc, ← hN]
      exact mul_le_of_le_one_left (by positivity) N1
    have wt1 : weight (Duplex.energy μ) j = (-1) ^ l * ((Duplex.energy μ / 2) ^ l / l.factorial) := by
      rw [weight, if_pos ⟨l, by omega⟩, show j / 2 = l by omega, show -Duplex.energy μ / 2 = (-1) * (Duplex.energy μ / 2) by ring, mul_pow]; ring
    have sj : ((-1 : ℂ)) ^ j = 1 := by rw [hl, pow_mul, neg_one_sq, one_pow]
    rw [wt1, sj, one_mul, mul_add]
    set A := (w : ℂ) * ∑ f : Fin j → Box m with #(twins f) = j, ((∏ t, μ (f t) : ℝ) : ℂ) *
        (Φ * (∏ t, ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam (cutoff κ m) h f)
    set A' := (w : ℂ) * ∑ f : Fin j → Box m with #(twins f) ≠ j, ((∏ t, μ (f t) : ℝ) : ℂ) *
        (Φ * (∏ t, ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam (cutoff κ m) h f)
    have e : A + A' - (((-1) ^ l * ((Duplex.energy μ / 2) ^ l / l.factorial) : ℝ) : ℂ) * D = (A - (N : ℂ) * ((-1) ^ l * D)) + A' +
        ((N - (Duplex.energy μ / 2) ^ l / l.factorial : ℝ) : ℂ) * ((-1) ^ l * D) := by push_cast; ring
    rw [e]
    refine norm_add₃_le.trans ((add_le_add (add_le_add R2 R1) ?_).trans_eq (by ring : ε / 3 + ε / 3 + ε / 3 = ε))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (mul_le_mul tb1 f1 (norm_nonneg _) (by positivity)).trans near1
  · -- an odd number of triples
    have emp : ({f : Fin j → Box m | #(twins f) = j} : Finset (Fin j → Box m)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro f _ hf
      obtain ⟨l', hl'⟩ := twins_even _ (Fin j) rfl f
      omega
    have wt1 : weight (Duplex.energy μ) j = 0 := by rw [weight, if_neg]; rw [Nat.not_even_iff_odd]; exact ⟨l, hl⟩
    rw [emp, sum_empty, zero_add, wt1, Complex.ofReal_zero, zero_mul, sub_zero, mul_assoc, norm_mul, n1, one_mul]
    exact R1.trans (by linarith)

end

end Duplex.Compare
