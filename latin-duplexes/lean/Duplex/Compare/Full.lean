module

public import Duplex.Compare.Term
public import Duplex.Compare.FactorNear
public import Duplex.Compare.Letters
public import Duplex.Points.Main

@[expose] public section

/-!
# The words in isolated pairs have the same value

`Site` collects the bounds at a stationary point which counts. At such a point a word in isolated pairs, of positive weight, has a value
near a sign times the coefficient of the common factor of the law.
-/

namespace Duplex.Compare
open Finset NearTransversals Duplex.Words Duplex.Gains Duplex.Pairs Duplex.Scales Duplex.Points
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {u : Point m} {g C E κ η δ lam d : ℝ}

/-- A stationary point which counts. -/
structure Site (g C E κ η δ : ℝ) (μ : Triple m → ℝ) (u : Point m) (lam : ℝ) : Prop where
  stat : NearTransversals.Stationary (table μ) u lam
  axis : Axis Prod.fst (amps (scaled u)) (pairMatrix (table μ) (scaled u) lam) (1 - g / 2) E (C * m ^ᵣ (2 * η - 1))
  drops : ∑ v, drop (amps (scaled u)) v ≤ m ^ᵣ (κ / 64)
  close : Pairs.energy (pairMatrix (table μ) (scaled u) lam - base μ) ≤ m ^ᵣ (-(1 / 2))
  tau : 1 - lam ≤ m ^ᵣ (-(1 / 2))
  total : ‖∏ v, conj (scaled u v) - 1‖ ≤ δ
  amp : ∀ v, |‖scaled u v‖ - 1| ≤ δ
  support : ∀ e, μ e ≠ 0 → ‖∏ i, scaled u (i, e i) - 1‖ ≤ δ

lemma base_symm (μ : Triple m → ℝ) : (base μ).IsSymm := by
  rw [base_eq]
  ext v w
  rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.map_apply, (flat_symm μ).apply]

lemma base_trace (μ : Triple m → ℝ) : (base μ).trace = 0 := by simp [Matrix.trace, base]

lemma base_small (h : Regular g d μ) (hg1 : g ≤ 1) : Small (1 - g) (base μ) := by
  rw [base_eq]; exact small_of_form (flat_symm μ) (by linarith) (flat_form h)

lemma Small.mono {σ : Type} [Fintype σ] {θ θ' : ℝ} {B : Matrix σ σ ℂ} (h : Small θ B) (h0 : 0 ≤ θ) (hθ : θ ≤ θ') : Small θ' B := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hθ 2) (mass_nonneg x))

lemma Site.near (s : Site g C E κ η δ μ u lam) (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) :
    Close (max E 2) (pairMatrix (table μ) (scaled u) lam) (base μ) where
  small := Small.mono s.axis.small s.axis.theta (by linarith)
  small' := Small.mono (base_small h hg1) (by linarith) (by linarith)
  symm := s.axis.symm
  symm' := base_symm μ
  trace := s.axis.trace
  trace' := base_trace μ
  energy := s.axis.energy.trans (le_max_left _ _)
  energy' := (base_energy hm h).trans ((by norm_num : (8 / 5 : ℝ) ≤ 2).trans (le_max_right _ _))

/-- The cost of the letters of `j` rows. -/
def letterSum (j : ℕ) : ℝ := 2 ^ (3 * j) * (3 * j + 1)

/-- The moment of a word in pairs, with all phases. -/
theorem moment_value {j J K : ℕ} {β W e : ℝ} (o : Room m J K β (m ^ᵣ (-κ / 8)) W) (s : Site g C E κ η δ μ u lam) {f : Fin j → Box m}
    (hf : #(twins f) = j) (hp : ∀ t, μ (f t) ≠ 0) (δ0 : 0 ≤ δ) (hδ : δ ≤ e) (hρ : m ^ᵣ (-κ / 8) ≤ e) (he : 5 * e ≤ 1) :
    ‖allPhases (scaled u) * (∏ t, ∏ i, phase (scaled u (i, f t i))) *
        moment m K (∏ v, PowerSeries.coeff 0 (Words.letters Prod.fst (amps (scaled u)) (tally f) v)) - (-1) ^ #(twos (tally f))‖ ≤
      (10 * letterSum j + 8 * j + 1) * e := by
  set a := amps (scaled u) with ha
  have tw := tally_paired hf
  have e0 : 0 ≤ e := δ0.trans hδ
  have jn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have dr : ∀ v, drop a v + 2 * m ^ᵣ (-κ / 8) ≤ 5 * e := by
    intro v
    have h1 := s.amp v
    have h2 := s.axis.le v
    have h3 := s.axis.nonneg v
    have h4 : drop a v ≤ 3 * δ := by
      have e2 : a v ^ 2 - 1 = (a v - 1) * (a v + 1) := by ring
      rw [drop, e2, abs_mul, mul_comm, abs_of_nonneg (by linarith : 0 ≤ a v + 1)]
      exact mul_le_mul (by linarith) h1 (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨q, hq, hqn⟩ := moment_paired o (a := a) s.axis.square (k := tally f) tw dr (by positivity) he
  have ct : #(twos (tally f)) ≤ 3 * j := by have := twos_card hf; omega
  have hqn' : ‖q - (-1) ^ #(twos (tally f))‖ ≤ 5 * letterSum j * e := by
    refine hqn.trans ?_
    have h1 : (#(twos (tally f)) : ℝ) ≤ 3 * j := by exact_mod_cast ct
    have h2 : (2 : ℝ) ^ #(twos (tally f)) ≤ 2 ^ (3 * j) := pow_le_pow_right₀ (by norm_num) ct
    calc _ ≤ (3 * j : ℝ) * 2 ^ (3 * j) * (5 * e) := by gcongr
      _ ≤ (3 * j + 1) * 2 ^ (3 * j) * (5 * e) := by gcongr; linarith
      _ = _ := by rw [letterSum]; ring
  set y := ∏ t, ∏ i, phase (scaled u (i, f t i)) with hy
  have y1 : ‖y‖ = 1 := by rw [hy, norm_prod]; exact prod_eq_one fun t _ => by rw [norm_prod]; exact prod_eq_one fun i _ => norm_phase _
  have y2 : ‖y - 1‖ ≤ j * (8 * e) := by
    have := unit_product univ (fun t : Fin j => ∏ i, phase (scaled u (i, f t i)))
      (fun t _ => by rw [norm_prod]; exact prod_eq_one fun i _ => norm_phase _) (e := 8 * δ)
      fun t _ => row_phase δ0 (by linarith) s.amp (s.support _ (hp t))
    rw [card_univ, Fintype.card_fin] at this
    refine this.trans ?_
    gcongr
  have x1 : ‖allPhases (scaled u) * ∏ v, (a v : ℂ) - 1‖ ≤ e := by
    rw [phases_amps]; exact s.total.trans hδ
  have sg : ‖((-1 : ℂ)) ^ #(twos (tally f))‖ = 1 := by rw [norm_pow, norm_neg, norm_one, one_pow]
  have w1 := triple_near x1 (by linarith) y1 y2 sg hqn'
  rw [hq]
  refine le_trans (le_of_eq ?_) (w1.trans_eq (by ring))
  congr 1; ring

/-- The word, the factor and the moment together. -/
lemma combine {Φ R F F₀ M s : ℂ} {e C b : ℝ} (hs : ‖s‖ = 1) (h1 : ‖Φ * M - s‖ ≤ b) (h2 : ‖R - F * M‖ ≤ e / 4) (hΦ : ‖Φ‖ = 1)
    (f1 : ‖F₀‖ ≤ C) (f2 : ‖F - F₀‖ ≤ C * b) (hb : 8 * (C + 1) * b ≤ e) (b1 : b ≤ 1) : ‖Φ * R - s * F₀‖ ≤ e := by
  have b0 := (norm_nonneg _).trans h1
  have C0 := (norm_nonneg _).trans f1
  have nw : ‖Φ * M‖ ≤ 2 := by
    have := norm_add_le (Φ * M - s) s
    rw [sub_add_cancel, hs] at this; linarith
  have e1 : Φ * R - s * F₀ = Φ * (R - F * M) + (Φ * M * (F - F₀) + (Φ * M - s) * F₀) := by ring
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [norm_mul, norm_mul (Φ * M), norm_mul (Φ * M - s), hΦ, one_mul]
  have h3 := mul_le_mul nw f2 (norm_nonneg _) (by norm_num)
  have h4 := mul_le_mul h1 f1 (norm_nonneg _) b0
  have h5 := mul_nonneg C0 b0
  linarith

/-- **The value of a word in pairs.** -/
theorem full_value (hg : 0 < g) (hg1 : g ≤ 1) (hC : 0 ≤ C) (E : ℝ) (hη : 0 < η) (hκ : 600 * η ≤ κ) (hκ1 : κ ≤ 1) (j h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (d δ : ℝ) (μ : Triple m → ℝ) (u : Point m) (lam : ℝ), Regular g d μ → 0 ≤ δ → δ ≤ δ₀ →
      Site g C E κ η δ μ u lam → ∀ f : Fin j → Box m, #(twins f) = j → (∀ t, μ (f t) ≠ 0) →
        ‖allPhases (scaled u) * (∏ t, ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam (cutoff κ m) h f -
          (-1) ^ #(twos (tally f)) * PowerSeries.coeff h (factor (base μ))‖ ≤ ε := by
  have t0 : 0 ≤ 1 - g / 2 := by linarith
  have t1 : 1 - g / 2 < 1 := by linarith
  have jn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hn : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨r, Cm, r1, Cm0, m₁, hw⟩ := word_main_scaled (E := E) t0 t1 hC hη (by linarith) hκ1
  obtain ⟨m₂, hs⟩ := sizes t0 t1 hC hη (by linarith) hκ1
  obtain ⟨Cf, Cf0, hf⟩ := factor_near (max E 2) h
  have T0 : 0 < letterSum j := by unfold letterSum; positivity
  -- the radius `b` of the error and the size `e'` of each factor
  obtain ⟨b, b0, b1, hb⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ 8 * (Cf + 1) * b ≤ ε :=
    ⟨min 1 (ε / (8 * (Cf + 1))), lt_min one_pos (by positivity), min_le_left _ _, by
      have := min_le_right 1 (ε / (8 * (Cf + 1)))
      rw [le_div_iff₀ (by positivity)] at this; linarith⟩
  obtain ⟨e, e0, e1, he⟩ : ∃ e : ℝ, 0 < e ∧ 5 * e ≤ 1 ∧ (10 * letterSum j + 8 * j + 1) * e ≤ b :=
    ⟨min (1 / 5) (b / (10 * letterSum j + 8 * j + 1)), lt_min (by norm_num) (by positivity), by
      have := min_le_left (1 / 5) (b / (10 * letterSum j + 8 * j + 1)); linarith, by
      have := min_le_right (1 / 5) (b / (10 * letterSum j + 8 * j + 1))
      rw [le_div_iff₀ (by positivity)] at this; linarith⟩
  set D₀ : ℝ := min (1 / 4) (ε / (4 * Cm ^ (3 * j + 1))) with hD₀
  have D0 : 0 < D₀ := lt_min (by norm_num) (by positivity)
  obtain ⟨m₃, hl⟩ := exists_large (η := κ / 64) (by linarith) (max (max e⁻¹ b⁻¹) (max ((3 * j + 2) / D₀) (3 * j + 2 * h + 2)))
  refine ⟨e, e0, max m₁ (max m₂ m₃), ?_⟩
  intro m hm d δ μ u lam hr δ0 hδ s f hf2 hfp
  have hL := hl m (le_trans (le_max_right _ _) (le_of_max_le_right hm))
  obtain ⟨m0, c1, cm, -, -, -, room⟩ := hs m (le_trans (le_max_left _ _) (le_of_max_le_right hm))
  have small32 : ∀ X : ℝ, 0 < X → X ≤ max (max e⁻¹ b⁻¹) (max ((3 * j + 2) / D₀) (3 * j + 2 * h + 2)) → m ^ᵣ (-(κ / 32)) ≤ X⁻¹ :=
    fun X h0 hX => hL.le_inv_const hX h0 (by linarith)
  have ze := small32 e⁻¹ (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
  have zb := small32 b⁻¹ (by positivity) ((le_max_right _ _).trans (le_max_left _ _))
  have zD := small32 ((3 * j + 2) / D₀) (by positivity) ((le_max_left _ _).trans (le_max_right _ _))
  rw [inv_inv] at ze zb
  rw [inv_div] at zD
  have Kbig : 3 * j + 2 * h + 2 ≤ cutoff κ m := by
    have h1 : 3 * j + 2 * h + 2 ≤ m ^ᵣ (1 - κ / 2) := hL.const_le ((le_max_right _ _).trans (le_max_right _ _)) (by linarith)
    exact Nat.le_floor (by push_cast; exact h1)
  have cardσ : Fintype.card (Coord m) = 3 * m := by simp [Fintype.card_prod]
  have tw := tally_paired hf2
  have st : ∑ v, tally f v = 3 * j := by rw [← tally_degree f, Finsupp.degree_eq_sum]
  have S0 : 0 ≤ ∑ v, drop (amps (scaled u)) v := sum_nonneg fun _ _ => abs_nonneg _
  have D1 : m ^ᵣ (-κ / 16) * (1 + ∑ v, drop (amps (scaled u)) v + (∑ v, tally f v : ℕ)) ≤ D₀ := by
    have h1 : 1 + ∑ v, drop (amps (scaled u)) v + ((∑ v, tally f v : ℕ) : ℝ) ≤ (3 * j + 2) * m ^ᵣ (κ / 64) := by
      have h2 := hL.one_le_pow (show 0 ≤ κ / 64 by linarith)
      have h3 := s.drops
      rw [st]; push_cast
      nlinarith
    calc _ ≤ m ^ᵣ (-κ / 16) * ((3 * j + 2) * m ^ᵣ (κ / 64)) := mul_le_mul_of_nonneg_left h1 (hL.pos _).le
      _ = (3 * j + 2) * m ^ᵣ (-κ / 16 + κ / 64) := by rw [← hL.mul]; ring
      _ ≤ (3 * j + 2) * m ^ᵣ (-(κ / 32)) := mul_le_mul_of_nonneg_left (hL.mono (by linarith)) (by linarith)
      _ ≤ (3 * j + 2) * (D₀ / (3 * j + 2)) := mul_le_mul_of_nonneg_left zD (by linarith)
      _ = _ := by field_simp
  have main := hw m (le_of_max_le_left hm) (Coord m) Prod.fst (amps (scaled u)) _ cardσ s.axis (1 + j) h (tally f) (by omega) (by omega)
    (by omega) (fun i => by rw [tally_block]; omega) (fun v => by rcases tw v with h | h <;> rw [h] <;> norm_num)
    (D1.trans (min_le_left _ _))
  have part1 : ‖rows (table μ) (scaled u) lam (cutoff κ m) h f - PowerSeries.coeff h (factor (pairMatrix (table μ) (scaled u) lam)) *
      moment m (cutoff κ m) (∏ v, PowerSeries.coeff 0 (Words.letters Prod.fst (amps (scaled u)) (tally f) v))‖ ≤ ε / 4 := by
    refine main.trans ?_
    have r2 : (r ^ h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ r1.le)
    have X0 : 0 ≤ m ^ᵣ (-κ / 16) * (1 + ∑ v, drop (amps (scaled u)) v + (∑ v, tally f v : ℕ)) := by
      have := hL.pos (-κ / 16); positivity
    refine (mul_le_of_le_one_left (by positivity) r2).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (D1.trans (min_le_right _ _)) (show 0 ≤ Cm ^ (3 * j + 1) by positivity)
    rw [st] at h1 ⊢
    refine h1.trans_eq ?_
    field_simp
  have val := (moment_value (room (1 + j) (by omega) (by omega)) s hf2 hfp δ0 hδ ((hL.mono (by linarith)).trans ze) e1).trans he
  obtain ⟨f1, f2⟩ := hf (Coord m) _ (base μ) (s.near m0 hr hg hg1)
  have hsB : Compare.hs (pairMatrix (table μ) (scaled u) lam - base μ) ≤ b := by
    refine (Real.sqrt_le_sqrt s.close).trans (le_trans ?_ zb)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]
    exact hL.mono (by linarith)
  refine combine ?_ val part1 ?_ f1 (f2.trans (mul_le_mul_of_nonneg_left hsB Cf0)) hb b1
  · rw [norm_pow, norm_neg, norm_one, one_pow]
  · rw [norm_mul, allPhases, norm_prod, norm_prod, prod_eq_one fun v _ => by rw [RCLike.norm_conj, norm_phase],
      prod_eq_one fun t _ => by rw [norm_prod]; exact prod_eq_one fun i _ => norm_phase _, one_mul]

end

end Duplex.Compare
