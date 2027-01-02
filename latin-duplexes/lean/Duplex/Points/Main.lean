module

public import Duplex.Points.Drops

@[expose] public section

/-!
# The statement on stationary points
-/

namespace Duplex.Points
open Finset Function Duplex.Signs Duplex.Gains Duplex.Words Duplex.Scales NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d lam ζ c η κ : ℝ} {u : Vect m}

lemma letter_eq (hm : 0 < m) (u : Vect m) : scaled (point u) = letter u := scaled_point hm u

/-- The data of the count of the words at a stationary point. -/
theorem axis_at (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 1 ≤ d) (hs : Duplex.Stationary μ u lam)
    (hu : High g μ u lam) (ht : Tight g d lam) :
    Axis Prod.fst (amps (letter u)) (pairMatrix (table μ) (letter u) lam) (1 - g / 2) 4 (108 * d ^ 2 / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have tau := hu.tau_nonneg hm h hg hg1
  have two := amplitude_le hm h hg hg1 hd hs hu ht
  have hf : Frame (table μ) (letter u) lam := by
    rw [← letter_eq hm]
    exact ((stationary_table hm μ u lam).mpr ⟨hs, by linarith⟩).frame hm
  have he : Pairs.energy (pairMatrix (table μ) (letter u) lam - base μ) ≤ (g / 2) ^ 2 := by
    refine (distance_energy hm h hg hg1 hd hu hs.2.1.le).trans ?_
    have e : 9996 / g * (d * (1 - lam)) = 9996 / 816 * (d * (816 / g * (1 - lam))) := by ring
    have := ht
    rw [Tight] at this
    rw [e]; nlinarith [sq_nonneg g]
  have split : pairMatrix (table μ) (letter u) lam = base μ + (pairMatrix (table μ) (letter u) lam - base μ) := by abel
  have hsb : Pairs.Small (1 - g) (base μ) := by
    rw [base_eq]; exact small_of_form (flat_symm μ) (by linarith) (flat_form h)
  have ent := matrix_entry_le (μ := μ) h hd hs.2.1.le (by linarith : lam ≤ 1) two
  have cardσ : (Fintype.card (Coord m) : ℝ) = 3 * m := by simp [Fintype.card_prod]
  refine axis_of_frame hf (by linarith) ?_ ?_ (fun v => ?_) (fun v w => ?_) fun v => two v.1 v.2
  · have := small_add (by linarith) (by positivity : 0 ≤ g / 2) hsb he
    rw [← split] at this
    convert this using 1; ring
  · rw [split]
    refine (energy_add_le _ _).trans ?_
    have := base_energy hm h
    nlinarith
  · have : ∀ w ∈ univ, ‖pairMatrix (table μ) (letter u) lam v w‖ ^ 2 ≤ (6 * d / m) ^ 2 := fun w _ =>
      pow_le_pow_left₀ (norm_nonneg _) (ent v w) 2
    refine (sum_le_card_nsmul _ _ _ this).trans_eq ?_
    rw [nsmul_eq_mul, card_univ, cardσ]; field_simp; ring
  · refine (ent v w).trans (div_le_div_of_nonneg_right ?_ hm'.le)
    nlinarith

/-- The threshold satisfies the smallness conditions. -/
lemma fine_of_large (hg : 0 < g) (hg1 : g ≤ 1) (hη : 0 < η) (hκ : 600 * η ≤ κ) (hL : Large η (10 ^ 8 / g ^ 4) m) (hd : d ≤ m ^ᵣ η) :
    Fine g d (m ^ᵣ (-κ)) ∧ 400 / g * m ^ᵣ (-κ) ≤ m ^ᵣ (-κ / 2) := by
  have p3 : g ^ 4 ≤ g ^ 3 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
  have p1 : g ^ 4 ≤ g ^ 1 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
  have p0 : g ^ 4 ≤ 1 := pow_le_one₀ hg.le hg1
  have g3 := pow_pos hg 3
  have g4 := pow_pos hg 4
  have Q3 : ∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 8 → C / g ^ 3 ≤ 10 ^ 8 / g ^ 4 := fun C h0 hC => by gcongr
  have z0 : 0 < m ^ᵣ (-κ) := hL.pos _
  have b1 := hL.le_inv_const (C := 10 ^ 8 / g ^ 4) (a := -κ) le_rfl (by positivity) (by linarith)
  have b2 := hL.le_inv_const (C := 835584 / g ^ 3) (a := η - κ) (Q3 _ (by norm_num) (by norm_num)) (by positivity) (by linarith)
  have b3 := hL.le_inv_const (C := 1179648 / g ^ 3) (a := -κ) (Q3 _ (by norm_num) (by norm_num)) (by positivity) (by linarith)
  rw [inv_div] at b1 b2 b3
  refine ⟨⟨z0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine b1.trans ?_
    rw [div_le_iff₀ (by norm_num)]; linarith
  · have h1 : d * m ^ᵣ (-κ) ≤ m ^ᵣ (η - κ) := by
      refine (mul_le_mul_of_nonneg_right hd z0.le).trans_eq ?_
      rw [hL.mul]; congr 1
    have h2 : d * (816 / g * m ^ᵣ (-κ)) ≤ 816 / g * (g ^ 3 / 835584) := by
      calc _ = 816 / g * (d * m ^ᵣ (-κ)) := by ring
        _ ≤ _ := by gcongr; exact h1.trans b2
    refine h2.trans_eq ?_
    field_simp; norm_num
  · refine (mul_le_mul_of_nonneg_left b3 (by positivity)).trans_eq ?_
    field_simp; norm_num
  · refine b1.trans_eq ?_
    ring
  · refine hL.absorb ?_ (by linarith)
    rw [div_le_div_iff₀ hg g4]; nlinarith

/-- **Stationary points.** -/
theorem pointTarget : PointTarget := by
  intro g κ hg hg1 hκ hκ1
  refine ⟨gapConst g, 30000 / g ^ 2, 4, by unfold gapConst; positivity, by positivity, fun η hη hηκ => ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_large hη (10 ^ 8 / g ^ 4)
  refine ⟨m₀, fun m hm d μ hd hdm h => ?_⟩
  have hL := hm₀ m hm
  have m0 : 0 < m := hL.one
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr m0
  obtain ⟨hζ, hθ⟩ := fine_of_large hg hg1 hη hηκ hL hdm
  have hsmall : (g / 100) ^ 2 ≤ (g / 50) ^ 2 := by nlinarith [sq_nonneg g]
  have g2 : g ^ 2 ≤ g := by nlinarith
  have Cg : ∀ K : ℝ, 0 ≤ K → K ≤ 30000 → K / g ≤ 30000 / g ^ 2 := fun K h0 hK => by gcongr
  have pη := hL.pos η
  refine ⟨fun u hu => coarse_bound m0 h hu, fun u hu hdu => (norm_cubic_le h u).trans (fine_bound m0 h hg hg1 hu hdu), ?_, ?_, ?_⟩
  · intro u lam hn
    have hu := high_of_near m0 hn
    have ht := tight_of_le m0 h hg hg1 hd hζ hn.2.1
    have tau := hu.tau_nonneg m0 h hg hg1
    rw [letter_eq m0]
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · have ax := axis_at m0 h hg hg1 hd hn.1 hu ht
      have hρ : 108 * d ^ 2 / m ≤ 30000 / g ^ 2 * m ^ᵣ (2 * η - 1) := by
        have e1 : m ^ᵣ (2 * η - 1) = (m ^ᵣ η) ^ 2 / m := by
          rw [hL.pow, Real.rpow_sub hm', Real.rpow_one]; norm_num
        rw [e1, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hm'.le
        have e2 : (108 : ℝ) ≤ 30000 / g ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
        gcongr
      exact { ax with row := fun v => (ax.row v).trans hρ, entry := fun v w => (ax.entry v w).trans hρ }
    · refine (drop_sum m0 h hg hg1 hd hn.1 hu ht).trans ?_
      rw [mul_assoc]
      gcongr
      norm_num
    · refine (distance_energy m0 h hg hg1 hd hu hn.1.2.1.le).trans ?_
      rw [mul_assoc]
      have := Cg 9996 (by norm_num) (by norm_num)
      gcongr
  · intro θ hθ' hF
    exact exists_net m0 h hg hg1 hd hζ hF (hθ.trans hθ')
  · intro S val hS u hu hdu hl
    obtain ⟨v, hv, z, hz, hn⟩ := near_net m0 h hg hg1 hd hζ hS hu (hdu.trans hsmall) hl
    refine ⟨v, hv, z, hz, hn.trans ?_⟩
    have h1 := Cg 8 (by norm_num) (by norm_num)
    have h2 : m ^ᵣ (-κ) ≤ m ^ᵣ (η - κ) := hL.mono (by linarith)
    have := hL.pos (-κ)
    gcongr

/-- **The separation is automatic.** A net with any positive separation has the separation `gapConst g`. Hence the last part of
`PointTarget` holds for every net, as the localization needs. -/
theorem net_strong : ∀ g κ : ℝ, 0 < g → g ≤ 1 → 0 < κ → ∀ η : ℝ, 0 < η → 600 * η ≤ κ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (d : ℝ) (μ : Triple m → ℝ), 1 ≤ d → d ≤ m ^ᵣ η → Regular g d μ →
      ∀ c, 0 < c → ∀ S val, Net (g / 100) (m ^ᵣ (-κ)) c μ S val → Net (g / 100) (m ^ᵣ (-κ)) (gapConst g) μ S val ∧
        ∀ u, Unit u → deficit u ≤ (g / 50) ^ 2 → 1 - m ^ᵣ (-κ) ≤ ‖cubic μ u‖ →
          ∃ v ∈ S, ∃ z, Phases z ∧ gapSq z u v ≤ 8 / g * m ^ᵣ (-κ) := by
  intro g κ hg hg1 hκ η hη hηκ
  obtain ⟨m₀, hm₀⟩ := exists_large hη (10 ^ 8 / g ^ 4)
  refine ⟨m₀, fun m hm d μ hd hdm h c hc S val hS => ?_⟩
  have hL := hm₀ m hm
  have m0 : 0 < m := hL.one
  obtain ⟨hζ, -⟩ := fine_of_large hg hg1 hη hηκ hL hdm
  refine ⟨⟨hS.near, hS.card, hS.cover, fun u hu v hv huv z hz => ?_⟩, fun u hu hdu hl => near_net m0 h hg hg1 hd hζ hS hu hdu hl⟩
  have hno : ¬ Alike u v := by
    rintro ⟨y, hy, -, he⟩
    have h1 := hS.apart u hu v hv huv y hy
    have h2 : gapSq y u v = 0 := by simp [gapSq, he]
    linarith
  have h1 := far_of_not_alike m0 h hg hg1 hd hζ (hS.near u hu) (hS.near v hv) hno hz
  have h2 : gapConst g ≤ (g / 64) ^ 2 := by unfold gapConst; linarith [sq_nonneg (g / 64)]
  linarith

end

end Duplex.Points
