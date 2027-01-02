module

public import Duplex.Transfer.Moment

@[expose] public section

/-!
# The weights against the space of the small lifts

The weights with the remaining degrees have almost the same sums as the integer weights of the centre, for all the members of the space
of small lifts together. The cells which touch the patch are controlled by the charges of its letters.
-/

namespace Duplex.Transfer
open Finset ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {P : Pop n} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ} {f : Cell n}
  {T : Finset (Cell n)} {V : Submodule ℝ (Cell n → ℝ)}

/-- The bounded weights of a centre, with powers of `n`. -/
theorem side_of_fits (hP : Sizes K E P) (H : Setting K E η Q J h)
    (hF : Plan.Fits L P.F (side K P) (extra K P) (1 / (n ^ᵣ E.l) ^ 7) ((n ^ᵣ E.l) ^ 20) (1 / n ^ᵣ E.l) V
      (Plan.measure (main K P) (direction K P h)) f) :
    ∃ (w : Cell n → ℝ) (β : ℝ), Side K P E w ∧ |β| ≤ n ^ᵣ (-E.l) ∧
      ∀ z ∈ V, ∑ e ∈ side K P, (w e - Plan.common L f e) * z e = -(β * Plan.measure (main K P) (direction K P h) z) := by
  have hη := H.margin
  have hL := H.large
  have hG := hL.pos E.l
  have h7 : 1 / (n ^ᵣ E.l) ^ 7 = n ^ᵣ (-7 * E.l) := by
    rw [hL.pow, one_div, hL.inv]
    congr 1
    push_cast
    ring
  have h20 : (n ^ᵣ E.l) ^ 20 = n ^ᵣ (20 * E.l) := by
    rw [hL.pow]
    congr 1
  rw [h7, h20] at hF
  obtain ⟨w, β, h1, h2, h3, h4⟩ := hF.bounds (hL.pos _).le (hL.pos _).le (fun v hv => hP.mass_one H hv)
    fun v hv => Plan.mass_le H.square (fun f hf x hx => hP.centre_extra H hf hx) hv
  refine ⟨w, β, ⟨fun e he => ?_, fun e he => ?_, h4⟩, by rwa [one_div, hL.inv] at h1, fun z hz => ?_⟩
  · exact (hL.ge_mul le_rfl (hP.prob_ge H he) (by linarith)).trans (h3 e he).1
  · refine (h3 e he).2.trans ?_
    have h5 : 2 * (n ^ᵣ (20 * E.l) + n ^ᵣ (-7 * E.l)) ≤ n ^ᵣ (20 * E.l + η) := by
      have h6 := hL.mono (a := -7 * E.l) (b := 20 * E.l) (by expo E)
      have h7 := hL.absorb (C := 4) (a := 20 * E.l) (b := 20 * E.l + η) (by linarith [H.Q_large]) le_rfl
      linarith
    have h6 := hP.prob_le H e
    rw [div_order] at h6
    refine hL.le_mul h5 (h6.trans_eq (hL.mul _ _)) (Plan.prob_nonneg e) ?_
    unfold atom
    expo E
  · have h5 := h2 z hz
    simp only [sub_mul, sum_sub_distrib]
    linarith

/-- The cells which meet a set of letters, counted at these letters. -/
theorem sum_meet_le (D : Finset (Cell n)) (U : Finset (Letter n)) {y : Cell n → ℝ} (hy : ∀ e, 0 ≤ y e) :
    ∑ e ∈ D with ¬ Disjoint (latin L e) U, y e ≤ ∑ x ∈ U, ∑ e ∈ D with x ∈ latin L e, y e := by
  rw [sum_filter, sum_congr rfl fun x _ => sum_filter _ _, sum_comm]
  refine sum_le_sum fun e _ => ?_
  have h1 : ∀ x ∈ U, 0 ≤ if x ∈ latin L e then y e else 0 := fun x _ => by
    split_ifs
    · exact hy e
    · exact le_rfl
  by_cases h : Disjoint (latin L e) U
  · rw [if_neg (not_not.mpr h)]
    exact sum_nonneg h1
  · obtain ⟨x, h2, h3⟩ := not_disjoint_iff.mp h
    have h4 := single_le_sum (f := fun x => if x ∈ latin L e then y e else 0) h1 h3
    rw [if_pos h]
    simpa only [if_pos h2] using h4

/-- **Weights for a centre and its patch.** The function `c` is the charge of the letters. -/
theorem exists_weights (hP : Sizes K E P) (H : Setting K E η Q J h) (hf : f ∈ P.F)
    (hF : Plan.Fits L P.F (side K P) (extra K P) (1 / (n ^ᵣ E.l) ^ 7) ((n ^ᵣ E.l) ^ 20) (1 / n ^ᵣ E.l) V
      (Plan.measure (main K P) (direction K P h)) f)
    (ht : Tuning K P E h f) (hV : ∀ z ∈ V, ∃ c : ℝ, ∀ e ∈ main K P, z e = c * direction K P h e) (hT : Hole L P.X T)
    {c : Letter n → ℝ} (hc : ∑ x ∈ touched L P.X T, c x ≤ n ^ᵣ (-(E.b / 30)))
    (hVc : ∀ z ∈ V, ∀ x, ∑ e ∈ dom K P with x ∈ latin L e, |z e| ≤ 3 * qnorm L (dom K P) z * c x)
    (hV1 : ∀ z ∈ V, norm₁ (dom K P) z ≤ n ^ᵣ (atom E η + η) * qnorm L (dom K P) z) :
    ∃ ρ w p : Cell n → ℝ, Density L K.act K.H ρ ∧ (∀ e ∈ K.H, n ^ᵣ (-E.l) ≤ ρ e) ∧ Side K P E w ∧ Tuned K P E T ρ w p ∧
      ∀ z ∈ V, |∑ e ∈ dom K P, (phi L f e - p e) * z e| ≤ n ^ᵣ (-1 - E.b / 40) * qnorm L (dom K P) z := by
  have hη := H.margin
  have hη0 := H.eta
  have hL := H.large
  have hn := hL.n_pos
  obtain ⟨w, β, hw, hβ, hwz⟩ := side_of_fits hP H hF
  obtain ⟨ρ, hρ, hlow, hρz⟩ := ht β hβ
  obtain ⟨p, hp⟩ := exists_tuned hP H hT hw hρ hlow
  refine ⟨ρ, w, p, hρ, hlow, hw, hp, fun z hz => ?_⟩
  have hfm := hP.centre_main H hf
  have hdisj : Disjoint (main K P) (side K P) := disjoint_left.mpr fun e he => main_side he
  set q := qnorm L (dom K P) z
  have hq : 0 ≤ q := apply_nonneg _ _
  let p₀ (e : Cell n) : ℝ := if e ∈ main K P then 2 * ρ e / n else w e
  have hm {e} (he : e ∈ main K P) : p₀ e = 2 * ρ e / n := if_pos he
  have hs {e} (he : e ∈ side K P) : p₀ e = w e := if_neg fun h => main_side h he
  -- the weights before the patch
  have h1 : |∑ e ∈ dom K P, (p₀ e - phi L f e) * z e| ≤ n ^ᵣ (-0.04 - 1) * norm₁ (dom K P) z := by
    obtain ⟨a, ha⟩ := hV z hz
    have h2 : ∑ e ∈ main K P, (p₀ e - phi L f e) * z e =
        ∑ e ∈ main K P, (2 * ρ e / n - phi L f e) * (a * direction K P h e) :=
      sum_congr rfl fun e he => by rw [hm he, ha e he]
    have h3 : ∑ e ∈ side K P, (p₀ e - phi L f e) * z e = -(β * (a * (∑ e ∈ main K P, |direction K P h e|) / n)) := by
      rw [← Plan.measure_eq ha, ← hwz z hz]
      refine sum_congr rfl fun e he => ?_
      rw [hs he, phi, if_neg fun h' : f = e => main_side hfm (by rw [h']; exact he), sub_zero]
    have h4 : |a| * ∑ e ∈ main K P, |direction K P h e| ≤ norm₁ (dom K P) z := by
      refine le_trans (le_of_eq ?_) (norm₁_mono main_sub_dom z)
      rw [norm₁, mul_sum]
      exact sum_congr rfl fun e he => by rw [ha e he, abs_mul]
    rw [dom, sum_union hdisj, h2, h3, ← sub_eq_add_neg]
    refine (hρz a).trans ?_
    rw [div_order, mul_comm _ (n ^ᵣ (-1)), ← mul_assoc, hL.mul]
    exact mul_le_mul_of_nonneg_left h4 (hL.pos _).le
  -- the change of the weights
  have hp0 : ∀ e ∈ dom K P, 0 ≤ p e := fun e he => by
    by_cases h2 : e ∈ trim L (dom K P) (full L P.X T)
    · exact (hL.pos _).le.trans (hp.ge e h2)
    · rw [hp.off e h2]
  have hp₀ : ∀ e ∈ dom K P, 0 ≤ p₀ e ∧ p₀ e ≤ n ^ᵣ (-1 + 22 * E.l) := fun e he => by
    rcases mem_union.mp he with h2 | h2
    · rw [hm h2]
      have h3 := hρ.nonneg e
      have h4 := hρ.le e
      refine ⟨by positivity, ?_⟩
      have h5 : 2 * ρ e / n ≤ 13 / n := div_le_div_of_nonneg_right (by linarith) hn.le
      rw [div_order (13 : ℝ)] at h5
      exact h5.trans (hL.absorb (by linarith [H.Q_large]) (by expo E))
    · rw [hs h2]
      exact ⟨(hL.pos _).le.trans (hw.ge e h2), (hw.le e h2).trans (hL.mono (by expo E))⟩
  have h2 : ∀ e ∈ dom K P, |p₀ e - p e| * |z e| ≤ n ^ᵣ (-1 - E.b / 2) * |z e| +
      if Disjoint (latin L e) (touched L P.X T) then 0 else n ^ᵣ (-1 + 22 * E.l) * |z e| := fun e he => by
    split_ifs with h3
    · rw [add_zero]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h4 : Disjoint (latin L e) (full L P.X T) := h3.mono_right full_sub
      rw [abs_sub_comm]
      rcases mem_union.mp he with h5 | h5
      · rw [hm h5]
        have h6 := hp.form e (mem_trim.mpr ⟨h5, h4⟩)
        rwa [shape, prod_half_one (X := P.X) fun v hv => ⟨dom_letter he hv, disjoint_left.mp h3 hv⟩, mul_one] at h6
      · rw [hs h5]
        exact hp.near e (mem_trim.mpr ⟨h5, h4⟩) h3
    · obtain ⟨h4, h5⟩ := hp₀ e he
      have h6 : |p₀ e - p e| ≤ n ^ᵣ (-1 + 22 * E.l) := by
        rw [abs_le]
        constructor <;> linarith [hp0 e he, (hp.le e).trans (hL.mono (by expo E : -1 + 21 * E.l ≤ -1 + 22 * E.l))]
      have h7 := mul_le_mul_of_nonneg_right h6 (abs_nonneg (z e))
      have h8 := mul_nonneg (hL.pos (-1 - E.b / 2)).le (abs_nonneg (z e))
      linarith
  have h3 : ∑ e ∈ dom K P with ¬ Disjoint (latin L e) (touched L P.X T), |z e| ≤ 3 * q * n ^ᵣ (-(E.b / 30)) := by
    calc _ ≤ ∑ x ∈ touched L P.X T, ∑ e ∈ dom K P with x ∈ latin L e, |z e| := sum_meet_le _ _ fun _ => abs_nonneg _
      _ ≤ ∑ x ∈ touched L P.X T, 3 * q * c x := sum_le_sum fun x _ => hVc z hz x
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hc (by positivity)
  have h4 : |∑ e ∈ dom K P, (p₀ e - p e) * z e| ≤
      n ^ᵣ (-1 - E.b / 2) * norm₁ (dom K P) z + n ^ᵣ (-1 + 22 * E.l) * (3 * q * n ^ᵣ (-(E.b / 30))) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e he => (abs_mul _ _).trans_le (h2 e he)).trans ?_)
    rw [sum_add_distrib, ← mul_sum]
    refine add_le_add le_rfl ?_
    have h5 : (∑ e ∈ dom K P, if Disjoint (latin L e) (touched L P.X T) then 0 else n ^ᵣ (-1 + 22 * E.l) * |z e|) =
        n ^ᵣ (-1 + 22 * E.l) * ∑ e ∈ dom K P with ¬ Disjoint (latin L e) (touched L P.X T), |z e| := by
      rw [mul_sum, sum_filter]
      exact sum_congr rfl fun e _ => by split_ifs <;> simp_all
    rw [h5]
    exact mul_le_mul_of_nonneg_left h3 (hL.pos _).le
  have h5 : ∑ e ∈ dom K P, (phi L f e - p e) * z e =
      ∑ e ∈ dom K P, (p₀ e - p e) * z e - ∑ e ∈ dom K P, (p₀ e - phi L f e) * z e := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  have h6 := hV1 z hz
  have hv : atom E η + η ≤ E.u := by unfold atom; expo E
  have h7 : ∀ x : ℝ, x + atom E η + η + 2 * η ≤ -1 - E.b / 40 →
      n ^ᵣ x * norm₁ (dom K P) z ≤ 1 / 4 * n ^ᵣ (-1 - E.b / 40) * q := fun x hx => by
    refine (mul_le_mul_of_nonneg_left h6 (hL.pos _).le).trans ?_
    rw [← mul_assoc, hL.mul]
    refine mul_le_mul_of_nonneg_right ?_ hq
    have := hL.absorb (C := 4) (a := x + (atom E η + η)) (b := -1 - E.b / 40) (by linarith [H.Q_large]) (by linarith)
    linarith
  have h8 := h7 (-0.04 - 1) (by expo E)
  have h9 := h7 (-1 - E.b / 2) (by expo E)
  have h10 : n ^ᵣ (-1 + 22 * E.l) * (3 * q * n ^ᵣ (-(E.b / 30))) ≤ 1 / 4 * n ^ᵣ (-1 - E.b / 40) * q := by
    have h11 : n ^ᵣ (-1 + 22 * E.l) * (3 * q * n ^ᵣ (-(E.b / 30))) = 3 * n ^ᵣ (-1 + 22 * E.l + -(E.b / 30)) * q := by
      rw [← hL.mul _ (-(E.b / 30))]
      ring
    rw [h11]
    refine mul_le_mul_of_nonneg_right ?_ hq
    have := hL.absorb (C := 12) (a := -1 + 22 * E.l + -(E.b / 30)) (b := -1 - E.b / 40) (by linarith [H.Q_large]) (by expo E)
    linarith
  rw [h5]
  refine (abs_sub _ _).trans ?_
  have h11 := mul_nonneg (hL.pos (-1 - E.b / 40)).le hq
  linarith

end

end Duplex.Transfer
