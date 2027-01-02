module

public import Duplex.Law.Coherence
public import Duplex.Transfer.Output

@[expose] public section

/-!
# The phases of small cost are close to words of the corrected list

`Output.exists_split` : a phase of the letters with a small quadratic cost on the remaining domain is the sum of a gauge, of a word of the
corrected phases with coefficients `0`, `1`, `-1`, and of real numbers which are small in square mean.
-/

namespace Duplex.Law
open Finset Function ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Transfer Duplex.Selection Scales

noncomputable section

variable {n : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Selection.Output K hL E η Q J h F₀ I} {f : Cell n} {T : Finset (Cell n)}
  {ρ q : Cell n → ℝ} {m : ℕ}

/-- The remaining domain. -/
abbrev rest (O : Selection.Output K hL E η Q J h F₀ I) (T : Finset (Cell n)) : Finset (Cell n) :=
  trim L (dom K O.last) (full L O.last.X T)

/-- The corrected phases, and their lifts. -/
def phi' (O : Selection.Output K hL E η Q J h F₀ I) (i : ℕ) : Phase n := O.final.F.corr (O.final.φ i) (O.final.δ i)
def lift' (O : Selection.Output K hL E η Q J h F₀ I) (i : ℕ) : Cell n → ℝ := O.final.F.sect (O.final.δ i)

theorem corrected (O : Selection.Output K hL E η Q J h F₀ I) {i : ℕ} (hi : i < O.final.p) :
    Lift L (dom K O.last) (n ^ᵣ (-(E.s₀ / 6))) (phi' O i) (lift' O i) ∧
      (∀ v ∉ O.last.X, ‖phi' O i v - O.final.φ i v‖ ≤ n ^ᵣ (-(E.s₀ / 6))) := by
  have hF : O.final.F = frame K O.last := O.frame_eq
  have hFL : O.final.F.L = L := by rw [hF, frame_L]
  have hFC : O.final.F.C = dom K O.last := by rw [hF, frame_C]
  obtain ⟨h1, h2, -⟩ := O.final.stage.corrected hi
  rw [hFL, hFC] at h1
  refine ⟨h1, fun v hv => h2 v ?_⟩
  rw [hF, frame_act, frame_sup]
  exact live_union.mpr hv

section
variable (H : Setting K E η Q J h) (W : Transfer.Output O f T ρ q)
include H W

/-- The hot letters are almost complete on the remaining domain. -/
theorem hot_rest : Hot L K.hot (rest O T) (n ^ᵣ (-(E.s₀ / 6))) := by
  have hη := H.margin
  have hη0 := H.eta
  have hn := H.large
  have hP := O.sizes
  refine (H.valid.isHot.mask O.last.R (O.last.X ∪ full L O.last.X T)).mono (fun e he => ?_) ?_
  · have h1 : e ∈ trim L (main K O.last) (full L O.last.X T) := by
      rw [trim_main]
      exact he
    exact mem_trim.mpr ⟨main_sub_dom (mem_trim.mp h1).1, (mem_trim.mp h1).2⟩
  · refine hn.le_add (a := -E.σ + η) (b := -0.5) (hn.absorb (by linarith [H.Q_large]) (by linarith)) ?_ (by expo E) (by expo E)
    have h1 : (#(O.last.X ∪ full L O.last.X T) : ℝ) ≤ n ^ᵣ 0.4 := by
      have h2 : (#(O.last.X ∪ full L O.last.X T) : ℝ) ≤ #O.last.X + #(full L O.last.X T) := by exact_mod_cast card_union_le _ _
      exact h2.trans (hn.le_add hP.card_X W.hole.few (by expo E) (by expo E))
    have h3 : (#O.last.R : ℝ) + #(O.last.X ∪ full L O.last.X T) * n ≤ n ^ᵣ 1.5 :=
      hn.le_add (a := 1.39) (b := 1.4) hP.card_R (hn.le_mul h1 hn.self.le hn.n_pos.le (by norm_num)) (by expo E) (by expo E)
    refine hn.le_div h3 (b := 2) ?_ (by norm_num)
    rw [hn.npow 2]
    push_cast
    exact le_rfl

/-- **The decomposition.** -/
theorem exists_split (hQ : 10 ^ 12 ≤ Q) (hm : n ≤ m) {θ : Phase n}
    (hθ : ∑ e ∈ rest O T, ‖cellSum (latin L) θ e‖ ^ 2 ≤ n ^ᵣ (1 + E.γ / 5)) :
    ∃ (Θ : Phase n) (y : Cell n → ℝ) (ξ : Letter n → ℝ),
      Split L T m q θ Θ y ξ (n ^ᵣ (-(E.s₀ / 6) + 2 * η)) (n ^ᵣ (-(E.s₀ / 7))) ∧
      ‖((∑ e, q e * y e : ℝ) : UnitAddCircle) - ∑ v, cap L T v • Θ v‖ ≤ n ^ᵣ (-1) := by
  have hη := H.margin
  have hη0 := H.eta
  have hn := H.large
  have hn0 := hn.n_pos
  obtain ⟨c, hc, hnear⟩ := O.closed (full L O.last.X T) W.few θ hθ
  set p := O.final.p with hp
  have hplen : (p : ℝ) ≤ n ^ᵣ (2 * η) := O.final.stage.length_power
  have hcabs : ∀ i, |(c i : ℝ)| ≤ 1 := fun i => by exact_mod_cast hc i
  have hFr : O.final.F = frame K O.last := O.frame_eq
  have hFL : O.final.F.L = L := by rw [hFr, frame_L]
  have hFC : O.final.F.C = dom K O.last := by rw [hFr, frame_C]
  have hsub : rest O T ⊆ dom K O.last := filter_subset _ _
  have hhot := hot_rest H W
  -- the cost of the difference
  have hcost1 : cost L (rest O T) θ ≤ n ^ᵣ (3 / 2 + E.γ / 10) := by
    refine le_of_sq_le_sq ((cost_sq_le _ _).trans ?_) (hn.pos _).le
    rw [hn.pow, hn.npow 2]
    exact hn.le_mul le_rfl hθ (sum_nonneg fun _ _ => sq_nonneg _) (by push_cast; linarith)
  have hword : ∀ (ψ : ℕ → Phase n) (z : ℕ → Cell n → ℝ), (∀ i < p, IsLift L (dom K O.last) (ψ i) (z i)) →
      IsLift L (dom K O.last) (word ψ p c) (∑ i ∈ range p, (c i : ℝ) • z i) := fun ψ z hz =>
    IsLift.comb (range p) (fun i hi => hz i (mem_range.mp hi)) c
  have hsmall : ∀ (z : ℕ → Cell n → ℝ) (r : ℝ), 0 ≤ r → (∀ i < p, ∀ e ∈ dom K O.last, |z i e| ≤ r) → ∀ e ∈ dom K O.last,
      |(∑ i ∈ range p, (c i : ℝ) • z i) e| ≤ n ^ᵣ (2 * η) * r := fun z r hr hz e he => by
    rw [Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range p, |((c i : ℝ) • z i) e| ≤ ∑ _i ∈ range p, r := sum_le_sum fun i hi => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hcabs i)).trans (hz i (mem_range.mp hi) e he)
      _ = p * r := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hplen hr
  have hcost2 : cost L (rest O T) (word O.final.φ p c) ≤ n ^ᵣ (2 - E.s₀ / 5 + 2 * η) := by
    have h1 := hword O.final.φ O.final.δ fun i hi => by
      have := O.final.stage.isLift i hi
      rwa [hFL, hFC] at this
    have h2 := hsmall O.final.δ (height E n) (hn.pos _).le fun i hi e he => (O.final.stage.chain.lift i hi).le e (by rw [hFC]; exact he)
    refine (h1.mono hsub).cost_le.trans ((norm₁_le_card (by have := hn.pos (2 * η); have := (hn.pos (-(E.s₀ / 5))).le; unfold height; positivity)
      fun e he => h2 e (hsub he)).trans ?_)
    rw [hn.npow 2, height, hn.mul, hn.mul]
    exact hn.mono (by push_cast; linarith)
  have hcost : cost L (rest O T) (θ - word O.final.φ p c) ≤ n ^ᵣ (-(E.s₀ / 6)) * n ^ 2 := by
    rw [← power_split hn]
    exact (cost_sub_le _ _ _).trans (hn.le_add hcost1 hcost2 (by expo E) (by expo E))
  have hδ : n ^ᵣ (-(E.s₀ / 6)) ≤ 1 / 10 ^ 12 := by
    rw [one_div]
    exact hn.le_inv_const hQ (by norm_num) (by expo E)
  obtain ⟨β, hβ, hβ2⟩ := hhot.near_improve hδ hcost hnear
  -- the word of the corrected phases
  set r := n ^ᵣ (-(E.s₀ / 6)) with hr
  have hr0 : 0 < r := hn.pos _
  set w := word (phi' O) p c with hw
  let Θ : Phase n := fun v => β v.1 + w v
  let y : Cell n → ℝ := ∑ i ∈ range p, (c i : ℝ) • lift' O i
  let ξ : Letter n → ℝ := fun v => rep (θ v - Θ v)
  have hqdom : ∀ e, q e ≠ 0 → e ∈ dom K O.last := fun e he => by
    by_contra h1
    exact he (W.off e fun h2 => h1 (hsub h2))
  have hcap : ∀ v, cap L T v ≠ 0 → v ∉ O.last.X := fun v hv hX => hv (by rw [Transfer.cap, W.hole.deg_X v hX])
  have hwdiff : ∀ v ∉ O.last.X, ‖w v - word O.final.φ p c v‖ ≤ n ^ᵣ (2 * η) * r := fun v hv => by
    have h1 : w v - word O.final.φ p c v = ∑ i ∈ range p, c i • (phi' O i v - O.final.φ i v) := by
      simp only [hw, word, Finset.sum_apply, Pi.smul_apply, smul_sub, sum_sub_distrib]
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range p, ‖c i • (phi' O i v - O.final.φ i v)‖ ≤ ∑ _i ∈ range p, r := sum_le_sum fun i hi => by
          refine (norm_zsmul_le (c i) _).trans ?_
          rw [Int.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hcabs i)).trans ((corrected O (mem_range.mp hi)).2 v hv)
      _ = p * r := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hplen hr0.le
  refine ⟨Θ, y, ξ, ⟨fun v _ => ?_, fun e he => ?_, fun e he => ?_, fun v => ?_, ?_⟩, ?_⟩
  · simp only [ξ, coe_rep]
    abel
  · have h1 := hword (phi' O) (lift' O) (fun i hi => .of_lift (corrected O hi).1) e (hqdom e he)
    have h2 := cell_add (L := L) (fun v => β v.1) w e
    rw [cell_gauge hβ, zero_add] at h2
    exact h1.trans h2.symm
  · refine (hsmall (lift' O) r hr0.le (fun i hi => (corrected O hi).1.le) e (hqdom e he)).trans_eq ?_
    rw [hr, hn.mul, add_comm]
  · simp only [ξ, abs_rep]
    exact norm_le_half _
  · have h1 : ∀ v, cap L T v ≠ 0 → ξ v ^ 2 ≤ 2 * ‖(θ - word O.final.φ p c) v - β v.1‖ ^ 2 + 2 * (n ^ᵣ (2 * η) * r) ^ 2 := fun v hv => by
      have h2 : θ v - Θ v = ((θ - word O.final.φ p c) v - β v.1) - (w v - word O.final.φ p c v) := by
        simp only [Θ, Pi.sub_apply]
        abel
      have h3 : |ξ v| ≤ ‖(θ - word O.final.φ p c) v - β v.1‖ + n ^ᵣ (2 * η) * r := by
        simp only [ξ, abs_rep]
        rw [h2]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (hwdiff v (hcap v hv)))
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h4
      nlinarith [sq_nonneg (‖(θ - word O.final.φ p c) v - β v.1‖ - n ^ᵣ (2 * η) * r)]
    have h2 : ∑ v with cap L T v ≠ 0, ξ v ^ 2 ≤ 2 * (hotC * r * n) + 2 * (3 * n * (n ^ᵣ (2 * η) * r) ^ 2) := by
      calc _ ≤ ∑ v with cap L T v ≠ 0, (2 * ‖(θ - word O.final.φ p c) v - β v.1‖ ^ 2 + 2 * (n ^ᵣ (2 * η) * r) ^ 2) :=
            sum_le_sum fun v hv => h1 v (mem_filter.mp hv).2
        _ ≤ ∑ v, (2 * ‖(θ - word O.final.φ p c) v - β v.1‖ ^ 2 + 2 * (n ^ᵣ (2 * η) * r) ^ 2) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = 2 * ∑ v, ‖(θ - word O.final.φ p c) v - β v.1‖ ^ 2 + 2 * (3 * n * (n ^ᵣ (2 * η) * r) ^ 2) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ _ := by linarith
    refine h2.trans ?_
    have h3 : 2 * (hotC * r) ≤ 1 / 2 * n ^ᵣ (-(E.s₀ / 7)) := by
      have := hn.absorb (C := 4 * 10 ^ 8) (a := -(E.s₀ / 6)) (b := -(E.s₀ / 7)) (by linarith) (by expo E)
      rw [hotC, hr]
      linarith
    have h4 : 2 * (3 * (n ^ᵣ (2 * η) * r) ^ 2) ≤ 1 / 2 * n ^ᵣ (-(E.s₀ / 7)) := by
      have := hn.absorb (C := 12) (a := 2 * (2 * η + -(E.s₀ / 6))) (b := -(E.s₀ / 7)) (by linarith) (by expo E)
      rw [hr, hn.mul, hn.pow]
      push_cast
      linarith
    have h5 : (n : ℝ) ≤ m := by exact_mod_cast hm
    have h6 := hn.pos (-(E.s₀ / 7))
    calc _ = (2 * (hotC * r) + 2 * (3 * (n ^ᵣ (2 * η) * r) ^ 2)) * n := by ring
      _ ≤ n ^ᵣ (-(E.s₀ / 7)) * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 h6.le
  · -- the congruence
    have h1 : ∑ v, cap L T v • Θ v = ∑ i ∈ range p, c i • ∑ v, cap L T v • phi' O i v := by
      have h2 : ∑ v : Letter n, cap L T v • β v.1 = 0 := by
        rw [Fintype.sum_prod_type]
        have h3 (i : Fin 3) : ∑ x : Fin n, cap L T (i, x) • β i = (2 * n - #T) • β i := by
          rw [← sum_smul]
          congr 1
          have h4 := sum_cap W.hole.deg_le i
          have h5 : ((∑ x, cap L T (i, x) : ℕ) : ℝ) + #T = 2 * n := by push_cast; linarith
          have h6 : (∑ x, cap L T (i, x)) + #T = 2 * n := by exact_mod_cast h5
          omega
        rw [sum_congr rfl fun i _ => h3 i, ← smul_sum, hβ, smul_zero]
      simp only [Θ, smul_add, sum_add_distrib]
      rw [h2, zero_add]
      simp only [hw, word, Finset.sum_apply, Pi.smul_apply, smul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => smul_comm _ _ _
    have h2 : ((∑ e, q e * y e : ℝ) : UnitAddCircle) = ∑ i ∈ range p, c i • ((∑ e, q e * lift' O i e : ℝ) : UnitAddCircle) := by
      have h3 : ∑ e, q e * y e = ∑ i ∈ range p, c i • ∑ e, q e * lift' O i e := by
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, zsmul_eq_mul]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by ring
      rw [h3, Transfer.coe_sum]
      exact sum_congr rfl fun i _ => AddCircle.coe_zsmul _
    rw [h1, h2, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _i ∈ range p, n ^ᵣ (-20) := sum_le_sum fun i hi => by
          rw [← smul_sub]
          refine (norm_zsmul_le (c i) _).trans ?_
          rw [Int.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hcabs i)).trans (W.phases i (mem_range.mp hi))
      _ = p * n ^ᵣ (-20) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := hn.le_mul hplen le_rfl (hn.pos _).le (by expo E)

end

end

end Duplex.Law
