module

public import Duplex.Law.Word

@[expose] public section

/-!
# The coherence of the law on the copies

The law on the copies satisfies `Coherent`, if it is `Regular`. The gap of the law is `lawGap`.
-/

namespace Duplex.Law
open Finset Function ProperPlex Duplex.Dense Duplex.Lattice Duplex.Closure Duplex.Transfer Duplex.Selection Duplex.Points Scales
open scoped ComplexConjugate

noncomputable section

/-- The spectral gap of the law on the copies: less than the one of the densities. -/
def lawGap : ℝ := refGap / 4

theorem lawGap_eq : lawGap = 1 / 40000 := by unfold lawGap refGap; norm_num

theorem lawGap_pos : 0 < lawGap := by rw [lawGap_eq]; norm_num

variable {n m : ℕ} {L : Square n} {K : Core L} {hL : Duplex.IsLatin L} {E : Exps} {η Q : ℝ} {J : ℕ} {h : Cell n → ℝ}
  {F₀ : Finset (Cell n)} {I : Finset (Letter n)} {O : Selection.Output K hL E η Q J h F₀ I} {f : Cell n} {T : Finset (Cell n)}
  {ρ q : Cell n → ℝ}

/-- A point of `Peak` has a small deficit. -/
theorem high_of_peak {μ : Triple m → ℝ} {g t lam : ℝ} {u : Vect m} (hm : 0 < m) (ht0 : 0 < t) (ht : t ≤ g / 100)
    (hP : Peak t μ u lam) : High g μ u lam where
  unit := hP.1.1
  value := stationary_value hm hP.1
  deficit := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h1 : ∀ i, 1 - ((∑ a, ‖u i a‖) / m) ^ 2 ≤ t ^ 2 := fun i => by
      have h2 : 1 - t ^ 2 ≤ ((∑ a, ‖u i a‖) / m) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        exact hP.2.2 i
      linarith
    have h2 : Gains.deficit u ≤ ∑ _i : Fin 3, t ^ 2 := sum_le_sum fun i _ => h1 i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : t ^ 2 ≤ (g / 100) ^ 2 := pow_le_pow_left₀ ht0.le ht 2
    push_cast at h2
    nlinarith

section
variable (H : Setting K E η Q J h) (W : Transfer.Output O f T ρ q) (ℓ : Lettering L T m)
include H W ℓ

/-- The number of copies. -/
theorem order_bounds : n ≤ m ∧ m ≤ 2 * n ∧ 0 < m := by
  have h1 := ℓ.order W.hole.deg_le
  have hη := H.margin
  have hn := H.large
  have h2 := W.hole.card.trans (hn.mono (show (0.45 : ℝ) ≤ 1 by norm_num))
  rw [← hn.self] at h2
  have h3 : (0 : ℝ) ≤ #T := Nat.cast_nonneg _
  have h4 : (n : ℝ) ≤ m := by linarith
  have h5 : (m : ℝ) ≤ 2 * n := by linarith
  have h6 : n ≤ m := by exact_mod_cast h4
  exact ⟨h6, by exact_mod_cast h5, hn.one.trans h6⟩

theorem log_order : Real.log m ≤ n ^ᵣ η := by
  obtain ⟨h1, h2, h3⟩ := order_bounds H W ℓ
  have hn := H.large
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr h3
  have h4 : (m : ℝ) ≤ 2 * n := by exact_mod_cast h2
  have h5 := Real.log_le_log hm' h4
  rw [Real.log_mul (by norm_num) hn.n_pos.ne'] at h5
  have h6 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith [hn.log]

/-- The quadratic cost of the phases of a stationary point, with the weights. -/
theorem phases_cost (hm : 0 < m) {g J' lam : ℝ} {u : Vect m} (hR : Regular g J' (ℓ.law q).weight) (hg : 0 < g) (hg1 : g ≤ 1)
    (hs : Stationary (ℓ.law q).weight u lam) (hu : High g (ℓ.law q).weight u lam) :
    ∑ e, q e * ‖cellSum (latin L) (ℓ.phases hm u) e‖ ^ 2 ≤ 25 / g * (m * (1 - lam)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h0 := W.nonneg H
  have hsup := supported_of_sum h0 W.sum
  set θ := ℓ.phases hm u
  have h1 := ℓ.sum_weight_real hm hsup fun x => 1 - (∏ i, wave (θ (i, x i))).re
  have h2 : ∑ e, (ℓ.law q).weight e * (1 - (∏ i, wave (θ (i, ℓ.vals e i))).re) = ∑ e, (ℓ.law q).weight e * (1 - (turn u e).re) := by
    refine sum_congr rfl fun e _ => ?_
    congr 3
    refine prod_congr rfl fun i _ => ?_
    rw [ℓ.vals_eq, ℓ.wave_phaseOf hm (φ := spin u) fun _ _ => Words.norm_phase _, spin, ℓ.stationary_copy hm hs (ℓ.letter_rep hm i _)]
    rfl
  rw [h2] at h1
  have h3 := hu.turn_le hm hR hg hg1
  rw [h1, div_le_iff₀ hm'] at h3
  have h4 : ∀ c, q c * ‖cellSum (latin L) θ c‖ ^ 2 ≤ 1 / 8 * (q c * (1 - (∏ i, wave (θ (i, labels L c i))).re)) := fun c => by
    rw [← wave_cell]
    have h5 := near_wave (cellSum (latin L) θ c)
    have h6 := one_sub_re _ (wave_norm (cellSum (latin L) θ c))
    have h7 := pow_le_pow_left₀ (by positivity) h5 2
    have h8 : ‖cellSum (latin L) θ c‖ ^ 2 ≤ 1 / 8 * (1 - (wave (cellSum (latin L) θ c)).re) := by nlinarith
    have h9 := mul_le_mul_of_nonneg_left h8 (h0 c)
    linarith
  refine (sum_le_sum fun c _ => h4 c).trans ?_
  rw [← mul_sum]
  have h5 : 25 / g * (m * (1 - lam)) = 1 / 8 * (200 / g * (1 - lam) * m) := by ring
  rw [h5]
  linarith

/-- **The coherence.** -/
theorem law_coherent {t δ : ℝ} (ht0 : 0 < t) (ht : t ≤ lawGap / 100) (hδ : 0 < δ) (hQ : 10 ^ 22 ≤ Q) (hQδ : 36 / δ ≤ Q)
    (hR : Regular lawGap (n ^ᵣ (23 * E.l)) (ℓ.law q).weight) : Coherent t δ (ℓ.law q).weight := by
  intro u lam hP
  obtain ⟨hnm, hm2, hm⟩ := order_bounds H W ℓ
  have hη := H.margin
  have hη0 := H.eta
  have hn := H.large
  have hn0 := hn.n_pos
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hu := high_of_peak hm ht0 ht hP
  have hs := hP.1
  have hg := lawGap_pos
  have hg1 : lawGap ≤ 1 := by rw [lawGap_eq]; norm_num
  have hJ : 1 ≤ n ^ᵣ (23 * E.l) := hn.one_le_pow (by expo E)
  have h0 := W.nonneg H
  set τ := 1 - lam with hτ
  have hτ0 : 0 ≤ τ := hu.tau_nonneg hm hR hg hg1
  have hmτ : m * τ ≤ 30 * n ^ᵣ η := hP.2.1.trans (by linarith [log_order H W ℓ])
  have hmτ0 : 0 ≤ m * τ := by positivity
  have hτ1 : τ ≤ 30 * n ^ᵣ (-1 + η) := by
    have h1 : n * τ ≤ 30 * n ^ᵣ η := (mul_le_mul_of_nonneg_right hnm' hτ0).trans hmτ
    have h2 : n ^ᵣ η = n * n ^ᵣ (-1 + η) := by
      nth_rw 2 [hn.self]
      rw [hn.mul]
      congr 1
      ring
    rw [h2] at h1
    have h3 : n * τ ≤ n * (30 * n ^ᵣ (-1 + η)) := by linarith
    exact le_of_mul_le_mul_left h3 hn0
  -- the cost
  set M := n ^ᵣ (2 * η) with hM
  have hcost : ∑ e, q e * ‖cellSum (latin L) (ℓ.phases hm u) e‖ ^ 2 ≤ M := by
    refine (phases_cost H W ℓ hm hR hg hg1 hs hu).trans ?_
    rw [lawGap_eq]
    have := hn.absorb (C := 3 * 10 ^ 7) (a := η) (b := 2 * η) (by linarith) (by linarith)
    linarith
  have hcost2 : ∑ e ∈ rest O T, ‖cellSum (latin L) (ℓ.phases hm u) e‖ ^ 2 ≤ n ^ᵣ (1 + E.γ / 5) := by
    have h1 : n ^ᵣ (-1 - 9 * E.l) * ∑ e ∈ rest O T, ‖cellSum (latin L) (ℓ.phases hm u) e‖ ^ 2 ≤ M := by
      refine le_trans ?_ hcost
      rw [mul_sum]
      refine (sum_le_sum fun e he => mul_le_mul_of_nonneg_right (W.ge e he) (sq_nonneg _)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => mul_nonneg (h0 e) (sq_nonneg _)
    rw [← le_div_iff₀' (hn.pos _), hM, hn.div] at h1
    exact h1.trans (hn.mono (by expo E))
  obtain ⟨Θ, y, ξ, S, hcong⟩ := exists_split H W (by linarith) hnm hcost2
  -- the sizes
  set ε := n ^ᵣ (-(E.s₀ / 15)) with hε
  set κ := n ^ᵣ (-(E.s₀ / 16)) with hκ
  have hε0 : 0 < ε := hn.pos _
  have hε1 : ε ≤ 1 := hn.pow_le_one (by expo E)
  have hκ0 : 0 < κ := hn.pos _
  have hJτ : n ^ᵣ (23 * E.l) * τ ≤ 30 * n ^ᵣ (-(1 / 2)) := by
    refine (mul_le_mul_of_nonneg_left hτ1 (hn.pos _).le).trans ?_
    rw [mul_left_comm, hn.mul]
    exact mul_le_mul_of_nonneg_left (hn.mono (by expo E)) (by norm_num)
  have ht' : Tight lawGap (n ^ᵣ (23 * E.l)) lam := by
    have h1 : n ^ᵣ (-(1 / 2)) ≤ 1 / 10 ^ 22 := by
      rw [one_div (10 ^ 22 : ℝ)]
      exact hn.le_inv_const hQ (by norm_num) (by expo E)
    change n ^ᵣ (23 * E.l) * (816 / lawGap * τ) ≤ _
    rw [lawGap_eq, show (816 : ℝ) / (1 / 40000) = 32640000 by norm_num, mul_left_comm]
    linarith
  have hε2 : n ^ᵣ (23 * E.l) * (16 / lawGap * (1 - lam) + 256 * n ^ᵣ (-(E.s₀ / 7))) ≤ ε ^ 2 := by
    have h4 : ε ^ 2 = n ^ᵣ (-(2 * E.s₀ / 15)) := by
      rw [hε, hn.pow]
      congr 1
      push_cast
      ring
    rw [h4]
    have h1 := hn.absorb (C := 4 * 10 ^ 7) (a := -(1 / 2)) (b := -(2 * E.s₀ / 15)) (by linarith) (by expo E)
    have h2 := hn.absorb (C := 512) (a := 23 * E.l + -(E.s₀ / 7)) (b := -(2 * E.s₀ / 15)) (by linarith) (by expo E)
    rw [← hn.mul] at h2
    rw [lawGap_eq]
    change n ^ᵣ (23 * E.l) * (16 / (1 / 40000) * τ + 256 * n ^ᵣ (-(E.s₀ / 7))) ≤ _
    have h3 : n ^ᵣ (23 * E.l) * (16 / (1 / 40000) * τ + 256 * n ^ᵣ (-(E.s₀ / 7))) =
        640000 * (n ^ᵣ (23 * E.l) * τ) + 256 * (n ^ᵣ (23 * E.l) * n ^ᵣ (-(E.s₀ / 7))) := by ring
    rw [h3]
    linarith [hn.pos (-(2 * E.s₀ / 15))]
  have hκ2 : 8 * n ^ᵣ (-(E.s₀ / 6) + 2 * η) + 3 * ε + 2 * τ ≤ κ := by
    have h1 := hn.absorb (C := 24) (a := -(E.s₀ / 6) + 2 * η) (b := -(E.s₀ / 16)) (by linarith) (by expo E)
    have h2 := hn.absorb (C := 9) (a := -(E.s₀ / 15)) (b := -(E.s₀ / 16)) (by linarith) (by expo E)
    have h3 := hn.absorb (C := 180) (a := -1 + η) (b := -(E.s₀ / 16)) (by linarith) (by expo E)
    linarith
  have hA : ∀ i a, |‖u i a‖ - 1| ≤ κ ∧ |ξ (i, ℓ.letter i a)| ≤ κ := fun i a => by
    obtain ⟨h1, h2⟩ := ℓ.uniform_split hR hg hg1 hJ hs hu S ht' hε2 hε0 hε1 (hn.pos _).le i a
    exact ⟨h1.trans hκ2, h2.trans hκ2⟩
  set V := n ^ᵣ (-(E.s₀ / 17)) with hVd
  have hV : ∑ i, ∑ a, (‖u i a‖ - 1) ^ 2 ≤ V := by
    have h1 := dev_sum hm hR hg hg1 hJ hs hu ht'
    have h2 : ∑ i, ∑ a, (‖u i a‖ - 1) ^ 2 ≤ κ * ∑ v, |dev u v| := by
      rw [← Fintype.sum_prod_type' (f := fun i a => (‖u i a‖ - 1) ^ 2), mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (hA v.1 v.2).1 (abs_nonneg _)
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 hκ0.le).trans ?_)
    have h3 : n ^ᵣ (23 * E.l) * (m * (1 - lam)) ≤ 30 * n ^ᵣ (23 * E.l + η) := by
      refine (mul_le_mul_of_nonneg_left hmτ (hn.pos _).le).trans_eq ?_
      rw [← hn.mul]
      ring
    have h4 := hn.absorb (C := 10 ^ 16) (a := -(E.s₀ / 16) + (23 * E.l + η)) (b := -(E.s₀ / 17)) (by linarith) (by expo E)
    rw [← hn.mul, ← hκ] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 hκ0.le
    have h6 := mul_pos hκ0 (hn.pos (23 * E.l + η))
    rw [lawGap_eq]
    linarith
  set ω := n ^ᵣ (-(E.s₀ / 40)) with hω
  have hVM : 4 * V * M ≤ ω ^ 2 := by
    rw [hω, hn.pow, mul_assoc, hVd, hM, hn.mul]
    exact hn.absorb (by linarith) (by expo E)
  have hκ3 : κ ≤ 1 / 100 := by
    rw [one_div]
    exact hn.le_inv_const (by linarith) (by norm_num) (by expo E)
  obtain ⟨h1, h2⟩ := ℓ.coherent_of_split h0 W.sum hs S hκ3 (by linarith [hn.pos (-(E.s₀ / 6) + 2 * η)]) hA hcost hV hcong
    (hn.pos _).le hVM
  have hωδ : 36 * ω ≤ δ := by
    have h3 := hn.le_inv_const (C := 36 / δ) (a := -(E.s₀ / 40)) hQδ (by positivity) (by expo E)
    rw [inv_div, le_div_iff₀ (by norm_num)] at h3
    linarith
  have hκω : κ ≤ ω := hn.mono (by expo E)
  have hVω : V ≤ ω := hn.mono (by expo E)
  refine ⟨h1.trans ?_, fun i a => (hA i a).1.trans (by linarith [hn.pos (-(E.s₀ / 40))]), fun e he => (h2 e he).trans (by linarith)⟩
  have h3 : n ^ᵣ (-1) ≤ ω := hn.mono (by expo E)
  have h4 : 160 * κ * M ≤ ω := by
    rw [mul_assoc, hκ, hM, hn.mul]
    exact hn.absorb (by linarith) (by expo E)
  linarith

end

end

end Duplex.Law
