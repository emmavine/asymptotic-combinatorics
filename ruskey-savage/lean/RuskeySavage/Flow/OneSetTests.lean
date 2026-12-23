module

public import RuskeySavage.Flow.LineEstimate
public import RuskeySavage.Flow.Assembly

@[expose] public section

/-!
# The lemma on the cut tests: one predictable set
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Filter Topology

variable {n : ℕ} {B₀ c C : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {k : V n → ℝ}
  {x Y : Sym2 (V n) → ℝ} {BB : Finset (Sym2 (V n))} {μ : FinDist (DrawState n)}

/-- The degree of `v` in `G` is deterministic unless `r_v ≥ q`. -/
lemma r_large_or_forced (hq : qP n ≤ 1 / 10000) (hn : 1 ≤ n) (hL : LawCore c C M k x Y BB μ)
    (hD : DrawData B₀ M o k x Y BB) (v : V n) :
    qP n ≤ wdeg Y v ∨ ∀ ω ∈ μ.supp, (deg ω.1 v : ℝ) = wdeg x v := by
  have hq0 := qP_pos n
  have hδ := deltaP_pos hn
  have hδq := delta_le_q hn
  have hw : wP n = 1 - 10 * deltaP n := rfl
  have hw0 : 0 ≤ wP n := by rw [hw]; linarith
  have hw1 : wP n ≤ 1 := by rw [hw]; linarith
  have hx0 : 0 ≤ wdeg x v := hD.x_weight.wdeg_nonneg v
  have hwx : wP n * wdeg x v ≤ wdeg x v := mul_le_of_le_one_left hx0 hw1
  have hr : wdeg Y v = bdem M v - wP n * wdeg x v := hD.Y_deg v
  have hb2 : bdem M v ≤ 2 := by unfold bdem; omega
  have hb1 : 1 ≤ bdem M v := by
    by_contra h
    have h0 : bdem M v = 0 := by omega
    have h1 := hD.Y_low v
    rw [hr, h0, Nat.cast_zero, zero_sub] at h1
    have : 0 ≤ wP n * wdeg x v := mul_nonneg hw0 hx0
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, wdeg x v = m * qP n := by
    choose j hj using hD.x_grid
    exact ⟨∑ u, j s(v, u), by
      unfold wdeg
      rw [Nat.cast_sum, sum_mul]
      exact sum_congr rfl fun u _ => hj _⟩
  have hb12 : bdem M v = 1 ∨ bdem M v = 2 := by omega
  rcases hb12 with hb | hb
  · have hxle : wdeg x v ≤ 1 := by
      refine hD.x_covered v fun h => ?_
      have h0 : deg M v = 0 := (mem_filter.1 h).2
      unfold bdem at hb; omega
    rcases hxle.lt_or_eq with h | h
    · left
      have hK : (0 : ℝ) < KP n := KP_pos n
      have hmK : m < KP n := by
        have h' : (m : ℝ) / KP n < 1 := by
          rw [div_eq_mul_one_div]; rw [hm] at h; exact h
        rw [div_lt_one hK] at h'
        exact_mod_cast h'
      have hx1 : wdeg x v ≤ 1 - qP n := by
        have h' : (m : ℝ) + 1 ≤ KP n := by exact_mod_cast hmK
        have := mul_le_mul_of_nonneg_right h' hq0.le
        have e : (KP n : ℝ) * qP n = 1 := by unfold qP; rw [mul_one_div, div_self hK.ne']
        rw [hm]; nlinarith
      rw [hr, hb, Nat.cast_one]
      linarith
    · right
      intro ω hω
      rw [deg_forced hL hD hω hb h, h, Nat.cast_one]
  · left
    have h0 : deg M v = 0 := by unfold bdem at hb; omega
    have hhole : v ∈ holes M := mem_filter.2 ⟨mem_univ _, h0⟩
    have hx1 := hD.x_hole v hhole
    rw [hr, hb]
    push_cast
    linarith

lemma ell_sub_one {G : Finset (Sym2 (V n))} (hr : ∀ v, 0 < wdeg Y v)
    (hD : DrawData B₀ M o k x Y BB) (u : V n) :
    ellOf M G Y u - 1 = -wP n * ((deg G u : ℝ) - wdeg x u) / wdeg Y u := by
  have h := (hr u).ne'
  unfold ellOf dOf
  rw [div_sub_one h]
  congr 1
  rw [hD.Y_deg u]; ring

/-- **The line estimate** on a separated set of positions. -/
lemma line_estimate (hq : qP n ≤ 1 / 10000) (hn : 1 ≤ n) (hL : LawCore c C M k x Y BB μ)
    (hD : DrawData B₀ M o k x Y BB) (b : V n → ℝ) (hb : ∀ u, |b u| ≤ 1) (I : Finset (V n))
    (hI : Sep I) :
    μ.prob (fun ω => ∀ v ∈ I, qP n / 8 < |pw Y (fun u => (ellOf M ω.1 Y u - 1) * b u) v|) ≤
      Real.exp (-(I.card * ((qP n ^ 46)⁻¹ / 1024 - Real.log 2))) := by
  classical
  have hq0 := qP_pos n
  have hδ := deltaP_pos hn
  have hY := hD.Y_weight
  have hr : ∀ v, 0 < wdeg Y v := fun v => lt_of_lt_of_le (by positivity) (hD.Y_low v)
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · have h1 : μ.prob (fun ω => ∀ v ∈ (∅ : Finset (V n)),
        qP n / 8 < |pw Y (fun u => (ellOf M ω.1 Y u - 1) * b u) v|) ≤ 1 :=
      (prob_mono μ (B := fun _ => True) fun _ _ _ => trivial).trans_eq (prob_true μ)
    simpa using h1
  set q := qP n with hqq
  have hk : (0 : ℝ) < I.card := by exact_mod_cast card_pos.2 hIne
  set s : ℝ := I.card * q / 8 with hs
  set S : ℝ := 2 * I.card * q ^ 48 with hS
  have hS0 : 0 < S := by positivity
  set l : ℝ := s / (4 * S) with hl
  have hl0 : 0 ≤ l := by positivity
  set sg : Finset (V n) → V n → ℝ := fun T v => if v ∈ T then 1 else -1 with hsg
  set Z : Finset (V n) → DrawState n → ℝ := fun T ω =>
    ∑ v ∈ I, sg T v * pw Y (fun u => (ellOf M ω.1 Y u - 1) * b u) v with hZ
  have h1 : μ.prob (fun ω => ∀ v ∈ I, q / 8 < |pw Y (fun u => (ellOf M ω.1 Y u - 1) * b u) v|) ≤
      μ.prob (fun ω => ∃ T ∈ I.powerset, s < Z T ω) := by
    refine prob_mono μ fun ω _ h => ?_
    refine ⟨I.filter (fun v => 0 ≤ pw Y (fun u => (ellOf M ω.1 Y u - 1) * b u) v),
      mem_powerset.2 (filter_subset _ _), ?_⟩
    have h2 : ∑ v ∈ I, q / 8 < ∑ v ∈ I, |pw Y (fun u => (ellOf M ω.1 Y u - 1) * b u) v| :=
      sum_lt_sum_of_nonempty hIne h
    have h3 : Z (I.filter (fun v => 0 ≤ pw Y (fun u => (ellOf M ω.1 Y u - 1) * b u) v)) ω =
        ∑ v ∈ I, |pw Y (fun u => (ellOf M ω.1 Y u - 1) * b u) v| := by
      refine sum_congr rfl fun v hv => ?_
      simp only [hsg, mem_filter, hv, true_and]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h0)]
    rw [sum_const, nsmul_eq_mul] at h2
    have e : (I.card : ℝ) * (q / 8) = s := by rw [hs]; ring
    linarith
  -- one choice of signs
  have h5 : ∀ T ∈ I.powerset, μ.prob (fun ω => s < Z T ω) ≤
      Real.exp (-(I.card * ((q ^ 46)⁻¹ / 1024))) := by
    intro T _
    set a : V n → ℝ := fun u => if q ≤ wdeg Y u then
      -wP n * b u / wdeg Y u * ∑ v ∈ I, sg T v * walkOf Y v u else 0 with ha
    have hZa : ∀ ω ∈ μ.supp, Z T ω = ∑ u, a u * ((deg ω.1 u : ℝ) - wdeg x u) := by
      intro ω hω
      have e : Z T ω = ∑ u, (∑ v ∈ I, sg T v * walkOf Y v u) *
          ((ellOf M ω.1 Y u - 1) * b u) := by
        simp only [hZ, pw_apply, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      rw [e]
      refine sum_congr rfl fun u _ => ?_
      rw [ell_sub_one hr hD]
      simp only [ha]
      split_ifs with hu
      · ring
      · rcases r_large_or_forced hq hn hL hD u with h | h
        · exact absurd h hu
        rw [h ω hω, sub_self, mul_zero, zero_div, zero_mul, mul_zero, mul_zero]
    have hasq : ∑ u, a u ^ 2 ≤ S := by
      have hw : wP n ^ 2 ≤ 1 := by
        have hδ1 : 10 * deltaP n ≤ 1 := by
          have := delta_le_q hn
          rw [← hqq] at this
          linarith
        have e : wP n = 1 - 10 * deltaP n := rfl
        exact pow_le_one₀ (by rw [e]; linarith) (by rw [e]; linarith)
      have h6 : ∀ u, a u ^ 2 ≤ (q⁻¹) ^ 2 * ∑ v ∈ I, walkOf Y v u ^ 2 := by
        intro u
        have hsum0 : 0 ≤ ∑ v ∈ I, walkOf Y v u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        simp only [ha]
        split_ifs with hu
        swap
        · rw [zero_pow two_ne_zero]; exact mul_nonneg (sq_nonneg _) hsum0
        have h7 : (∑ v ∈ I, sg T v * walkOf Y v u) ^ 2 = ∑ v ∈ I, walkOf Y v u ^ 2 := by
          have hsq : ∀ v, (sg T v * walkOf Y v u) ^ 2 = walkOf Y v u ^ 2 := fun v => by
            simp only [hsg]; split_ifs <;> ring
          by_cases h8 : ∃ v ∈ I, walkOf Y v u ≠ 0
          · obtain ⟨v, hv, hne⟩ := h8
            have h9 : ∀ w ∈ I, w ≠ v → walkOf Y w u = 0 := by
              intro w hw hwv
              by_contra hne'
              have adj : ∀ z, walkOf Y z u ≠ 0 → (Q n).Adj z u := fun z hz =>
                adj_of_free (hY.mem_of_ne fun e => hz (by simp [walkOf, e]))
              have d1 : ∀ z, (Q n).Adj z u → hammingDist z u = 1 := fun z hz => by
                obtain ⟨i, hi⟩ := adj_iff_flip.1 hz
                have h3 : (RuskeySavage.ball z 1).card ≤ (n + 1) ^ 1 := card_ball_le z 1
                have h4 : hammingDist z (fl i z) = 1 := by
                  unfold hammingDist
                  have : (univ.filter fun k => z k ≠ fl i z k) = {i} := by
                    ext k
                    simp only [mem_filter, mem_univ, true_and, mem_singleton, fl, RuskeySavage.flip,
                      Function.update_apply]
                    by_cases hk : k = i
                    · subst hk; simp
                    · simp [hk]
                  rw [this, card_singleton]
                rw [hi]; exact h4
              have h10 := hammingDist_triangle_right w v u
              rw [d1 w (adj w hne'), d1 v (adj v hne)] at h10
              have := hI w hw v hv hwv
              omega
            rw [sum_eq_single_of_mem v hv (fun w hw hwv => by rw [h9 w hw hwv, mul_zero]),
              sum_eq_single_of_mem v hv (fun w hw hwv => by
                rw [h9 w hw hwv, zero_pow two_ne_zero]), hsq]
          · push Not at h8
            rw [sum_eq_zero (fun w hw => by rw [h8 w hw, mul_zero]),
              sum_eq_zero (fun w hw => by rw [h8 w hw, zero_pow two_ne_zero]),
              zero_pow two_ne_zero]
        have h11 : (-wP n * b u / wdeg Y u) ^ 2 ≤ (q⁻¹) ^ 2 := by
          have h12 : b u ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hb u)
          have h13 : (-wP n * b u) ^ 2 ≤ 1 := by
            rw [mul_pow, neg_sq]
            exact mul_le_one₀ hw (sq_nonneg _) h12
          rw [div_pow, inv_pow, ← one_div]
          exact div_le_div₀ zero_le_one h13 (by positivity) (pow_le_pow_left₀ hq0.le hu 2)
        rw [mul_pow, h7]
        exact mul_le_mul_of_nonneg_right h11 hsum0
      have h14 : ∑ v ∈ I, ∑ u, walkOf Y v u ^ 2 ≤ I.card * (2 * q ^ 50) := by
        rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul I _ _ fun v _ => ?_
        have h15 : ∀ u, walkOf Y v u ^ 2 ≤ (2 * q ^ 50) * walkOf Y v u := by
          intro u
          rw [sq]
          refine mul_le_mul_of_nonneg_right ?_ (walkOf_nn hY v u)
          unfold walkOf
          rw [div_le_iff₀ (hr v)]
          have h16 := hD.Y_quot v u
          rw [← hqq] at h16
          refine h16.trans ?_
          have := mul_le_mul_of_nonneg_left (hD.Y_high u)
            (mul_nonneg (pow_nonneg hq0.le 50) (hr v).le)
          nlinarith
        refine (sum_le_sum fun u _ => h15 u).trans ?_
        rw [← mul_sum]
        have h17 : ∑ u, walkOf Y v u = 1 := by
          simp only [walkOf, ← sum_div]
          exact div_self (hr v).ne'
        rw [h17, mul_one]
      refine (sum_le_sum fun u _ => h6 u).trans ?_
      rw [← mul_sum, sum_comm]
      refine (mul_le_mul_of_nonneg_left h14 (sq_nonneg _)).trans_eq ?_
      rw [hS]
      have e : q ^ 50 = q ^ 48 * q ^ 2 := by rw [← pow_add]
      rw [e, inv_pow]
      field_simp
    have h18 : expec μ (fun ω => Real.exp (l * Z T ω)) ≤ Real.exp (2 * (l ^ 2 * S)) := by
      have h19 := hL.subgauss (fun u => l * a u)
      have e : expec μ (fun ω => Real.exp (l * Z T ω)) =
          expec μ (fun ω => Real.exp (∑ v, l * a v * ((deg ω.1 v : ℝ) - wdeg x v))) := by
        unfold expec
        refine sum_congr rfl fun ω hω => ?_
        beta_reduce
        rw [hZa ω hω, mul_sum]
        congr 2
        exact sum_congr rfl fun u _ => by ring
      rw [e]
      refine h19.trans (Real.exp_le_exp.2 ?_)
      simp only [mul_pow, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hasq (sq_nonneg _)) zero_le_two
    refine (prob_tail μ (Z T) hl0 h18).trans (Real.exp_le_exp.2 ?_)
    have e : 2 * (l ^ 2 * S) - l * s = -(s ^ 2 / (8 * S)) := by
      rw [hl]; field_simp; ring
    have e2 : s ^ 2 / (8 * S) = I.card * ((q ^ 46)⁻¹ / 1024) := by
      rw [hs, hS]
      have e3 : q ^ 48 = q ^ 46 * q ^ 2 := by rw [← pow_add]
      rw [e3]; field_simp; ring
    rw [e, e2]
  refine h1.trans ((prob_exists_le μ _ _).trans ((sum_le_sum h5).trans_eq ?_))
  rw [sum_const, card_powerset, nsmul_eq_mul]
  have e : ((2 ^ I.card : ℕ) : ℝ) = Real.exp (I.card * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]; push_cast; rfl
  rw [e, ← Real.exp_add]
  congr 1; ring

end Combined.Flow
