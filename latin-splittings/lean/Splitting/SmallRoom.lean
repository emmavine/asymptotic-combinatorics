module

public import Splitting.Exact
public import Splitting.IntegerTest

@[expose] public section

/-! # The inequality when there is little room -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {n r ρ q w : ℕ} {X : Finset V} {G : Finset E}

/-- Coarse range of the average weight, from the exceptional sets alone. -/
theorem mean_coarse (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hG : G ⊆ active A X) :
    (∀ e ∈ active A X, 1 / 6 ≤ meanWeight A q w ρ G e ∧ meanWeight A q w ρ G e ≤ 3) ∧
    ∀ e ∉ active A X, meanWeight A q w ρ G e = 0 := by
  have hρ := hg.degree_pos hs.n_pos
  have hr := hs.large
  have h₁ := hg.degree_lo
  have total := card_sdiff_add_card_eq_card (subset_univ G)
  rw [card_univ] at total
  have big : w * G.card ≤ 3 * ρ ^ 2 := by
    have := hg.balance
    have := Nat.mul_le_mul_left w (show G.card ≤ Fintype.card E by omega)
    omega
  have low : ρ ^ 2 ≤ w * G.card := by
    have h₂ : w * (univ \ G).card ≤ ρ ^ 2 := by
      have h₃ : 27 * r ^ 25 ≤ n := hs.pow_budget (by omega) (by decide)
      calc
        _ ≤ 3 * (n * r ^ 25) := Nat.mul_le_mul hg.weight_hi hc.loss
        _ ≤ 3 * (3 * ρ * r ^ 25) := by gcongr
        _ = ρ * (9 * r ^ 25) := by ring
        _ ≤ ρ * ρ := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have h₄ := hg.balance
    rw [← total, Nat.mul_add] at h₄
    have h₅ : q * ρ ≤ ρ ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ hg.q_hi
    omega
  have bigR : (w : ℝ) * G.card ≤ 3 * (ρ : ℝ) ^ 2 := by exact_mod_cast big
  have lowR : (ρ : ℝ) ^ 2 ≤ w * G.card := by exact_mod_cast low
  have ρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have den : (0 : ℝ) < w * G.card := lt_of_lt_of_le (by positivity) lowR
  have value (e : E) : meanWeight A q w ρ G e = ρ * ((∑ v ∈ A e, (degree A G v : ℝ)) -
      if e ∈ G then (q : ℝ) else 0) / (w * G.card) := by
    rw [meanWeight, weight_eval, div_div]
    ring
  have deg_le (v : V) : (degree A G v : ℝ) ≤ ρ := by
    have := degree_loss hg.reg G v
    exact_mod_cast (show degree A G v ≤ ρ by omega)
  have deg_ge (v : V) (hv : v ∉ X) : 99 / 100 * (ρ : ℝ) ≤ degree A G v := by
    have h₂ := degree_loss hg.reg G v
    have h₃ := (Nat.mul_le_mul_left (star A v \ G).card
      (hr.trans (Nat.le_self_pow (by decide : 3 ≠ 0) r))).trans (hc.outside v hv)
    have h₄ : 99 * ρ ≤ 100 * degree A G v := by omega
    have h₅ : (99 : ℝ) * ρ ≤ 100 * degree A G v := by exact_mod_cast h₄
    linarith
  have qR : (q : ℝ) ≤ ρ := by exact_mod_cast hg.q_hi
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rw [value]
    have up : (∑ v ∈ A e, (degree A G v : ℝ)) ≤ 3 * ρ := by
      refine (sum_le_sum fun v _ => deg_le v).trans_eq ?_
      rw [sum_const, hg.three e, nsmul_eq_mul, Nat.cast_ofNat]
    have down : 1 / 2 * (ρ : ℝ) ≤ (∑ v ∈ A e, (degree A G v : ℝ)) -
        if e ∈ G then (q : ℝ) else 0 := by
      by_cases heG : e ∈ G
      · rw [if_pos heG]
        have : 3 * (99 / 100 * (ρ : ℝ)) ≤ ∑ v ∈ A e, (degree A G v : ℝ) := by
          refine le_trans (le_of_eq ?_) (sum_le_sum fun v hv =>
            deg_ge v (disjoint_left.mp (hc.avoid e heG) hv))
          rw [sum_const, hg.three e, nsmul_eq_mul, Nat.cast_ofNat]
        linarith
      · rw [if_neg heG, sub_zero]
        obtain ⟨v, hv, hx⟩ := not_subset.mp (mem_active.mp he)
        have := single_le_sum (f := fun v => (degree A G v : ℝ))
          (fun v _ => Nat.cast_nonneg _) hv
        have := deg_ge v hx
        linarith
    have up' : (∑ v ∈ A e, (degree A G v : ℝ)) - (if e ∈ G then (q : ℝ) else 0) ≤ 3 * ρ := by
      split_ifs <;> linarith
    constructor
    · rw [le_div_iff₀ den]
      have := mul_le_mul_of_nonneg_left down ρ0.le
      nlinarith
    · rw [div_le_iff₀ den]
      have := mul_le_mul_of_nonneg_left up' ρ0.le
      nlinarith
  · refine meanWeight_support (fun f hf e he => ?_) _ _ _ he
    have hs : A e ⊆ X := by simpa using he
    have hd := Disjoint.mono_right hs (hc.avoid f hf)
    have hn : f ≠ e := fun h => he (h ▸ hG hf)
    simp [weight, disjoint_iff_inter_eq_empty.mp hd, hn]

theorem small_room (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hG : G ⊆ active A X) {j : E → ℤ} {J : ℤ} (hstar : ∀ v, starSum A j v = J)
    (hj : ∀ e ∈ G, j e = 0) (b : V → ℝ) (hroom : room A X G j b * (r : ℝ) ^ 12 ≤ n) :
    (3 * ρ / w : ℝ) * J - ρ * ∑ v, b v ≤
      (∑ e ∈ G, -cellSum A b e) +
        (∑ e ∈ active A X \ G, max ((j e : ℝ) - cellSum A b e) 0) +
        1 / (2 * (r : ℝ) ^ 3) * room A X G j b := by
  classical
  by_contra! hlt
  set D := active A X
  set Y := room A X G j b with hY
  have hr : (1000 : ℝ) ≤ r := by exact_mod_cast hs.large
  have sG : 0 ≤ ∑ e ∈ G, |cellSum A b e| := sum_nonneg fun _ _ => abs_nonneg _
  have sD : 0 ≤ ∑ e ∈ D \ G, max ((j e : ℝ) - cellSum A b e) 0 :=
    sum_nonneg fun _ _ => le_max_right _ _
  have Y0 : 0 ≤ Y := add_nonneg sG sD
  have hYe : Y = (∑ e ∈ G, |cellSum A b e|) +
    ∑ e ∈ D \ G, max ((j e : ℝ) - cellSum A b e) 0 := rfl
  have hGpos : 0 < G.card := lt_of_le_of_lt (Nat.zero_le _) (hg.many_retained hs hc.loss)
  obtain ⟨m₁, m₂⟩ := mean_coarse hs hg hc hG
  let M := meanWeight A q w ρ G
  have left : (3 * ρ / w : ℝ) * J - ρ * ∑ v, b v =
      ∑ e ∈ D, M e * ((j e : ℝ) - cellSum A b e) := by
    rw [← mean_remainder hg hGpos hstar hj, ← mean_potential hg hGpos b, ← sum_sub_distrib]
    rw [sum_subset (subset_univ D) fun e _ he => by
      change meanWeight A q w ρ G e * _ = 0
      rw [m₂ e he, zero_mul]]
    exact sum_congr rfl fun e _ => (mul_sub _ _ _).symm
  have margin : 0 ≤ 1 / (2 * (r : ℝ) ^ 3) * Y := by positivity
  rw [left, ← sum_sdiff hG] at hlt
  have g₁ : ∑ e ∈ G, M e * ((j e : ℝ) - cellSum A b e) ≤
      (∑ e ∈ G, -cellSum A b e) + 2 * ∑ e ∈ G, |cellSum A b e| := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    obtain ⟨l₁, l₂⟩ := m₁ e (hG he)
    change 1 / 6 ≤ M e at l₁
    change M e ≤ 3 at l₂
    rw [hj e he, Int.cast_zero, zero_sub]
    rcases le_total 0 (cellSum A b e) with h | h
    · rw [abs_of_nonneg h]
      nlinarith
    · rw [abs_of_nonpos h]
      nlinarith
  have g₂ : ∑ e ∈ D \ G, M e * ((j e : ℝ) - cellSum A b e) ≤
      4 * (∑ e ∈ D \ G, max ((j e : ℝ) - cellSum A b e) 0) -
        1 / 6 * ∑ e ∈ D \ G, |(j e : ℝ) - cellSum A b e| := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun e he => ?_
    obtain ⟨l₁, l₂⟩ := m₁ e (mem_sdiff.mp he).1
    change 1 / 6 ≤ M e at l₁
    change M e ≤ 3 at l₂
    rcases le_total 0 ((j e : ℝ) - cellSum A b e) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
      nlinarith
    · rw [max_eq_right h, abs_of_nonpos h]
      nlinarith
  have both : ∑ e ∈ D, |(j e : ℝ) - cellSum A b e| ≤ 19 * Y := by
    rw [← sum_sdiff hG]
    have : ∑ e ∈ G, |(j e : ℝ) - cellSum A b e| = ∑ e ∈ G, |cellSum A b e| :=
      sum_congr rfl fun e he => by rw [hj e he, Int.cast_zero, zero_sub, abs_neg]
    rw [this]
    linarith
  obtain ⟨β, hβ, hβsum⟩ := normalize hs hg hc b
  have hβY : ∑ e, |cellSum A β e| ≤ 2 * Y := by linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hs.n_pos
  have clear_sub (x : V) (hx : x ∈ X) : clear A X x ⊆ D := by
    intro e he
    obtain ⟨h₁, h₂⟩ := mem_filter.mp he
    refine mem_active.mpr fun hsub => ?_
    have : A e ⊆ {x} := fun v hv => mem_singleton.mpr (h₂ v hv (hsub hv))
    have := card_le_card this
    rw [hg.three e, card_singleton] at this
    omega
  have clear_card (x : V) : (n : ℝ) ≤ 4 * (clear A X x).card := by
    have h₁ := crossed_card hg X x
    have h₂ := card_sdiff_add_card_eq_card (show clear A X x ⊆ star A x from filter_subset _ _)
    rw [hg.reg x] at h₂
    have h₃ : X.card * 1000 ≤ n := by
      calc
        _ ≤ r ^ 24 * r := Nat.mul_le_mul hc.letters hs.large
        _ = r ^ 25 := by ring
        _ ≤ _ := hs.pow_le (by decide)
    have h₄ := hg.degree_lo
    have h₅ : 1000 ≤ n := hs.large.trans hs.r_le
    exact_mod_cast (show n ≤ 4 * (clear A X x).card by omega)
  have small : 10000 * Y ≤ n := by
    have : (1000 : ℝ) ^ 12 ≤ (r : ℝ) ^ 12 := pow_le_pow_left₀ (by norm_num) hr 12
    have := mul_le_mul_of_nonneg_left this Y0
    linarith
  -- nearest integral value at each reserved letter
  have pick (x : V) (hx : x ∈ X) : ∃ m : ℤ, |(b x - β x) - m| ≤ 1 / 12 := by
    have hsum : ∑ e ∈ clear A X x, |(b x - β x) - j e| ≤ 21 * Y := by
      have step (e : E) (he : e ∈ clear A X x) : |(b x - β x) - j e| ≤
          |(j e : ℝ) - cellSum A b e| + |cellSum A β e| := by
        obtain ⟨h₁, h₂⟩ := mem_filter.mp he
        have hb := normalize_cell (A := A) hβ e
        rw [sum_eq_single_of_mem x (mem_star.mp h₁) (fun v hv hne =>
          if_neg fun hvX => hne (h₂ v hv hvX)), if_pos hx] at hb
        have he' : (b x - β x) - j e = -((j e : ℝ) - cellSum A b e) - cellSum A β e := by
          linarith
        rw [he']
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_neg]
      refine (sum_le_sum step).trans ?_
      rw [sum_add_distrib]
      have h₁ := sum_le_sum_of_subset_of_nonneg (clear_sub x hx)
        (fun e _ _ => abs_nonneg ((j e : ℝ) - cellSum A b e))
      have h₂ := sum_le_sum_of_subset_of_nonneg (subset_univ (clear A X x))
        (fun e _ _ => abs_nonneg (cellSum A β e))
      linarith
    by_contra! hbad
    have h₁ : ∑ _e ∈ clear A X x, (1 / 12 : ℝ) ≤ ∑ e ∈ clear A X x, |(b x - β x) - j e| :=
      sum_le_sum fun e _ => (hbad (j e)).le
    rw [sum_const, nsmul_eq_mul] at h₁
    have h₂ := clear_card x
    nlinarith
  let m (x : V) : ℤ := if h : x ∈ X then Classical.choose (pick x h) else 0
  have hm (x : V) (hx : x ∈ X) : |(b x - β x) - m x| ≤ 1 / 12 := by
    simp only [m, hx, dif_pos]
    exact Classical.choose_spec (pick x hx)
  let Ξ := D.filter fun e => (j e : ℤ) ≠ ∑ x ∈ A e, m x
  have exact (e : E) (he : e ∈ D) (h : e ∉ Ξ) : (j e : ℝ) = cellSum A (fun x => (m x : ℝ)) e := by
    have : j e = ∑ x ∈ A e, m x := by
      by_contra hne
      exact h (mem_filter.mpr ⟨he, hne⟩)
    rw [this, cellSum, Int.cast_sum]
  have far (e : E) (he : e ∈ Ξ) :
      (3 / 4 : ℝ) ≤ |(j e : ℝ) - cellSum A b e| + |cellSum A β e| := by
    obtain ⟨_, hne⟩ := mem_filter.mp he
    have h₁ : (1 : ℝ) ≤ |(j e : ℝ) - ((∑ x ∈ A e, m x : ℤ) : ℝ)| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have h₂ : |∑ x ∈ A e, ((if x ∈ X then b x - β x else 0) - (m x : ℝ))| ≤ 1 / 4 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun _ => (1 / 12 : ℝ)) fun x _ => ?_).trans_eq ?_
      · by_cases hx : x ∈ X
        · rw [if_pos hx]
          exact hm x hx
        · rw [if_neg hx]
          simp [m, hx]
      · rw [sum_const, hg.three e, nsmul_eq_mul]
        norm_num
    have h₃ : (j e : ℝ) - ((∑ x ∈ A e, m x : ℤ) : ℝ) =
        ((j e : ℝ) - cellSum A b e) + cellSum A β e +
          ∑ x ∈ A e, ((if x ∈ X then b x - β x else 0) - (m x : ℝ)) := by
      rw [sum_sub_distrib, Int.cast_sum, normalize_cell (A := A) hβ e]
      ring
    rw [h₃] at h₁
    have h₄ := (abs_add_le (((j e : ℝ) - cellSum A b e) + cellSum A β e)
      (∑ x ∈ A e, ((if x ∈ X then b x - β x else 0) - (m x : ℝ))))
    have h₅ := abs_add_le ((j e : ℝ) - cellSum A b e) (cellSum A β e)
    linarith
  have count : (Ξ.card : ℝ) ≤ 28 * Y := by
    have h₁ := sum_le_sum far
    rw [sum_const, nsmul_eq_mul, sum_add_distrib] at h₁
    have h₂ := sum_le_sum_of_subset_of_nonneg (show Ξ ⊆ D from filter_subset _ _)
      (fun e _ _ => abs_nonneg ((j e : ℝ) - cellSum A b e))
    have h₃ := sum_le_sum_of_subset_of_nonneg (subset_univ Ξ)
      (fun e _ _ => abs_nonneg (cellSum A β e))
    linarith
  have hcard : Ξ.card * r ^ 8 ≤ n := by
    have h₁ : (Ξ.card : ℝ) * (r : ℝ) ^ 8 ≤ n := by
      have h₂ : 28 * (r : ℝ) ^ 8 ≤ (r : ℝ) ^ 12 := by
        have h₃ : (28 : ℝ) ≤ (r : ℝ) ^ 4 := by
          have := le_self_pow₀ (show (1 : ℝ) ≤ r by linarith) (show 4 ≠ 0 by decide)
          linarith
        calc
          _ ≤ (r : ℝ) ^ 4 * (r : ℝ) ^ 8 := mul_le_mul_of_nonneg_right h₃ (by positivity)
          _ = _ := by ring
      have h₄ := mul_le_mul_of_nonneg_right count (show 0 ≤ (r : ℝ) ^ 8 by positivity)
      have h₅ := mul_le_mul_of_nonneg_left h₂ Y0
      linarith
    exact_mod_cast h₁
  have := absorbs_of_exact hs hg hc hG hstar hj (β₀ := fun x => (m x : ℝ))
    (fun v hv => by simp [m, hv]) Ξ (fun e he _ h => exact e he h) hcard b
  exact absurd this (not_le.mpr (by rw [left, ← sum_sdiff hG]; exact hlt))

end Splitting

end
