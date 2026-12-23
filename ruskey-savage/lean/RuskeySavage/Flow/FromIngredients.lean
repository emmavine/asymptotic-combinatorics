module

public import RuskeySavage.Flow.Conclusion

@[expose] public section

/-!
# The flow theorem, from its three ingredients

`StepNets`, `StepCutTests` and `ToolSparse` imply `StepFlow`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Filter Topology

set_option maxHeartbeats 2000000 in
/-- **The flow theorem** follows from the lemma on scattered vertices, the representatives lemma and the lemma on the
cut tests. -/
theorem stepFlow_of (hNets : StepNets) (hTests : StepCutTests) (hSparse : ToolSparse) :
    StepFlow := by
  classical
  intro B₀ c C hB hc hC
  set C₀ : ℝ := 4 * (10 + B₀ + 30) + 1 with hC₀
  have hC₀0 : 0 < C₀ := by rw [hC₀]; linarith
  have hC₀' : 4 * (10 + B₀ + 30) < C₀ := by rw [hC₀]; linarith
  obtain ⟨v, hv, n₁, h₁⟩ := hTests B₀ c C hB hc hC C₀ C₀ hC₀' hC₀'
  obtain ⟨n₂, h₂⟩ := hNets B₀ C₀ hB hC₀0
  obtain ⟨n₃, h₃⟩ := hSparse 4 (by norm_num)
  obtain ⟨n₄, h₄⟩ := hSparse (B₀ + C₀ + 2) (by linarith)
  obtain ⟨n₅, h₅⟩ := exists_forall_ge (eventually_large B₀ C₀ C)
  refine ⟨v, hv, max n₁ (max n₂ (max n₃ (max n₄ n₅))), ?_⟩
  intro n hn M o k x Y BB hD μ hμ
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hn
  have hL := h₅ n hn5
  obtain ⟨Pj, hPj⟩ := h₂ n hn2 M o k x Y BB hD
  have h1le : ∀ i : ℕ, (1 : ℝ) ≤ 2 ^ i := fun i => one_le_pow₀ (by norm_num)
  choose FD WD hN using fun i : ℕ => hPj (2 ^ i) (h1le i)
  refine (prob_mono μ ?_).trans (h₁ n hn1 M o k x Y BB Pj FD WD μ hD hN hμ)
  intro ω hω hbad hgood
  refine hbad ?_
  obtain ⟨hZ, hT⟩ := hgood
  have hn1000 := hL.n1000
  have h1n : 1 ≤ n := le_trans (by norm_num) hn1000
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn1000
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ := deltaP_pos h1n
  have hq0 := qP_pos n
  have hdeg := degrees (c := c) (C := C) hn1000 hL.qsmall hμ hD hω
  set G := ω.1 with hG
  set J := chords M G ω.2 with hJd
  set d := dOf M G with hdd
  set r := wdeg Y with hrr
  set α : ℝ := (n : ℝ) ^ (-20 : ℝ) with hα
  set e : V n → ℝ := fun v => d v - α * r v with he
  have hα0 : 0 < α := Real.rpow_pos_of_pos hn0 _
  have hY := hD.Y_weight
  have hGfree : G ⊆ freeE M := fun a ha =>
    hD.x_weight.mem_of_ne (mem_wsupp.1 (hμ.sub ω hω ha))
  have hM1 : ∀ v, deg M v ≤ 1 := hD.maximal.1.2
  have hJ : ∀ v, deg J v ≤ 1 := by
    refine chords_matching (fun v => ?_) (fun a ha => ?_)
    · have h1 : deg (M ∪ G) v ≤ deg M v + deg G v := by
        unfold deg; rw [filter_union]; exact card_union_le _ _
      have h2 := hμ.deg_le ω hω v
      have h3 := hM1 v
      unfold bdem at h2; rw [← hG] at h2; omega
    · have hadj : a ∈ (Q n).edgeSet := by
        rcases mem_union.1 ha with h | h
        exacts [hD.maximal.1.1 a h, (mem_freeE.1 (hGfree h)).1]
      exact (Q n).not_isDiag_of_mem_edgeSet hadj
  have hd0 : ∀ v, 0 < d v := fun v => lt_of_lt_of_le (by positivity) (hdeg.d_low v)
  have hr0 : ∀ v, 0 ≤ r v := fun v => hY.wdeg_nonneg v
  have hαδ : α ≤ deltaP n / 20 := hL.alpha_delta
  have hsgn : ∀ u v, s(u, v) ∈ freeE M → sgn u = -sgn v := fun u v h =>
    sgn_adj (adj_of_free h)
  have hsr : ∑ v, sgn v * r v = 0 := signed_sum_wdeg hY hsgn
  have hsx : ∑ v, sgn v * wdeg x v = 0 := signed_sum_wdeg hD.x_weight hsgn
  have hsg : ∑ v, sgn v * (deg G v : ℝ) = 0 := by
    have hw : IsWeight (freeE M) (indic G) := ⟨fun a => by unfold indic; split_ifs <;> norm_num,
      fun a ha => if_neg fun h => ha (hGfree h)⟩
    have := signed_sum_wdeg hw hsgn
    simpa only [wdeg_indic] using this
  have hsb : ∑ v, sgn v * (bdem M v : ℝ) = 0 := by
    have h1 : ∀ v, sgn v * (bdem M v : ℝ) = sgn v * r v + wP n * (sgn v * wdeg x v) := fun v => by
      rw [hrr, hD.Y_deg v]; ring
    simp only [h1, sum_add_distrib, ← mul_sum, hsr, hsx, mul_zero, add_zero]
  have hbal : ∑ v, sgn v * e v = 0 := by
    have h1 : ∀ v, sgn v * e v =
        sgn v * (bdem M v : ℝ) - wP n * (sgn v * (deg G v : ℝ)) - α * (sgn v * r v) := fun v => by
      simp only [he, hdd, dOf]; ring
    simp only [h1, sum_sub_distrib, ← mul_sum, hsb, hsg, hsr, mul_zero, sub_zero]
  have he_low : ∀ v, 99 / 100 * d v ≤ e v := fun v => by
    have h1 : α * r v ≤ α * 2 := mul_le_mul_of_nonneg_left (hdeg.r_high v) hα0.le
    have h2 := hdeg.d_low v
    rw [← hdd] at h2
    simp only [he]; linarith
  have he_high : ∀ v, e v ≤ d v := fun v => by
    have := mul_nonneg hα0.le (hr0 v)
    simp only [he]; linarith
  have he0 : ∀ v, 0 ≤ e v := fun v => le_trans (by have := hd0 v; positivity) (he_low v)
  have hcap := capOf_isWeight (M := M) (J := J) (fun v => (hd0 v).le) h1n
  -- the cut criterion holds
  have hcut : ∀ I : Finset (V n), ∑ v ∈ I, e v - (∑ v, e v) / 2 ≤ massIn (capOf M J d) I := by
    by_contra hcon
    push Not at hcon
    obtain ⟨I₀, hI₀⟩ := hcon
    obtain ⟨I, -, hmax⟩ := exists_max_image univ
      (fun I => muOf e I - massIn (capOf M J d) I) ⟨∅, mem_univ _⟩
    have hob : Obstruction M G J Y e I := by
      refine ⟨he_low, he_high, hbal, ?_, fun I' => hmax I' (mem_univ _)⟩
      have h1 := hmax I₀ (mem_univ _)
      have h2 : massIn (capOf M J d) I₀ < muOf e I₀ := hI₀
      show massIn (capOf M J d) I < muOf e I
      linarith
    -- best cost
    obtain ⟨S, -, hmin⟩ := exists_min_image univ
      (fun S => cutE Y S + ∑ v ∈ symmDiff I S, d v) ⟨∅, mem_univ _⟩
    set Θ := cutE Y S + ∑ v ∈ symmDiff I S, d v with hΘ
    have hΘbig : (n : ℝ) ^ C₀ < Θ :=
      theta_large hL hB hC₀0 (h₄ n hn4) hD.maximal hD.inCase hY hD.Y_floor hdeg.d_low
        hdeg.d_high hob hJ S
    have hΘtop : Θ ≤ 2 ^ n := by
      have h1 := hmin I (mem_univ _)
      rw [symmDiff_self, bot_eq_empty, sum_empty, add_zero] at h1
      exact h1.trans (cutE_le_total hY hdeg.r_high I)
    have hΘ1 : 1 < Θ := lt_of_le_of_lt
      (Real.one_le_rpow (by linarith) hC₀0.le) hΘbig
    have hex : ∃ i : ℕ, Θ ≤ 2 ^ i := ⟨n, hΘtop⟩
    set i := Nat.find hex with hi
    have hΘD : Θ ≤ 2 ^ i := Nat.find_spec hex
    have hi0 : i ≠ 0 := by
      intro h
      rw [h, pow_zero] at hΘD
      linarith
    have hDΘ : (2 : ℝ) ^ i / 2 < Θ := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have h1 := Nat.find_min hex (show j < Nat.find hex by omega)
      rw [hj, pow_succ, mul_div_assoc, div_self two_ne_zero, mul_one]
      exact not_le.1 h1
    have hD0 : (0 : ℝ) < 2 ^ i := by positivity
    have hDn : (n : ℝ) ^ (-(10 : ℝ)) * 2 ^ i ≤ 2 ^ i / 1000000 := by
      have h1 : (n : ℝ) ^ (-(10 : ℝ)) ≤ 1 / 1000000 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hL.small10
      have := mul_le_mul_of_nonneg_right h1 hD0.le
      linarith
    have hCut := hT i (by linarith) (by
      have : (2 : ℝ) ^ i ≤ 2 * Θ := by linarith
      linarith)
    exact no_obstruction (e := e) hL hD0 hD.maximal hY hdeg hD.Y_quot hD.Y_quot_off
      (h₃ n hn3) rfl hob hJ (hN i) hZ hCut hDn
      (fun S' => lt_of_lt_of_le hDΘ (hmin S' (mem_univ _))) (S := S) hΘD
  -- the flow, plus the reserve `α Y`
  obtain ⟨W, hW, hWc, hWd⟩ := (toolFlow (V n) inferInstance inferInstance (freeE M) IsEvenV
    (capOf M J d) e (fun u v h => by
      have := parity_of_free h
      by_cases a : IsEvenV u <;> by_cases b : IsEvenV v <;> simp_all) hcap he0 (by
      refine sub_eq_zero.1 ?_
      rw [← sum_sub_distrib]
      refine (sum_congr rfl fun v _ => ?_).trans hbal
      unfold sgn
      split_ifs <;> ring)).2 hcut
  have hdegW : ∀ v, wdeg (fun a => W a + α * Y a) v = d v := fun v => by
    rw [wdeg_add_mul, hWd, ← hrr]; simp only [he]; ring
  have hδq := delta_le_q h1n
  have hδ1 : deltaP n ≤ 1 := by
    have := hL.qsmall
    linarith
  have hα3 : α ≤ deltaP n ^ 3 / 80 := by
    have h1 : (n : ℝ) ^ (-(18 / 1000) : ℝ) = deltaP n ^ 3 := by
      rw [deltaP_eq, ← Real.rpow_natCast ((n : ℝ) ^ (-(6 / 1000) : ℝ)) 3,
        ← Real.rpow_mul hn0.le]
      norm_num
    have h2 := hL.alpha_chord
    rw [h1] at h2
    exact h2.trans_eq (by ring)
  have hαY : ∀ a, α * Y a ≤ deltaP n ^ 3 / 40 := by
    intro a
    have hY2 : Y a ≤ 2 := by
      induction a using Sym2.ind with
      | h u v => exact (hY.le_wdeg u v).trans (hdeg.r_high u)
    have := mul_le_mul_of_nonneg_left hY2 hα0.le
    linarith
  have hdd : ∀ u v, 100 * deltaP n ^ 2 ≤ d u * d v := fun u v => by
    have h := mul_le_mul (hdeg.d_low u) (hdeg.d_low v) (by positivity) (hd0 u).le
    refine le_trans (le_of_eq (by ring)) h
  refine ⟨fun a => W a + α * Y a, ?_⟩
  refine ⟨⟨fun a => add_nonneg (hW.nonneg a) (mul_nonneg hα0.le (hY.nonneg a)),
    fun a ha => by simp [hW.off a ha, hY.off a ha]⟩, hdegW, fun a ha => ?_, fun u v => ?_,
    fun u v huv => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hD.Y_floor a ha) hα0.le
    rw [hα, ← Real.rpow_add hn0, ← neg_add, add_comm (20 : ℝ)] at h1
    exact h1.trans (le_add_of_nonneg_left (hW.nonneg a))
  · rw [hdegW, hdegW]
    have hdd0 : 0 ≤ d u * d v := mul_nonneg (hd0 u).le (hd0 v).le
    by_cases hf : s(u, v) ∈ freeE M
    swap
    · rw [hW.off _ hf, hY.off _ hf, mul_zero, add_zero]
      exact mul_nonneg (by positivity) hdd0
    have h1 : W s(u, v) ≤ qP n * (d u * d v) := by
      refine (hWc _).trans ?_
      rw [capOf, if_pos hf, prodEnds_mk]
      refine mul_le_mul_of_nonneg_right ?_ hdd0
      split_ifs
      · linarith
      · exact le_rfl
    have h2 : α * Y s(u, v) ≤ qP n * (d u * d v) := by
      have h3 := mul_le_mul (show deltaP n / 2 ≤ qP n by linarith) (hdd u v) (by positivity)
        hq0.le
      have h4 : (0 : ℝ) ≤ deltaP n ^ 3 := by positivity
      have h5 := hαY s(u, v)
      nlinarith
    linarith
  · rw [hdegW, hdegW]
    have hf : s(u, v) ∈ freeE M := (mem_chords.1 huv).1
    have h1 : W s(u, v) ≤ deltaP n / 2000 * (d u * d v) := by
      refine (hWc _).trans_eq ?_
      rw [capOf, if_pos hf, if_pos huv, prodEnds_mk]
    have h2 : α * Y s(u, v) ≤ deltaP n / 2000 * (d u * d v) := by
      have h3 := mul_le_mul_of_nonneg_left (hdd u v) (show 0 ≤ deltaP n / 2000 by positivity)
      have h5 := hαY s(u, v)
      have h4 : (0 : ℝ) ≤ deltaP n ^ 3 := by positivity
      nlinarith
    linarith

end Combined.Flow
