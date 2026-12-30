module

public import Decomp.Sector.Final

@[expose] public section

/-!
# Global counts

A sum of at most `N n ^ C` variables in `[0, 1]` with polynomial dependencies, where `N` is larger than a certain power of `n`,
differs for the final outcome from its initial expectation by at most `N n ^ (-L)`, except with probability `n ^ (-L')`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Sector

open Finset Filter Topology ArcMarginals Realization.Witness Realization.Slicing

noncomputable section

variable {P : FinProd}

lemma prob_markov {f : P.Outcome → ℝ} (h : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) : P.prob (fun ω => t ≤ f ω) ≤ P.expect f / t := by
  classical
  rw [le_div_iff₀ ht, FinProd.prob_eq, FinProd.expect, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  split_ifs with c
  · exact mul_le_mul_of_nonneg_left c (P.weight_nonneg ω)
  · rw [zero_mul]; exact mul_nonneg (P.weight_nonneg ω) (h ω)

/-- The variance of a sum with few dependent pairs. -/
lemma variance_le {κ : Type} [Fintype κ] (η : κ → P.Outcome → ℝ) (reads : κ → Finset P.ι) (h0 : ∀ k ω, 0 ≤ η k ω)
    (h1 : ∀ k ω, η k ω ≤ 1) (hd : ∀ k, P.DependsOn (η k) ↑(reads k)) {e₁ e₂ : ℝ} (e0 : 0 ≤ e₂) (hc : ∀ k, (#(reads k) : ℝ) ≤ e₁)
    (hg : ∀ i, (#(univ.filter fun k => i ∈ reads k) : ℝ) ≤ e₂) :
    P.expect (fun ω => (∑ k, η k ω - P.expect fun ω => ∑ k, η k ω) ^ 2) ≤ Fintype.card κ * (e₁ * e₂) := by
  classical
  set m : κ → ℝ := fun k => P.expect (η k) with hm
  have m0 : ∀ k, 0 ≤ m k := fun k => sum_nonneg fun ω _ => mul_nonneg (P.weight_nonneg ω) (h0 k ω)
  have m1 : ∀ k, m k ≤ 1 := fun k => (expect_mono' P (h1 k)).trans_eq (expect_const' P 1)
  have cov : ∀ k l, P.expect (fun ω => (η k ω - m k) * (η l ω - m l)) ≤ if Disjoint (reads k) (reads l) then 0 else 1 := by
    intro k l
    split_ifs with d
    · have hk : P.DependsOn (fun ω => η k ω - m k) ↑(reads k) := fun ω ω' h => by simp only [hd k ω ω' h]
      have hl : P.DependsOn (fun ω => η l ω - m l) ↑(reads l) := fun ω ω' h => by simp only [hd l ω ω' h]
      rw [P.expect_independent hk hl d, expect_sub', expect_const', sub_self, zero_mul]
    · refine (expect_mono' P fun ω => ?_).trans_eq (expect_const' P 1)
      have a1 : |η k ω - m k| ≤ 1 := abs_le.2 ⟨by linarith [h0 k ω, m1 k], by linarith [h1 k ω, m0 k]⟩
      have a2 : |η l ω - m l| ≤ 1 := abs_le.2 ⟨by linarith [h0 l ω, m1 l], by linarith [h1 l ω, m0 l]⟩
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_one₀ a1 (abs_nonneg _) a2
  have e : (fun ω => (∑ k, η k ω - P.expect fun ω => ∑ k, η k ω) ^ 2) = fun ω => ∑ k, ∑ l, (η k ω - m k) * (η l ω - m l) := by
    funext ω
    rw [expect_sum, ← sum_sub_distrib, sq, sum_mul_sum]
  have dep : ∀ k, (#(univ.filter fun l => ¬ Disjoint (reads k) (reads l)) : ℝ) ≤ e₁ * e₂ := by
    intro k
    have sub : (univ.filter fun l => ¬ Disjoint (reads k) (reads l)) ⊆ (reads k).biUnion fun i => univ.filter fun l => i ∈ reads l := by
      intro l hl
      obtain ⟨i, a, b⟩ := not_disjoint_iff.1 (mem_filter.1 hl).2
      exact mem_biUnion.2 ⟨i, a, mem_filter.2 ⟨mem_univ _, b⟩⟩
    calc (#(univ.filter fun l => ¬ Disjoint (reads k) (reads l)) : ℝ)
        ≤ ∑ i ∈ reads k, (#(univ.filter fun l => i ∈ reads l) : ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _i ∈ reads k, e₂ := sum_le_sum fun i _ => hg i
      _ = #(reads k) * e₂ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ e₁ * e₂ := mul_le_mul_of_nonneg_right (hc k) e0
  rw [e, expect_sum]
  calc ∑ k, P.expect (fun ω => ∑ l, (η k ω - m k) * (η l ω - m l)) ≤ ∑ _k : κ, e₁ * e₂ := sum_le_sum fun k _ => by
        rw [expect_sum]
        refine (sum_le_sum fun l _ => cov k l).trans (le_trans (le_of_eq ?_) (dep k))
        rw [card_filter]
        push_cast
        exact sum_congr rfl fun l _ => by split_ifs <;> simp_all
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

variable {J : P.Outcome × P.Outcome × Finset P.ι → ℝ} {s : ℕ} {G : ℝ}

/-- **Global counts**, with explicit bounds. -/
theorem count_final (R : Resampled P s G J) (s0 : 0 < s) {κ : Type} [Fintype κ] (η : κ → P.Outcome → ℝ) (reads : κ → Finset P.ι)
    (h0 : ∀ k ω, 0 ≤ η k ω) (h1 : ∀ k ω, η k ω ≤ 1) (hd : ∀ k, P.DependsOn (η k) ↑(reads k)) {e₁ e₂ t : ℝ} (e0 : 0 ≤ e₂) (G0 : 0 ≤ G)
    (hc : ∀ k, (#(reads k) : ℝ) ≤ e₁) (hg : ∀ i, (#(univ.filter fun k => i ∈ reads k) : ℝ) ≤ e₂) (ht : 0 < t) :
    finalProb J (fun ω => t < |∑ k, η k ω - P.expect fun ω => ∑ k, η k ω|)
      ≤ Fintype.card κ * (e₁ * e₂) / (t / 2) ^ 2 + Fintype.card κ * (4 * G * e₁) / (t / 2) := by
  classical
  set E := P.expect fun ω => ∑ k, η k ω with hE
  set hit : Finset P.ι → ℝ := fun T => ∑ k, if Disjoint T (reads k) then 0 else 1 with hhit
  have hit0 : ∀ T, 0 ≤ hit T := fun T => sum_nonneg fun k _ => by split_ifs <;> norm_num
  refine (R.compare _ (fun ω => (t / 2) ^ 2 ≤ (∑ k, η k ω - E) ^ 2) (fun T => t / 2 ≤ hit T) fun o ho a => ?_).trans (add_le_add ?_ ?_)
  · by_contra c
    push Not at c
    obtain ⟨c1, c2⟩ := c
    have b1 : |∑ k, η k o.1 - E| < t / 2 := by
      rw [← sq_abs] at c1
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) c1
    have b2 : |∑ k, η k o.2.1 - ∑ k, η k o.1| ≤ hit o.2.2 := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      split_ifs with d
      · rw [hd k o.2.1 o.1 fun i hi => R.agree o ho i fun c => disjoint_left.1 d c hi, sub_self, abs_zero]
      · exact abs_le.2 ⟨by linarith [h0 k o.2.1, h1 k o.1], by linarith [h1 k o.2.1, h0 k o.1]⟩
    have := abs_sub_le (∑ k, η k o.2.1) (∑ k, η k o.1) E
    linarith
  · refine (prob_markov (fun ω => sq_nonneg _) (by positivity)).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact variance_le η reads h0 h1 hd e0 hc hg
  · unfold redrawnProb
    rw [le_div_iff₀ (by linarith), sum_mul]
    calc ∑ o, (if t / 2 ≤ hit o.2.2 then J o else 0) * (t / 2) ≤ ∑ o, ∑ k, if Disjoint o.2.2 (reads k) then 0 else J o := by
          refine sum_le_sum fun o _ => ?_
          have e : ∑ k, (if Disjoint o.2.2 (reads k) then 0 else J o) = J o * hit o.2.2 := by
            rw [hhit]; simp only [mul_sum]; exact sum_congr rfl fun k _ => by split_ifs <;> simp
          rw [e]
          split_ifs with c
          · exact mul_le_mul_of_nonneg_left c (R.nonneg o)
          · rw [zero_mul]; exact mul_nonneg (R.nonneg o) (hit0 _)
      _ ≤ ∑ _k : κ, 4 * G * e₁ := by
          rw [sum_comm]
          exact sum_le_sum fun k _ => (prob_touches R.nonneg R.total R.touched s0 (reads k)).trans
            (mul_le_mul_of_nonneg_left (hc k) (by linarith))
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Global counts.** -/
theorem global_count (e C L L' : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : FinProd) (J : P.Outcome × P.Outcome × Finset P.ι → ℝ),
    PolyLaw e ρ n P J → ∀ (κ : Type) [Fintype κ] (η : κ → P.Outcome → ℝ) (reads : κ → Finset P.ι) (N : ℝ), (∀ k ω, 0 ≤ η k ω) →
      (∀ k ω, η k ω ≤ 1) → (∀ k, P.DependsOn (η k) ↑(reads k)) → PolyReads C n reads → (Fintype.card κ : ℝ) ≤ N * (n : ℝ) ^ C →
        (n : ℝ) ^ (3 * C + 2 * L + L' + 1) ≤ N →
          finalProb J (fun ω => N * (n : ℝ) ^ (-L) < |∑ k, η k ω - P.expect fun ω => ∑ k, η k ω|) ≤ (n : ℝ) ^ (-L') := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((ev_exp_pow 16 (2 * C + L) L' hρ).and (eventually_ge_atTop 8))
  refine ⟨n₀, fun n hn P J ⟨s, G, s0, _, G0, hG, R⟩ κ _ η reads N h0 h1 hd hr hκ hN => ?_⟩
  obtain ⟨a1, a2⟩ := hn₀ n hn
  have n1 : 1 ≤ n := by omega
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  have N0 : 0 < N := (pp _).trans_le hN
  set t := N * (n : ℝ) ^ (-L) with ht
  have t0 : 0 < t := mul_pos N0 (pp _)
  refine (count_final R s0 η reads h0 h1 hd (pp C).le G0 hr.card hr.deg t0).trans ?_
  have b1 : Fintype.card κ * ((n : ℝ) ^ C * (n : ℝ) ^ C) / (t / 2) ^ 2 ≤ (n : ℝ) ^ (-L') / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : (n : ℝ) ^ (-L') / 2 * (t / 2) ^ 2 = N * (N * ((n : ℝ) ^ (-L') * ((n : ℝ) ^ (-L) * (n : ℝ) ^ (-L)))) / 8 := by rw [ht]; ring
    rw [e1, rpow_mul_rpow n1, rpow_mul_rpow n1, rpow_mul_rpow n1]
    have e2 : 8 * (n : ℝ) ^ (3 * C) ≤ N * (n : ℝ) ^ (-L' + (-L + -L)) := by
      have h := mul_le_mul_of_nonneg_right hN (pp (-L' + (-L + -L))).le
      rw [rpow_mul_rpow n1, show 3 * C + 2 * L + L' + 1 + (-L' + (-L + -L)) = 1 + 3 * C by ring, Real.rpow_add (by exact_mod_cast n1),
        Real.rpow_one] at h
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast a2) (pp _).le).trans h
    calc (Fintype.card κ : ℝ) * (n : ℝ) ^ (C + C) ≤ N * (n : ℝ) ^ C * (n : ℝ) ^ (C + C) := mul_le_mul_of_nonneg_right hκ (pp _).le
      _ = N * (8 * (n : ℝ) ^ (3 * C)) / 8 := by rw [mul_assoc, rpow_mul_rpow n1, show C + (C + C) = 3 * C by ring]; ring
      _ ≤ _ := by gcongr
  have b2 : Fintype.card κ * (4 * G * (n : ℝ) ^ C) / (t / 2) ≤ (n : ℝ) ^ (-L') / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 16 * ((n : ℝ) ^ (2 * C + L) * G) ≤ (n : ℝ) ^ (-L') := by
      refine le_trans ?_ a1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (pp _).le) (by norm_num)
    have e3 : (n : ℝ) ^ C * (n : ℝ) ^ C = (n : ℝ) ^ (2 * C + L) * (n : ℝ) ^ (-L) := by
      rw [rpow_mul_rpow n1, rpow_mul_rpow n1]; congr 1; ring
    calc (Fintype.card κ : ℝ) * (4 * G * (n : ℝ) ^ C) ≤ N * (n : ℝ) ^ C * (4 * G * (n : ℝ) ^ C) :=
          mul_le_mul_of_nonneg_right hκ (mul_nonneg (by linarith) (pp _).le)
      _ = N * (4 * G) * ((n : ℝ) ^ C * (n : ℝ) ^ C) := by ring
      _ = 16 * ((n : ℝ) ^ (2 * C + L) * G) * (N * (n : ℝ) ^ (-L)) / 4 := by rw [e3]; ring
      _ ≤ (n : ℝ) ^ (-L') * (N * (n : ℝ) ^ (-L)) / 4 := by gcongr
      _ = _ := by rw [ht]; ring
  linarith

end

end Decomp.Sector
