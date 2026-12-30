module

public import PerfectCovers.Groups.Comparison
public import PerfectCovers.Groups.Translations

@[expose] public section

/-! An exact linear contribution and a quadratic bound on the error. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ} {L A : Square n}

theorem cost_identity (hn : 0 < n) (ha : Admissible A) (L : Square n) :
    (count L n:ℝ) - (count A n:ℝ) * (1 - (editDistance L A:ℝ)/n) =
      (visits A (editSet L A) - hits A (editSet L A)) + hits L (editSet L A) := by
  rw [uniform_visits hn ha.isotope,editDistance]
  linarith only [change_eq L A]

theorem cost_bounds (hn : 0 < n) (ha : Admissible A) (L : Square n) :
    |(count L n:ℝ) - (count A n:ℝ) * (1 - (editDistance L A:ℝ)/n)| ≤
      pairs A (editSet L A) + pairs L (editSet L A) := by
  let D := editSet L A
  have hh := hits_le_pairs L D (fun _ ht => no_single_hit ha ht)
  rw [cost_identity hn ha,abs_of_nonneg (add_nonneg
    (sub_nonneg.mpr (hits_le A D)) (hits_nonneg L D))]
  exact add_le_add (sub_le_iff_le_add'.mpr (visits_le A D)) hh

theorem absolute_cost : AbsoluteCost := by
  obtain ⟨C,hC,N,hN,h⟩ := through_top
  refine ⟨2*C,by positivity,N,by omega,?_⟩
  intro n hn L A hL hA
  have hn' : 0 < n := by omega
  let D := editSet L A
  have h₁ := pairs_bound hC hn' D (h n hn A hA.latin).2
  have h₂ := pairs_bound hC hn' D (h n hn L hL).2
  refine (cost_bounds hn' hA L).trans ((add_le_add h₁ h₂).trans_eq ?_)
  unfold editDistance D
  ring

theorem lower_estimate (h : AdmissibleSharp) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ A : Square n, Admissible A →
      latinTop n ≤ 2 * (count A n:ℝ) := by
  obtain ⟨N,hN,he⟩ := h (1/2) (by norm_num)
  refine ⟨N,hN,?_⟩
  intro n hn A ha
  have hh := (neg_le_abs _).trans (he n hn A ha)
  linarith

theorem relative_cost (hs : AdmissibleSharp) (hc : AbsoluteCost) : EditCost := by
  obtain ⟨K,hK,N,hN,h⟩ := hc
  obtain ⟨M,hM,h'⟩ := lower_estimate hs
  refine ⟨2*K,by positivity,max N M,by omega,?_⟩
  intro n hn L A hL hA
  have he := h n (by omega) L A hL hA
  refine he.trans ((mul_le_mul_of_nonneg_left (h' n (by omega) A hA)
    (show 0 ≤ K * ((editDistance L A:ℝ)/n)^2 by positivity)).trans_eq ?_)
  ring

theorem strict_of_cost (hs : AdmissibleSharp) (hc : EditCost) : StrictLoss := by
  obtain ⟨K,hK,N,hN,h⟩ := hc
  obtain ⟨M,hM,h'⟩ := lower_estimate hs
  refine ⟨1/(2*K),by positivity,max N M,by omega,?_⟩
  intro n hn L A hL hA hp he
  have hn' : 0 < n := by omega
  have hpos : 0 < (count A n:ℝ) := by
    linarith only [top_pos hn',h' n (by omega) A hA]
  let r := (editDistance L A:ℝ)/n
  have hr : 0 < r := by unfold r; positivity
  have hu : r ≤ 1/(2*K) := (div_le_iff₀ (by positivity)).mpr he
  have hmul := (le_div_iff₀ (by positivity)).mp hu
  have hk : K * r ≤ 1/2 := by linarith
  have hq : K * r^2 * count A n ≤ r * (count A n:ℝ) / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hk (mul_pos hr hpos).le]
  have hx : (count L n:ℝ) - count A n * (1-r) ≤ K * r^2 * count A n :=
    (le_abs_self _).trans (h n (by omega) L A hL hA)
  exact Nat.cast_lt.mp (show (count L n:ℝ) < count A n by
    linarith only [hx,hq,mul_pos hr hpos])

end

end PerfectCovers.Groups
