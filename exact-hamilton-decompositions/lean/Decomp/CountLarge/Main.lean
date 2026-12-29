module

public import Decomp.CountLarge.Induction
public import Decomp.Count.Main
public import Decomp.Final.Johnson

@[expose] public section

/-!
# The count for the generalized Johnson graphs of any degree

* `largeHostCounting`: the estimate for the big hosts, with a law of copies of the commutator.
* `johnsonCounting_all`: for every `ε > 0` there is `v₀` such that the estimate holds for `J(v, k, s)` and its bipartite double cover, for all `v ≥ v₀` and all
  the parameters of `JohnsonTheorem`, without any bound on the degree.
-/

namespace Decomp.CountLarge

open Finset Filter Decomp Decomp.Count Decomp.Extract Decomp.Large

/-- The count for the generalized Johnson graphs and their bipartite double covers, uniformly in `k` and `s`, without any bound on the degree. -/
def JohnsonCountingAll : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, 1 ≤ s → s ≤ k → 2 * k ≤ v → ¬ (v = 2 * k ∧ s = k) →
    CountEstimate (johnson v k s) (johnsonDegree v k s) ε ∧ CountEstimate (doubleCover (johnson v k s)) (johnsonDegree v k s) ε

/-- The estimate for the big hosts; the exponents `T` and `A` do not depend on `ε`. -/
def LargeHostCounting : Prop :=
  ∀ (a : ℝ) (b : ℕ), 0 < a → a < 1 → 1 ≤ b → ∃ T A : ℕ, ∀ nn : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) (I J : Finset V), w₀ ≤ scale V → IsBigHost a b nn (scale V) G d I J →
      scale V ^ A ≤ d → (∃ ν, ExactLaw (((scale V : ℝ) ^ T)⁻¹) G d I J ν) → CountEstimate G d ε

set_option maxHeartbeats 800000 in
/-- **The count in large degree.** -/
theorem largeHostCounting : LargeHostCounting := by
  intro a b ha ha1 hb
  obtain ⟨θ, hF⟩ := factor_le a b ha ha1 hb
  obtain ⟨T, A, a', B', A', q1, q2, q3, q4, hR⟩ := reservoir a b θ ha ha1 hb
  set A₁ := ⌈A'⌉₊ with hA₁
  refine ⟨T, max A (max (A₁ + 2) (θ + 2)), fun nn ε hε => ?_⟩
  obtain ⟨w₁, hF⟩ := hF nn ε hε
  obtain ⟨nn', w₂, hR⟩ := hR nn
  obtain ⟨N₀, hc⟩ := hostCriterion a' B' A' 1 q1 q2 q3 q4 one_pos nn'
  obtain ⟨w₃, h5⟩ := card_large (max N₀ 3)
  obtain ⟨d₀, hU⟩ := upperBound ε hε
  refine ⟨max (max w₁ w₂) (max w₃ (max d₀ (max 2 ⌈4 / ε⌉₊))), fun V _ _ G d I J hw hG hd hν => ?_⟩
  set w := scale V with hwd
  have hw1 : w₁ ≤ w := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have hw2 : w₂ ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have hw3 : w₃ ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans hw)
  have hw' : max d₀ (max 2 ⌈4 / ε⌉₊) ≤ w := (le_max_right _ _).trans ((le_max_right _ _).trans hw)
  have hw4 : d₀ ≤ w := (le_max_left _ _).trans hw'
  have hw5 : 2 ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans hw')
  have hw6 : 4 / ε ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hw'))
  rw [div_le_iff₀ hε] at hw6
  have r2 : (2 : ℝ) ≤ w := by exact_mod_cast hw5
  have r1 : (1 : ℝ) ≤ w := by linarith
  have w0 : (0 : ℝ) < w := by linarith
  have hNV := h5 V hw3
  have hV0 : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hNV
  have hV3 : 3 ≤ Fintype.card V := (le_max_right _ _).trans hNV
  have ne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hdA : ∀ e ≤ max A (max (A₁ + 2) (θ + 2)), w ^ e ≤ d := fun e he => (Nat.pow_le_pow_right (by omega) he).trans hd
  obtain ⟨K, k, h, k1, k2, k3, k4, k5⟩ := hR V G d I J hw2 hG (hdA _ (le_max_left _ _)) hν
  -- the degree of the reservoir
  have kA : (k : ℝ) ≤ (w : ℝ) ^ A₁ := by
    obtain ⟨g1, -⟩ := k5 ⊥ 0 bot_le (fun x => by
      have : (⊥ : SimpleGraph V).neighborSet x = ∅ := by ext y; simp
      rw [this, Set.ncard_empty]) (Nat.zero_le _)
    have h1 := g1.degree
    rw [add_zero] at h1
    refine h1.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le r1 (Nat.le_ceil _)
  have hreg : IsRegular (G \ K) (2 * h) := by
    intro x
    have e : G.neighborSet x = K.neighborSet x ∪ (G \ K).neighborSet x := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, Set.mem_union, SimpleGraph.sdiff_adj]
      have := fun hh : K.Adj x y => k1 hh
      tauto
    have h6 := hG.regular x
    rw [e, Set.ncard_union_eq (Set.disjoint_left.2 fun y (h7 : K.Adj x y) (h8 : (G \ K).Adj x y) => h8.2 h7) (Set.toFinite _) (Set.toFinite _), k2 x] at h6
    omega
  have dN : d < Nat.card V := degree_lt hG.regular
  have dN' : d ≤ Fintype.card V := by rw [← Nat.card_eq_fintype_card]; exact dN.le
  have main := hF V G d I J hw1 hG K k (G \ K) h sdiff_le (fun x y hh => hh.2) hreg k4 (by omega) fun L' h' l1 l2 l3 => by
    obtain ⟨g1, g2⟩ := k5 L' (2 * h') l1 l2 (by omega)
    have := hc V (K ⊔ L') _ I J hV0 g1 g2
    exact (numDec_pos_iff this.1).2 this
  rw [sup_sdiff_cancel_right k1, ← k3] at main
  replace main := (nFac_fin_ge hreg).trans main
  -- the count is positive
  have pos : 0 < numDec G d := by
    refine Nat.pos_of_ne_zero fun c => ?_
    rw [c, Nat.cast_zero, mul_zero] at main
    exact absurd main (not_le.2 (Real.exp_pos _))
  have posr : (0 : ℝ) < numDec G d := by exact_mod_cast pos
  -- the lower bound
  have low : Nat.card V * d / 2 * (Real.log d - 2) - ε * (Nat.card V * d) ≤ Real.log (numDec G d) := by
    set N := Nat.card V with hN
    have h1 : N * prof (2 * h : ℕ) - (N * (w : ℝ) ^ (θ + 1) + ε * (N * h)) ≤ Real.log (numDec G d) := by
      rw [Real.le_log_iff_exp_le posr, Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm (numDec G d : ℝ)]
      exact main
    refine le_trans ?_ h1
    have pw : ∀ e : ℕ, e + 2 ≤ max A (max (A₁ + 2) (θ + 2)) → (w : ℝ) ^ (e + 1) ≤ ε / 4 * d := fun e he => by
      have h2 : (w : ℝ) ^ (e + 2) ≤ d := by exact_mod_cast hdA _ he
      have h3 : (w : ℝ) ^ (e + 2) = (w : ℝ) ^ (e + 1) * w := by rw [← pow_succ]
      have h4 : 0 < (w : ℝ) ^ (e + 1) := by positivity
      rw [h3] at h2
      nlinarith
    have x1 := pw θ ((le_max_right _ _).trans (le_max_right _ _))
    have x2 := pw A₁ ((le_max_left _ _).trans (le_max_right _ _))
    have d0 : 0 < d := lt_of_lt_of_le (by positivity) hd
    have dr : (0 : ℝ) < d := by exact_mod_cast d0
    have hd2 : (d : ℝ) = k + 2 * h := by exact_mod_cast k3
    have h0 : 0 < h := by
      by_contra c
      have h2 : k = d := by omega
      have h3 : w ^ (A₁ + 2) ≤ w ^ A₁ := (hdA _ ((le_max_left _ _).trans (le_max_right _ _))).trans (by rw [← h2]; exact_mod_cast kA)
      exact absurd h3 (not_le.2 (Nat.pow_lt_pow_right (by omega) (by omega)))
    have hr : (0 : ℝ) < h := by exact_mod_cast h0
    have ld : Real.log d ≤ w := (Real.log_le_iff_le_exp dr).2 (le_trans (by exact_mod_cast dN') (card_le_exp_scale V))
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h6 := prof_loss (u := d) (v := 2 * h) (by positivity) (by linarith)
    have h7 : (d - 2 * h : ℝ) / 2 * Real.log d ≤ ε / 4 * d := by
      have e1 : (d - 2 * h : ℝ) = k := by linarith
      rw [e1]
      have h8 : (k : ℝ) * Real.log d ≤ (w : ℝ) ^ A₁ * w := (mul_le_mul_of_nonneg_left ld k0).trans (mul_le_mul_of_nonneg_right kA w0.le)
      rw [← pow_succ] at h8
      have h9 : 0 ≤ ε / 4 * d := by positivity
      linarith
    have h8 : ε * h ≤ ε / 2 * d := by
      have := mul_le_mul_of_nonneg_left (by linarith : (h : ℝ) ≤ d / 2) hε.le
      linarith
    have h9 : prof d - prof (2 * h : ℕ) + (w : ℝ) ^ (θ + 1) + ε * h ≤ ε * d := by push_cast; linarith
    have h10 := mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg (α := ℝ) N)
    have e : (N : ℝ) * d / 2 * (Real.log d - 2) = N * prof d := by unfold prof; ring
    rw [e]
    linarith
  have dd : d₀ ≤ d := by
    refine hw4.trans ?_
    calc w = w ^ 1 := (pow_one w).symm
      _ ≤ w ^ (θ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ d := hdA _ ((le_max_right _ _).trans (le_max_right _ _))
  have up := hU V G d dd hG.regular
  exact ⟨pos, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **The number of exact Hamilton decompositions of all the generalized Johnson graphs and of their bipartite double covers.** -/
theorem johnsonCounting_all : JohnsonCountingAll := by
  intro ε hε
  obtain ⟨T, A, hL⟩ := largeHostCounting (1 / 4) 3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨nn, hJ⟩ := johnsonBig
  obtain ⟨A₀, v₁, hJ⟩ := hJ T A
  obtain ⟨w₀, hL⟩ := hL nn ε hε
  obtain ⟨v₂, hP⟩ := johnsonCounting A₀ ε hε
  refine ⟨max v₂ (max v₁ ⌈Real.exp w₀⌉₊), fun v hv k s h1 h2 h3 h4 => ?_⟩
  by_cases c : (johnsonDegree v k s : ℝ) ≤ (scale (Subsets v k) : ℝ) ^ A₀
  · exact hP v ((le_max_left _ _).trans hv) k s h1 h2 h3 h4 c
  have h : Graphs.Params v k s := ⟨h1, h2, h3, by omega⟩
  have hv1 : v₁ ≤ v := (le_max_left _ _).trans ((le_max_right _ _).trans hv)
  have hv2 : ⌈Real.exp w₀⌉₊ ≤ v := (le_max_right _ _).trans ((le_max_right _ _).trans hv)
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hJ v hv1 k s h (not_le.1 c)
  exact ⟨hL _ _ _ _ _ ((Graphs.isScale_one h).large h hv2) a1 a2 a3, hL _ _ _ _ _ ((Graphs.isScale_two h).large h hv2) b1 b2 b3⟩

/-- The estimate written out, with `N = C(v, k)` vertices for `J(v, k, s)` and `2 N` for its double cover, and `d = C(k, s) C(v - k, s)`. -/
theorem johnson_log_count (ε : ℝ) (hε : 0 < ε) : ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, 1 ≤ s → s ≤ k → 2 * k ≤ v → ¬ (v = 2 * k ∧ s = k) →
    ∀ N d : ℕ, N = v.choose k → d = k.choose s * (v - k).choose s →
      (0 < numDec (johnson v k s) d ∧ |Real.log (numDec (johnson v k s) d) - N * d / 2 * (Real.log d - 2)| ≤ ε * (N * d)) ∧
      (0 < numDec (doubleCover (johnson v k s)) d ∧ |Real.log (numDec (doubleCover (johnson v k s)) d) - N * d * (Real.log d - 2)| ≤ ε * (2 * N * d)) := by
  obtain ⟨v₀, H⟩ := johnsonCounting_all ε hε
  refine ⟨v₀, ?_⟩
  rintro v hv k s h1 h2 h3 h4 _ _ rfl rfl
  obtain ⟨⟨p1, e1⟩, p2, e2⟩ := H v hv k s h1 h2 h3 h4
  have c1 : Nat.card (Subsets v k) = v.choose k := by rw [Nat.card_eq_fintype_card, Graphs.card_subsets]
  have c2 : Nat.card (Subsets v k × Bool) = 2 * v.choose k := by rw [Nat.card_prod, c1, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  rw [c1] at e1
  rw [c2] at e2
  refine ⟨⟨p1, e1⟩, p2, le_trans (le_of_eq ?_) (e2.trans (le_of_eq ?_))⟩
  · unfold johnsonDegree; push_cast; congr 1; ring
  · unfold johnsonDegree; push_cast; ring

end Decomp.CountLarge
