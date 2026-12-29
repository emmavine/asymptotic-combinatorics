module

public import Mathlib
public import Decomp.Graphs.Local

@[expose] public section

/-!
# The generalized Johnson graphs of polynomial degree satisfy the hypotheses of the criterion

Exponents: `a = 1/4`, `B = 3`, any `A ≥ 1`, any `ρ`. The threshold function depends on `A` only.
-/

namespace Decomp.Graphs

open Finset Filter Realization Commutator

variable {v k s w : ℕ}

/-! ## Scales -/

lemma isScale_one (h : Params v k s) : IsScale (scale (Subsets v k)) v k := by
  have hN := h.choose_pos
  have hN1 : (1 : ℝ) ≤ v.choose k := by exact_mod_cast hN
  have h0 : 0 ≤ Real.log (2 * v.choose k) := Real.log_nonneg (by linarith)
  constructor
  · rw [scale, card_subsets]
    exact Nat.le_ceil _
  · rw [scale, card_subsets]
    refine (Nat.ceil_lt_add_one h0).le.trans ?_
    have := Real.log_le_log (by linarith) (show 2 * (v.choose k : ℝ) ≤ 4 * v.choose k by linarith)
    linarith

lemma isScale_two (h : Params v k s) : IsScale (scale (Subsets v k × Bool)) v k := by
  have hN := h.choose_pos
  have hN1 : (1 : ℝ) ≤ v.choose k := by exact_mod_cast hN
  have e : (2 : ℝ) * (Fintype.card (Subsets v k × Bool) : ℕ) = 4 * v.choose k := by
    rw [Fintype.card_prod, card_subsets, Fintype.card_bool]
    push_cast
    ring
  have h0 : 0 ≤ Real.log (4 * v.choose k) := Real.log_nonneg (by linarith)
  constructor
  · rw [scale, e]
    exact (Real.log_le_log (by linarith) (by linarith)).trans (Nat.le_ceil _)
  · rw [scale, e]
    exact (Nat.ceil_lt_add_one h0).le

/-- The scale tends to infinity with `v`. -/
lemma IsScale.large (hw : IsScale w v k) (h : Params v k s) {W : ℕ} (hv : ⌈Real.exp W⌉₊ ≤ v) : W ≤ w := by
  have h1 : Real.exp W ≤ v := (Nat.le_ceil _).trans (by exact_mod_cast hv)
  have h2 := hw.log_v_le h
  have h3 : (W : ℝ) ≤ Real.log (2 * v) := by
    rw [Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (by linarith [Real.exp_pos (W : ℝ)]))]
    linarith [Real.exp_pos (W : ℝ)]
  exact_mod_cast h3.trans h2

/-! ## Weaker constants -/

lemma blockGap_mono {α β : Type} [Fintype α] [Fintype β] {W : α → β → ℝ} {I : Finset α} {J : Finset β} {c c' : ℝ}
    (h : HasBlockGap W I J c) (hc : c' ≤ c) : HasBlockGap W I J c' := by
  intro f g
  obtain ⟨m, hm⟩ := h f g
  refine ⟨m, le_trans (mul_le_mul_of_nonneg_right hc ?_) hm⟩
  exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- The gap, in terms of the scale. -/
lemma gap_scale (h : Params v k s) (hsc : IsScale w v k) (hw : 32 ≤ w) :
    HasBlockGap (walkMatrix (johnson v k s) (johnsonDegree v k s)) univ univ ((w : ℝ) ^ (-(3 : ℝ))) := by
  refine blockGap_mono (johnson_gap h.s_pos h.s_le h.lt) ?_
  have hw' : (32 : ℝ) ≤ w := by exact_mod_cast hw
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h.s_pos.trans h.s_le
  have hk : (k : ℝ) ≤ 2 * w := by exact_mod_cast hsc.k_le h
  rw [Real.rpow_neg (by positivity)]
  refine inv_anti₀ (by positivity) ?_
  have e : (w : ℝ) ^ (3 : ℝ) = (w : ℝ) ^ 3 := by exact_mod_cast Real.rpow_natCast (w : ℝ) 3
  rw [e]
  have h1 : (k : ℝ) ^ 2 ≤ (2 * w) ^ 2 := pow_le_pow_left₀ hk0.le hk 2
  nlinarith [sq_nonneg (w : ℝ)]

/-- The bound on the partners, in terms of the scale. -/
lemma partner_scale (h : Params v k s) (hsc : IsScale w v k) (hw : 32 ≤ w) :
    ((v - k : ℕ) : ℝ)⁻¹ ≤ (w : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hw' : (32 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := by linarith
  have h1 : (w : ℝ) ≤ 4 * (v - k : ℕ) := by
    have h2 := hsc.le_v h
    have h3 := h.two_k
    exact_mod_cast (show w ≤ 4 * (v - k) by omega)
  rw [Real.rpow_neg hw0.le]
  refine inv_anti₀ (Real.rpow_pos_of_pos hw0 _) ?_
  set q := (w : ℝ) ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hw0.le _
  have hq4 : (w : ℝ) = q ^ 4 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
  have hq2 : 2 ≤ q := by
    by_contra hc
    push Not at hc
    have : q ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ hq0 hc.le 4
    linarith
  have h3 : 4 * q ≤ q ^ 4 := by nlinarith [mul_nonneg hq0 (sq_nonneg q), mul_nonneg hq0 (sub_nonneg.2 hq2), sq_nonneg q]
  linarith

/-! ## The double cover -/

lemma cover_regular {V : Type} {G : SimpleGraph V} {d : ℕ} (h : IsRegular G d) : IsRegular (doubleCover G) d := by
  rintro ⟨x, a⟩
  have e : (doubleCover G).neighborSet (x, a) = (fun y => (y, !a)) '' G.neighborSet x := by
    ext ⟨y, b⟩
    simp only [SimpleGraph.mem_neighborSet, doubleCover, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨y, h1, rfl, by revert h2; cases a <;> cases b <;> simp⟩
    · rintro ⟨z, h1, rfl, h2⟩
      exact ⟨h1, by rw [← h2]; cases a <;> simp⟩
  rw [e, Set.ncard_image_of_injective _ fun y z h => congrArg Prod.fst h, h x]

lemma cover_gap {G : SimpleGraph (Subsets v k)} {d : ℕ} {c : ℝ} (h : HasBlockGap (walkMatrix G d) univ univ c) :
    HasBlockGap (walkMatrix (doubleCover G) d) (side v k false) (side v k true) c := by
  intro f g
  obtain ⟨m, hm⟩ := h (fun x => f (x, false)) fun y => g (y, true)
  refine ⟨m, ?_⟩
  simp only [sum_side, walk_cover G d _ _ Bool.false_ne_true]
  exact hm

lemma sum_fst {b : Bool} {S : Finset (Subsets v k × Bool)} (hS : S ⊆ side v k b) (f : Subsets v k × Bool → ℝ) :
    ∑ p ∈ S, f p = ∑ x ∈ S.image Prod.fst, f (x, b) := by
  rw [sum_image]
  · refine sum_congr rfl fun p hp => ?_
    rw [← mem_side.1 (hS hp)]
  · intro p hp q hq hpq
    exact Prod.ext hpq ((mem_side.1 (hS hp)).trans (mem_side.1 (hS hq)).symm)

lemma cover_local {G : SimpleGraph (Subsets v k)} {d : ℕ} {c : ℝ} {S T : Finset (Subsets v k × Bool)}
    (hS : S ⊆ side v k false) (hT : T ⊆ side v k true)
    (h : LocalNormLE (walkMatrix G d) (S.image Prod.fst) (T.image Prod.fst) c) :
    LocalNormLE (walkMatrix (doubleCover G) d) S T c := by
  intro f g
  have := h (fun x => f (x, false)) fun y => g (y, true)
  simp only [sum_fst hS, sum_fst hT, walk_cover G d _ _ Bool.false_ne_true]
  exact this

/-! ## The hypotheses of the criterion -/

/-- All the hypotheses of the criterion, for the two graphs. -/
theorem johnson_hosts {A : ℝ} (hA : 1 ≤ A) (ρ : ℝ) : ∃ nn : ℕ → ℕ, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, Params v k s →
    ((johnsonDegree v k s : ℝ) ≤ (scale (Subsets v k) : ℝ) ^ A →
      IsHost (1 / 4) 3 A nn (scale (Subsets v k)) (johnson v k s) (johnsonDegree v k s) univ univ ∧
      ∃ ν, PatternLaw (1 / 4) A ρ (scale (Subsets v k)) (johnson v k s) (johnsonDegree v k s) univ univ ν) ∧
    ((johnsonDegree v k s : ℝ) ≤ (scale (Subsets v k × Bool) : ℝ) ^ A →
      IsHost (1 / 4) 3 A nn (scale (Subsets v k × Bool)) (doubleCover (johnson v k s)) (johnsonDegree v k s)
        (side v k false) (side v k true) ∧
      ∃ ν, PatternLaw (1 / 4) A ρ (scale (Subsets v k × Bool)) (doubleCover (johnson v k s)) (johnsonDegree v k s)
        (side v k false) (side v k true) ν) := by
  obtain ⟨nn, w₀, hloc⟩ := johnson_local hA
  obtain ⟨w₁, hw₁⟩ := eventually_atTop.1 (eventually_k hA (show (0 : ℝ) ≤ 1702 by norm_num) le_rfl)
  -- the pattern needs `k ≥ 1702`
  have hk : ∀ {v k s w : ℕ}, Params v k s → IsScale w v k → max w₁ 32 ≤ w → (johnsonDegree v k s : ℝ) ≤ (w : ℝ) ^ A →
      1702 ≤ k := by
    intro v k s w h hsc hw hd
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by have := h.lt; omega)
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by have := (le_max_right _ _).trans hw; omega)
    have h1 : (v : ℝ) ≤ 2 * johnsonDegree v k s := by exact_mod_cast h.v_le_degree
    have h2 := hw₁ w ((le_max_left _ _).trans hw) k v (Nat.cast_nonneg _) hv1 (by linarith) (hsc.le_k_log h)
    rw [zero_mul, add_zero, mul_one] at h2
    have h3 : (1 : ℝ) ≤ (w : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hw1 (by norm_num)
    have h4 : (1702 : ℝ) ≤ k := by linarith
    exact_mod_cast h4
  set W : ℕ := max w₀ (max w₁ 32) with hW
  refine ⟨nn, ⌈Real.exp W⌉₊, fun v hv k s h => ⟨fun hd => ?_, fun hd => ?_⟩⟩
  · have hsc := isScale_one h
    have hw := hsc.large h hv
    have h1 : w₀ ≤ scale (Subsets v k) := (le_max_left _ _).trans hw
    have h2 : max w₁ 32 ≤ scale (Subsets v k) := (le_max_right _ _).trans hw
    have h3 : 32 ≤ scale (Subsets v k) := (le_max_right _ _).trans h2
    obtain ⟨φ, hφ, harc, hdis⟩ := exists_copy (hk h hsc h2 hd) h.s_pos h.s_le h.two_k h.lt
    exact ⟨⟨johnson_regular h.s_pos, .inl ⟨rfl, rfl⟩, gap_scale h hsc h3,
      fun E hE S _ T _ hS hT => hloc _ h1 v k s h hsc hd E hE S T hS hT, hd⟩,
      _, johnson_law hφ h.s_pos harc hdis hA (partner_scale h hsc h3)⟩
  · have hsc := isScale_two h
    have hw := hsc.large h hv
    have h1 : w₀ ≤ scale (Subsets v k × Bool) := (le_max_left _ _).trans hw
    have h2 : max w₁ 32 ≤ scale (Subsets v k × Bool) := (le_max_right _ _).trans hw
    have h3 : 32 ≤ scale (Subsets v k × Bool) := (le_max_right _ _).trans h2
    obtain ⟨φ, hφ, harc, hdis⟩ := exists_copy (hk h hsc h2 hd) h.s_pos h.s_le h.two_k h.lt
    refine ⟨⟨cover_regular (johnson_regular h.s_pos), .inr ⟨?_, ?_⟩, cover_gap (gap_scale h hsc h3),
      fun E hE S hS' T hT' hS hT => cover_local hS' hT' (hloc _ h1 v k s h hsc hd E hE _ _ ?_ ?_), hd⟩,
      _, cover_law hφ h.s_pos harc hdis hA (partner_scale h hsc h3)⟩
    · ext p
      rw [mem_side, mem_compl, mem_side, Bool.not_eq_false]
    · rintro ⟨x, a⟩ ⟨y, b⟩ hxy
      have : a ≠ b := hxy.2
      rw [mem_side, mem_side]
      revert this
      cases a <;> cases b <;> simp
    · exact le_trans (by exact_mod_cast card_image_le) hS
    · exact le_trans (by exact_mod_cast card_image_le) hT

/-- The scale of the double cover is not smaller. -/
lemma scale_le (h : Params v k s) : scale (Subsets v k) ≤ scale (Subsets v k × Bool) := by
  have hN := h.choose_pos
  refine Nat.ceil_mono (Real.log_le_log (by rw [card_subsets]; linarith) ?_)
  rw [Fintype.card_prod, card_subsets, Fintype.card_bool]
  push_cast
  linarith

/-- **Generalized Johnson graphs of polynomial degree**: for each `A`, the part of `JohnsonTheorem` where the degree is at most
`w ^ A`, `w = ⌈log (2 C(v,k))⌉`. -/
theorem johnson_polynomial (hc : HostCriterion) (A : ℝ) : ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k s : ℕ, 1 ≤ s → s ≤ k → 2 * k ≤ v →
    ¬ (v = 2 * k ∧ s = k) → (johnsonDegree v k s : ℝ) ≤ (scale (Subsets v k) : ℝ) ^ A →
      HasExactDecomposition (johnson v k s) (johnsonDegree v k s) ∧
        HasExactDecomposition (doubleCover (johnson v k s)) (johnsonDegree v k s) := by
  have hA : 1 ≤ max A 1 := le_max_right _ _
  obtain ⟨nn, v₀, H⟩ := johnson_hosts hA 1
  obtain ⟨N₀, hN⟩ := hc (1 / 4) 3 (max A 1) 1 (by norm_num) (by norm_num) (by norm_num) hA one_pos nn
  refine ⟨max (max v₀ N₀) ⌈Real.exp (1 : ℕ)⌉₊, fun v hv k s h1 h2 h3 h4 hd => ?_⟩
  have h : Params v k s := ⟨h1, h2, h3, by omega⟩
  have hv0 : v₀ ≤ v := (le_max_left _ _).trans ((le_max_left _ _).trans hv)
  have hvN : N₀ ≤ v := (le_max_right _ _).trans ((le_max_left _ _).trans hv)
  have hw : 1 ≤ scale (Subsets v k) := (isScale_one h).large h ((le_max_right _ _).trans hv)
  have hw' : (1 : ℝ) ≤ scale (Subsets v k) := by exact_mod_cast hw
  have hd1 : (johnsonDegree v k s : ℝ) ≤ (scale (Subsets v k) : ℝ) ^ max A 1 :=
    hd.trans (Real.rpow_le_rpow_of_exponent_le hw' (le_max_left _ _))
  have hd2 : (johnsonDegree v k s : ℝ) ≤ (scale (Subsets v k × Bool) : ℝ) ^ max A 1 :=
    hd1.trans (Real.rpow_le_rpow (by linarith) (by exact_mod_cast scale_le h) (by linarith))
  have hc1 : v ≤ Fintype.card (Subsets v k) := by rw [card_subsets]; exact h.v_le_choose
  obtain ⟨H1, H2⟩ := H v hv0 k s h
  obtain ⟨a1, a2⟩ := H1 hd1
  obtain ⟨b1, b2⟩ := H2 hd2
  refine ⟨hN _ _ _ _ _ (hvN.trans hc1) a1 a2, hN _ _ _ _ _ (hvN.trans (hc1.trans ?_)) b1 b2⟩
  rw [Fintype.card_prod, Fintype.card_bool]
  omega

end Decomp.Graphs
