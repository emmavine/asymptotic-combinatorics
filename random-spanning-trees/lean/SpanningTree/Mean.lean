module

public import SpanningTree.Costs
public import SpanningTree.Degrees

/-!
# Bounds for the mean of the Kruskal cost
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace SpanningTree
namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] {M : MGraph V E}

/-- Mean of the Kruskal cost. -/
noncomputable def EL (M : MGraph V E) : ℝ := ∫ t in (0 : ℝ)..1, Ex t fun S => (M.cc S : ℝ) - 1

/-- Mean cost of the quotient in which the edges of `I` are contracted. -/
noncomputable def EQ (M : MGraph V E) (I : Finset E) : ℝ :=
  ∫ t in (0 : ℝ)..1, Ex t fun S => (M.cc (S ∪ I) : ℝ) - 1

lemma ii (Φ : Finset E → ℝ) (a b : ℝ) : IntervalIntegrable (fun t => Ex t Φ) volume a b :=
  (continuous_Ex Φ).intervalIntegrable a b

/-- A tree of the quotient, chosen without looking at the costs. -/
lemma exists_quotient_tree (I X : Finset E) :
    ∃ F : Finset E, M.conn (I ∪ F) = M.conn (I ∪ X) ∧ F.card + M.cc (I ∪ X) = M.cc I := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, rfl, by simp⟩
  | insert e X _ ih =>
    obtain ⟨F, h1, h2⟩ := ih
    by_cases hc : M.conn (I ∪ X) (M.src e) (M.tgt e)
    · refine ⟨F, ?_, ?_⟩
      · rw [Finset.union_insert, conn_insert_of_conn hc, h1]
      · rw [Finset.union_insert, cc_insert_of_conn hc, h2]
    · have he : e ∉ F := fun h => hc (h1 ▸ conn_edge (Finset.mem_union_right _ h))
      refine ⟨insert e F, ?_, ?_⟩
      · rw [Finset.union_insert, Finset.union_insert]; exact conn_insert_congr h1 e
      · rw [Finset.union_insert, Finset.card_insert_of_notMem he]
        have := cc_insert_of_not_conn hc
        omega

lemma Ex_notMem (e : E) (t : ℝ) : Ex t (fun S => if e ∈ S then (0 : ℝ) else 1) = 1 - t := by
  rw [Ex_cond e]; simp [Ex_const]

lemma EQ_nonneg [Nonempty V] (I : Finset E) : 0 ≤ M.EQ I := by
  refine intervalIntegral.integral_nonneg zero_le_one fun t ht => Ex_nonneg ht.1 ht.2 fun S => ?_
  have : (1 : ℝ) ≤ M.cc (S ∪ I) := by exact_mod_cast cc_pos (M := M) (S ∪ I)
  linarith

/-- The quotient costs at most half the number of its edges in a tree. -/
lemma EQ_le_half (hM : M.cc Finset.univ = 1) (I : Finset E) :
    M.EQ I ≤ ((M.cc I : ℝ) - 1) / 2 := by
  obtain ⟨F, h1, h2⟩ := exists_quotient_tree (M := M) I Finset.univ
  rw [Finset.union_eq_right.2 (Finset.subset_univ I)] at h1 h2
  rw [hM] at h2
  have hF : (F.card : ℝ) = M.cc I - 1 := by rw [← h2]; push_cast; ring
  have h3 : M.cc (I ∪ F) = 1 := by rw [← hM]; unfold cc; rw [h1]
  have h4 : ∀ t ∈ Icc (0 : ℝ) 1, Ex t (fun S => (M.cc (S ∪ I) : ℝ) - 1) ≤ F.card * (1 - t) := by
    intro t ht
    have h5 : Ex t (fun S => ∑ e ∈ F, if e ∈ S then (0 : ℝ) else 1) = F.card * (1 - t) := by
      rw [Ex_sum]; simp_rw [Ex_notMem]; simp; ring
    rw [← h5]
    refine Ex_mono ht.1 ht.2 fun S => ?_
    have h6 := cc_le_union_add (M := M) (S ∪ I) (F.filter fun e => e ∉ S)
    have h7 : M.cc (S ∪ I ∪ F.filter fun e => e ∉ S) ≤ M.cc (I ∪ F) := cc_anti fun e he => by
      simp only [Finset.mem_union, Finset.mem_filter] at *; tauto
    have h8 : M.cc (S ∪ I) ≤ 1 + (F.filter fun e => e ∉ S).card := by omega
    have h9 : ((F.filter fun e => e ∉ S).card : ℝ) = ∑ e ∈ F, if e ∈ S then (0 : ℝ) else 1 := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun e _ => by by_cases h : e ∈ S <;> simp [h]
    rw [← h9]
    have : (M.cc (S ∪ I) : ℝ) ≤ 1 + (F.filter fun e => e ∉ S).card := by exact_mod_cast h8
    linarith
  have hint : ∫ t in (0 : ℝ)..1, (F.card : ℝ) * (1 - t) = F.card / 2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (by simp) (by simp), integral_id]
    simp; ring
  rw [← hF, ← hint]
  exact intervalIntegral.integral_mono_on zero_le_one (ii _ 0 1)
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1) h4

lemma integral_exp_le {k u : ℝ} (hk : 0 < k) (hu1 : u ≤ 1) :
    ∫ t in u..1, Real.exp (-(k * (t - u))) ≤ 1 / k := by
  have h1 : ∀ t, HasDerivAt (fun t => -(1 / k) * Real.exp (-(k * (t - u))))
      (Real.exp (-(k * (t - u)))) t := by
    intro t
    have h2 := (((((hasDerivAt_id' t).sub_const u).const_mul k).neg).exp).const_mul (-(1 / k))
    convert h2 using 1
    simp only [Pi.neg_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := Real.exp_pos (-(k * (1 - u)))
  have : 0 < 1 / k * Real.exp (-(k * (1 - u))) := by positivity
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  linarith

/-- If all cuts have at least `l` edges, the quotient is cheap. -/
lemma EQ_le_cut [Nonempty V] {l : ℕ} (hl : 1 ≤ l) (hM : M.CutBound l) (I : Finset E) :
    M.EQ I ≤ 2 / l * ((M.cc I : ℝ) - 1) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hcast : ∀ S : Finset E, ((M.cc S - 1 : ℕ) : ℝ) = (M.cc S : ℝ) - 1 := fun S => by
    rw [Nat.cast_sub (cc_pos S)]; simp
  have hc : 0 ≤ (M.cc I : ℝ) - 1 := by rw [← hcast]; positivity
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, Ex t (fun S => (M.cc (S ∪ I) : ℝ) - 1)
      ≤ Real.exp (-((l : ℝ) / 2 * (t - 0))) * ((M.cc I : ℝ) - 1) := by
    intro t ht
    have := quotient_decay hM I ht.1 ht.2
    simp_rw [hcast] at this
    simpa using this
  refine (intervalIntegral.integral_mono_on zero_le_one (ii _ 0 1)
    (Continuous.intervalIntegrable (by fun_prop) _ _) h1).trans ?_
  rw [intervalIntegral.integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ hc
  refine (integral_exp_le (by positivity) zero_le_one).trans (le_of_eq ?_)
  field_simp

/-- Upper bound: small costs, quotient, and junctions inside the blocks. -/
lemma EL_upper [Nonempty V] {K : ℕ} (hK : 1 ≤ K) {r : Setoid V} (hr : M.Tight K r)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    M.EL ≤ (∫ t in (0 : ℝ)..u, Ex t fun S => (M.cc S : ℝ)) + M.EQ (M.inner r)
      + 2 / K * Ex u fun S => (M.pieces r S : ℝ) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set I := M.inner r
  unfold EL EQ
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ 0 u) (ii _ u 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (ii (fun S => (M.cc (S ∪ I) : ℝ) - 1) 0 u) (ii _ u 1)]
  have a1 : ∫ t in (0 : ℝ)..u, Ex t (fun S => (M.cc S : ℝ) - 1)
      ≤ (∫ t in (0 : ℝ)..u, Ex t fun S => (M.cc S : ℝ))
        + ∫ t in (0 : ℝ)..u, Ex t fun S => (M.cc (S ∪ I) : ℝ) - 1 := by
    rw [← intervalIntegral.integral_add (ii _ 0 u) (ii _ 0 u)]
    refine intervalIntegral.integral_mono_on hu (ii _ 0 u) ((ii _ 0 u).add (ii _ 0 u)) fun t ht => ?_
    rw [← Ex_add]
    refine Ex_mono ht.1 (ht.2.trans hu1) fun S => ?_
    have : (1 : ℝ) ≤ M.cc (S ∪ I) := by exact_mod_cast cc_pos (M := M) (S ∪ I)
    linarith
  have a2 : ∫ t in u..1, Ex t (fun S => (M.cc S : ℝ) - 1)
      ≤ (∫ t in u..1, Ex t fun S => (M.cc (S ∪ I) : ℝ) - 1)
        + ∫ t in u..1, Ex t fun S => (M.pieces r S : ℝ) := by
    rw [← intervalIntegral.integral_add (ii _ u 1) (ii _ u 1)]
    refine intervalIntegral.integral_mono_on hu1 (ii _ u 1) ((ii _ u 1).add (ii _ u 1)) fun t ht => ?_
    rw [← Ex_add]
    refine Ex_mono (hu.trans ht.1) ht.2 fun S => ?_
    have h1 := cc_compare hK hr S
    have h2 : M.cc S ≤ M.cc (S ∪ M.inner r) + M.pieces r S := by unfold pieces; omega
    have : (M.cc S : ℝ) ≤ M.cc (S ∪ I) + M.pieces r S := by exact_mod_cast h2
    linarith
  have a3 : ∫ t in u..1, Ex t (fun S => (M.pieces r S : ℝ))
      ≤ 2 / K * Ex u fun S => (M.pieces r S : ℝ) := by
    have h1 : ∀ t ∈ Icc u 1, Ex t (fun S => (M.pieces r S : ℝ))
        ≤ Real.exp (-((K : ℝ) / 2 * (t - u))) * Ex u fun S => (M.pieces r S : ℝ) := by
      intro t ht
      simpa using pieces_decay hr (p := 1) le_rfl hu ht.1 ht.2
    refine (intervalIntegral.integral_mono_on hu1 (ii _ u 1)
      (Continuous.intervalIntegrable (by fun_prop) _ _) h1).trans ?_
    rw [intervalIntegral.integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (Ex_nonneg hu hu1 fun S => Nat.cast_nonneg _)
    refine (integral_exp_le (by positivity) hu1).trans (le_of_eq ?_)
    field_simp
  linarith

lemma EL_lower [Nonempty V] {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (∫ t in (0 : ℝ)..u, Ex t fun S => (M.cc S : ℝ)) - u ≤ M.EL := by
  unfold EL
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ 0 u) (ii _ u 1)]
  have a1 : 0 ≤ ∫ t in u..1, Ex t (fun S => (M.cc S : ℝ) - 1) := by
    refine intervalIntegral.integral_nonneg hu1 fun t ht => Ex_nonneg (hu.trans ht.1) ht.2 fun S => ?_
    have : (1 : ℝ) ≤ M.cc S := by exact_mod_cast cc_pos (M := M) S
    linarith
  have a2 : ∫ t in (0 : ℝ)..u, Ex t (fun S => (M.cc S : ℝ) - 1)
      = (∫ t in (0 : ℝ)..u, Ex t fun S => (M.cc S : ℝ)) - u := by
    simp_rw [Ex_sub, Ex_const]
    rw [intervalIntegral.integral_sub (ii _ 0 u) (by simp)]
    simp
  linarith

/-- Small costs, upper bound. -/
lemma small_upper (hM : M.Simple) {d : ℕ} (hd0 : 1 ≤ d) (hd : ∀ v, d ≤ M.deg v) {J : ℕ}
    (hJ : 1 ≤ J) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (∫ t in (0 : ℝ)..u, Ex t fun S => (M.cc S : ℝ)) ≤ Fintype.card V / d * zeta3
      + Fintype.card V * u * (1 / J + J * (Real.exp (2 * u * J) - 1)) := by
  have hd1 : (0 : ℝ) < d := by exact_mod_cast hd0
  set A : ℝ := 1 / J + J * (Real.exp (2 * u * J) - 1) with hA
  have hphi : IntervalIntegrable (fun t => phi (d * t)) volume 0 u := by
    have := (phi_intervalIntegrable (a := 0) (b := d * u) le_rfl (by positivity)).comp_mul_left (c := (d : ℝ))
    simpa [hd1.ne'] using this
  have h1 : ∀ t ∈ Icc (0 : ℝ) u, Ex t (fun S => (M.cc S : ℝ))
      ≤ Fintype.card V * (phi (d * t) + A) := by
    intro t ht
    refine (cc_upper hM hd ht.1 (ht.2.trans hu1) hJ).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [hA, add_assoc]
    refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    refine sub_le_sub_right (Real.exp_le_exp.2 ?_) _
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (Nat.cast_nonneg _)
  refine (intervalIntegral.integral_mono_on hu (ii _ 0 u)
    ((hphi.add intervalIntegrable_const).const_mul _) h1).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hphi intervalIntegrable_const,
    intervalIntegral.integral_comp_mul_left _ hd1.ne', intervalIntegral.integral_const]
  have h2 := integral_phi_le (X := d * u) (by positivity)
  rw [mul_zero, smul_eq_mul, smul_eq_mul, sub_zero]
  have h3 : (Fintype.card V : ℝ) * ((d : ℝ)⁻¹ * ∫ x in (0 : ℝ)..(d * u), phi x)
      ≤ Fintype.card V * ((d : ℝ)⁻¹ * zeta3) := by gcongr
  calc _ = (Fintype.card V : ℝ) * ((d : ℝ)⁻¹ * ∫ x in (0 : ℝ)..(d * u), phi x)
        + Fintype.card V * u * A := by ring
    _ ≤ Fintype.card V * ((d : ℝ)⁻¹ * zeta3) + Fintype.card V * u * A := by linarith
    _ = _ := by ring

/-- Small costs, lower bound. -/
lemma small_lower {D : ℕ} (hD0 : 1 ≤ D) (hD : ∀ v, M.deg v ≤ D) {u : ℝ} (hu : 0 ≤ u)
    (hu1 : u < 1) :
    Fintype.card V / D * ((1 - u) * ∫ x in (0 : ℝ)..(D * u), phi x)
      ≤ ∫ t in (0 : ℝ)..u, Ex t fun S => (M.cc S : ℝ) := by
  have hD1 : (0 : ℝ) < D := by exact_mod_cast hD0
  have h1u : 0 < 1 - u := by linarith
  set c : ℝ := D / (1 - u) with hc
  have hc0 : 0 < c := by positivity
  have hphi : IntervalIntegrable (fun t => phi (c * t)) volume 0 u := by
    have := (phi_intervalIntegrable (a := 0) (b := c * u) le_rfl (by positivity)).comp_mul_left (c := c)
    simpa [hc0.ne'] using this
  have h1 : ∀ t ∈ Icc (0 : ℝ) u, Fintype.card V * phi (c * t) ≤ Ex t (fun S => (M.cc S : ℝ)) := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (cc_lower hD ht.1 (by linarith [ht.2]))
    refine phi_anti (mul_nonneg hD1.le (div_nonneg ht.1 h1t.le)) ?_
    rw [hc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD1.le
    exact div_le_div_of_nonneg_left ht.1 h1u (by linarith [ht.2])
  refine le_trans ?_ (intervalIntegral.integral_mono_on hu (hphi.const_mul _) (ii _ 0 u) h1)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hc0.ne',
    mul_zero, smul_eq_mul]
  have hle : (D : ℝ) * u ≤ c * u := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ h1u).2 (by nlinarith)) hu
  have h2 : ∫ x in (0 : ℝ)..(D * u), phi x ≤ ∫ x in (0 : ℝ)..(c * u), phi x := by
    have hDu : (0 : ℝ) ≤ D * u := by positivity
    rw [← intervalIntegral.integral_add_adjacent_intervals (phi_intervalIntegrable le_rfl hDu)
      (phi_intervalIntegrable hDu (hDu.trans hle))]
    have := intervalIntegral.integral_nonneg (μ := volume) (f := phi) hle fun x hx =>
      phi_nonneg (hDu.trans hx.1)
    linarith
  have h3 : c⁻¹ = (1 - u) / D := by rw [hc, inv_div]
  rw [h3]
  calc _ = (Fintype.card V : ℝ) * ((1 - u) / D * ∫ x in (0 : ℝ)..(D * u), phi x) := by ring
    _ ≤ _ := by gcongr

end MGraph
end SpanningTree
