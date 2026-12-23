module

public import Ruskey.Main
public import Ruskey.Orientations

/-!
# The number of Hamiltonian cycles

Lower bound: entropy of the realized law. Upper bound: Bregman's inequality for the permutations along the edges.
-/

@[expose] public section

namespace Ruskey

open Finset Realization Filter Topology

/-! ## Elementary estimates -/

lemma log_factorial_le (r : ℕ) (hr : 1 ≤ r) : Real.log r.factorial ≤ r * Real.log r - r + Real.log r + 1 := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (r + 1) / r by positivity)
    rw [Real.log_div (by positivity) hr0.ne'] at h1
    have h2 : 1 - (((r : ℝ) + 1) / r)⁻¹ = 1 / (r + 1) := by field_simp; ring
    rw [h2, div_le_iff₀ (by positivity)] at h1
    nlinarith

lemma bregman_term_le {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) {q : ℝ} (hq : (r : ℝ)⁻¹ ≤ q) :
    Bregman.g r ≤ Real.log r - 1 + (Real.log n * q + q) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold Bregman.g
  rw [div_le_iff₀ hr0]
  have h1 := log_factorial_le r hr
  have h2 : Real.log r ≤ Real.log n := Real.log_le_log hr0 (by exact_mod_cast hrn)
  have h3 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have h4 : 1 ≤ q * r := by rwa [inv_le_iff_one_le_mul₀ hr0] at hq
  nlinarith

section Aux

variable {α : Type} [Fintype α] [PartialOrder α]

local notation "n" => Fintype.card α

open Classical in
lemma card_nbrs (x : LinExt α) : Bregman.deg (extGraph α).Adj x = jumps x := by
  have h1 := deg_eq x
  have h2 : (exSys α).deg x = ((univ.filter fun k => Free x k).card : ℝ) := by
    unfold LocalSys.deg LocalSys.av
    rw [card_filter]; push_cast
    refine sum_congr rfl fun k _ => ?_
    change (if mv k x = x then (0 : ℝ) else 1) = _
    by_cases h : Free x k
    · rw [if_pos h, if_neg (mv_ne_iff.2 h)]
    · rw [if_neg h, if_pos (mv_not_free h)]
  rw [h2] at h1
  have h3 : (univ.filter fun k => Free x k).card = jumps x := by exact_mod_cast h1
  rw [← h3]
  unfold Bregman.deg
  have e : univ.filter ((extGraph α).Adj x) = (univ.filter fun k => Free x k).image fun k => mv k x := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    rw [adj_iff]
    constructor
    · rintro ⟨k, rfl, h⟩; exact ⟨k, mv_ne_iff.1 h, rfl⟩
    · rintro ⟨k, h, rfl⟩; exact ⟨k, rfl, mv_ne_iff.2 h⟩
  rw [e, card_image_of_injOn]
  intro i hi j _ hij
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi
  exact mv_inj i j x hij (mv_ne_iff.2 hi)

/-- Entropy of the matrix. -/
lemma matEntropy_ge {W : LinExt α → LinExt α → ℝ} {C a : ℝ} (hC : 0 ≤ C) (hn : 1 ≤ n) (ha : 0 < a)
    (hE : EdgeMatrix (exSys α) n a C (fun _ => 0) W) (hj : ∀ x : LinExt α, (n : ℝ) ^ a ≤ (exSys α).deg x) :
    ∑ x : LinExt α, Real.log (jumps x) - (C + 1) * (n : ℝ) ^ (-a) * Fintype.card (LinExt α) ≤ matEntropy W := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set q := (n : ℝ) ^ (-a) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hn0 _
  have hrow : ∀ x, Real.log (jumps x) - (C + 1) * q ≤ ∑ y, Real.negMulLog (W x y) := by
    intro x
    have h1 : ∀ y, W x y * (Real.log (jumps x) - (C + 1) * q) ≤ Real.negMulLog (W x y) := by
      intro y
      by_cases h : W x y = 0
      · rw [h]; simp
      have hW0 : 0 < W x y := lt_of_le_of_ne (hE.nonneg x y) (Ne.symm h)
      obtain ⟨k, hk, hk'⟩ := (hE.supp x y).1 h
      have hdx : 0 < (exSys α).deg x := (Real.rpow_pos_of_pos hn0 a).trans_le (hj x)
      have hdy : 0 < (exSys α).deg y := (Real.rpow_pos_of_pos hn0 a).trans_le (hj y)
      have hyq : ((exSys α).deg y)⁻¹ ≤ q := by
        rw [hq, Real.rpow_neg hn0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hn0 a) (hj y)
      have h2 := (abs_le.1 (hE.close x y ⟨k, hk, hk'⟩)).2
      have h3 := (abs_le.1 ((exSys α).abs_D_deg_le k x)).1
      simp only [LocalSys.D, hk] at h3
      -- `w0 ≤ (1 + q) / deg x`
      have h4 : (exSys α).w0 x y ≤ (1 + q) * ((exSys α).deg x)⁻¹ := by
        have h5 : ((exSys α).deg y)⁻¹ ≤ (1 + 2 * q) * ((exSys α).deg x)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hdx]
          have h6 : (exSys α).deg x ≤ (exSys α).deg y + 2 := by linarith
          calc ((exSys α).deg y)⁻¹ * (exSys α).deg x ≤ ((exSys α).deg y)⁻¹ * ((exSys α).deg y + 2) :=
                mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 hdy.le)
            _ = 1 + 2 * ((exSys α).deg y)⁻¹ := by field_simp
            _ ≤ 1 + 2 * q := by linarith
        unfold LocalSys.w0
        linarith
      have h7 : W x y ≤ Real.exp ((C + 1) * q) * ((exSys α).deg x)⁻¹ := by
        have h8 : W x y ≤ (1 + C * q) * (exSys α).w0 x y := by linarith
        have h9 : (1 + C * q) * (1 + q) ≤ Real.exp ((C + 1) * q) := by
          have e : (C + 1) * q = C * q + q := by ring
          rw [e, Real.exp_add]
          have := Real.add_one_le_exp (C * q)
          have := Real.add_one_le_exp q
          exact mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
        refine h8.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h9 (inv_nonneg.2 hdx.le)
      have h10 : Real.log (W x y) ≤ (C + 1) * q - Real.log (jumps x) := by
        have := Real.log_le_log hW0 h7
        rwa [Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero hdx.ne'), Real.log_exp, Real.log_inv, deg_eq,
          ← sub_eq_add_neg] at this
      unfold Real.negMulLog
      nlinarith
    refine le_trans (le_of_eq ?_) (sum_le_sum fun y _ => h1 y)
    rw [← sum_mul, hE.row]; ring
  unfold matEntropy
  refine le_trans (le_of_eq ?_) (sum_le_sum fun x _ => hrow x)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; ring

end Aux

/-- At most two circuits have the same edges. -/
lemma card_hamCircuits_le {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {W : V → V → ℝ}
    (hW : ∀ x y, W x y ≠ 0 → G.Adj x y) (h3 : 3 ≤ Fintype.card V) :
    (Applications.Counting.hamCircuits W).card ≤ 2 * (hamCycles G).ncard := by
  classical
  obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h1 : (Applications.Counting.hamCircuits W).card ≤
      2 * ((Applications.Counting.hamCircuits W).image Applications.Counting.edgesOf).card := by
    refine card_le_mul_card_image _ 2 fun E hE => ?_
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hE
    refine (card_le_card (t := {σ, σ⁻¹}) fun τ hτ => ?_).trans card_le_two
    rw [mem_filter] at hτ
    rw [mem_insert, mem_singleton]
    exact Applications.Counting.eq_or_eq_inv_of_edgesOf (Applications.Counting.mem_hamCircuits.1 hσ).1
      (Applications.Counting.mem_hamCircuits.1 hτ.1).1 h3 hτ.2
  refine h1.trans (Nat.mul_le_mul_left 2 ?_)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun E hE => ?_) (Set.toFinite _)
  obtain ⟨σ, hσ, rfl⟩ := mem_image.1 (mem_coe.1 hE)
  have h2 := Applications.Counting.mem_hamCircuits.1 hσ
  obtain ⟨p, hp⟩ := Applications.Counting.exists_isHamiltonianCycle h2.1 (fun x => hW _ _ (h2.2 x)) h3 a
  exact ⟨a, p, hp⟩

/-- **The number of Hamiltonian cycles.** -/
theorem counting : CountingTheorem := by
  classical
  intro a ha
  obtain ⟨n₁, C, C₀, ε, hC, hε, H1⟩ := balanced_law a ha
  obtain ⟨n₂, hn₂, H2⟩ := exists_card_ge a ha
  have ha' : 0 < min a 1 := lt_min ha one_pos
  set c := min a 1 with hc
  refine ⟨max n₁ n₂, fun m => |ε m| + (C + 1) * (m : ℝ) ^ (-c) + (m : ℝ) ^ (-(1 : ℝ)) +
    (Real.log m * (m : ℝ) ^ (-c) + (m : ℝ) ^ (-c)), ?_, fun α _ _ hn hj hgap => ?_⟩
  · have h := ((hε.abs.add ((tendsto_rpow_neg_nat ha').const_mul (C + 1))).add
      (tendsto_rpow_neg_nat one_pos)).add ((tendsto_log_mul_rpow ha').add (tendsto_rpow_neg_nat ha'))
    simpa using h
  simp only [max_le_iff] at hn
  have h2n : 2 ≤ Fintype.card α := hn₂.trans hn.2
  have hn0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have h7 := H2 α hn.2 hj
  have hpow : Fintype.card α ≤ Fintype.card α ^ 7 := Nat.le_self_pow (by norm_num) _
  have h27 : 2 ^ 7 ≤ Fintype.card α ^ 7 := Nat.pow_le_pow_left h2n 7
  have hN3 : 3 ≤ Fintype.card (LinExt α) := by omega
  have hNn : Fintype.card α ≤ Fintype.card (LinExt α) := by omega
  obtain ⟨W, cls, ν, hE, hν⟩ := H1 α hn.1 hj hgap
  have hj' := jumps_min (by omega) hj
  set N : ℝ := ((Fintype.card (LinExt α) : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast (by omega : 0 < Fintype.card (LinExt α))
  set H : ℝ := ((hamCycles (extGraph α)).ncard : ℝ) with hH
  set q := (Fintype.card α : ℝ) ^ (-c) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hn0 _
  -- lower bound
  have hWG : ∀ x y, W x y ≠ 0 → (extGraph α).Adj x y := fun x y h => adj_iff.2 ((hE.supp x y).1 h)
  have k1 : Real.exp (matEntropy W - N - ε (Fintype.card α) * N) ≤ 2 * H := by
    refine (Real.exp_le_exp.2 hν.ent).trans ((Applications.Counting.exp_entropy_le_card ν
      (Applications.Counting.hamCircuits W) hν.law.nonneg hν.law.sum_one fun σ hσ =>
        Applications.Counting.mem_hamCircuits.2 (hν.law.supp σ hσ)).trans ?_)
    rw [hH]; exact_mod_cast card_hamCircuits_le hWG hN3
  have hH0 : 0 < H := by linarith [Real.exp_pos (matEntropy W - N - ε (Fintype.card α) * N)]
  have k2 : matEntropy W - N - ε (Fintype.card α) * N ≤ Real.log 2 + Real.log H := by
    rw [← Real.log_mul two_ne_zero hH0.ne', Real.le_log_iff_exp_le (by positivity)]; exact k1
  have k3 := matEntropy_ge hC (by omega) ha' hE hj'
  have k4 : Real.log 2 ≤ (Fintype.card α : ℝ) ^ (-(1 : ℝ)) * N := by
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    refine h1.trans ?_
    rw [Real.rpow_neg_one, ← div_eq_inv_mul, le_div_iff₀ hn0, one_mul, hN]
    exact_mod_cast hNn
  have k5 : ε (Fintype.card α) * N ≤ |ε (Fintype.card α)| * N := mul_le_mul_of_nonneg_right (le_abs_self _) hN0.le
  -- upper bound
  have k6 : Real.log H ≤ ∑ x : LinExt α, (Real.log (jumps x) - 1) + (Real.log (Fintype.card α) * q + q) * N := by
    have h1 := two_mul_ncard_le_card_good (extGraph α)
    have h2 : H ≤ ((Bregman.good (extGraph α).Adj).card : ℝ) := by
      rw [hH]; exact_mod_cast (by omega : (hamCycles (extGraph α)).ncard ≤ (Bregman.good (extGraph α).Adj).card)
    have h3 : 0 < (Bregman.good (extGraph α).Adj).card := by exact_mod_cast hH0.trans_le h2
    refine (Real.log_le_log hH0 h2).trans ((Bregman.claim_all _ _ _ _ rfl h3).trans ?_)
    have h4 : ∑ x : LinExt α, (Real.log (jumps x) - 1) + (Real.log (Fintype.card α) * q + q) * N =
        ∑ x : LinExt α, (Real.log (jumps x) - 1 + (Real.log (Fintype.card α) * q + q)) := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring
    rw [h4]
    refine sum_le_sum fun x _ => ?_
    rw [card_nbrs]
    have h5 := hj' x
    have h6 := (exSys α).deg_le x
    rw [deg_eq] at h5 h6
    have h7 : 0 < (Fintype.card α : ℝ) ^ c := Real.rpow_pos_of_pos hn0 _
    refine bregman_term_le ?_ ?_ ?_
    · exact_mod_cast h7.trans_le h5
    · have : jumps x ≤ Fintype.card α - 1 := by exact_mod_cast h6
      omega
    · rw [hq, Real.rpow_neg hn0.le]; exact inv_anti₀ h7 h5
  have k7 : ∑ x : LinExt α, (Real.log (jumps x) - 1) = ∑ x : LinExt α, Real.log (jumps x) - N := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hlog : 0 ≤ Real.log (Fintype.card α) := Real.log_natCast_nonneg _
  have p1 : 0 ≤ (Real.log (Fintype.card α) * q + q) * N := by positivity
  have p2 : 0 ≤ |ε (Fintype.card α)| * N := by positivity
  have p3 : 0 ≤ (C + 1) * q * N := by positivity
  have p4 : 0 ≤ (Fintype.card α : ℝ) ^ (-(1 : ℝ)) * N := by positivity
  rw [abs_le]
  constructor
  · rw [k7]; linarith
  · linarith

end Ruskey
