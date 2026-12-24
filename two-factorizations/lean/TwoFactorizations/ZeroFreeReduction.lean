module

public import TwoFactorizations.Skeleton
public import OneFactorizations.ColourNorm.ZeroReduction

/-!
# `ZeroFree`: reduction to the non-vanishing of `W_G`, and the edge expansion of `W_G`

`zeroFree_of_disc` reduces the step `ZeroFree` to `ZeroFreeDisc`, which is proved in
`ZeroFreeMain.lean`. The bound on
`log W(1) - Λ_G` follows from the zero-free disc alone (`W_G` has degree at most `N`); no estimate `log W = o(N)` is
needed.
-/

@[expose] public section

namespace TwoFactorizations

open Finset Filter Polynomial
open OneFactorizations (regs Ymat)
open scoped Classical Topology

noncomputable section

/-- The non-vanishing part of `ZeroFree`. -/
def ZeroFreeDisc : Prop :=
  ∃ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
    ∀ G ∈ regs (2 * n + 1) (2 * j), NormBound 2 n j G →
      ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → Polynomial.aeval t (Wpoly G (pdens n j)) ≠ 0

theorem card_edgePairs_le_of_mem {N : ℕ} {F : SimpleGraph (Fin N)} (hF : F ∈ regs N 2) :
    (edgePairs F).card ≤ N := by
  have hdeg : ∀ u : Fin N, F.degree u = 2 := fun u => by
    have h := (mem_regs.1 hF) u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    convert h
  have h1 : (edgePairs F).card ≤ F.edgeFinset.card := by
    refine card_le_card_of_injOn (fun q => s(q.1, q.2)) (fun q hq => ?_) (fun a ha b hb hab => ?_)
    · have := (mem_filter.1 hq).2.2
      simpa using this
    · have ha' := (mem_filter.1 ha).2.1
      have hb' := (mem_filter.1 hb).2.1
      rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rw [h1, h2] at ha'
        exact absurd (ha'.trans hb') (lt_irrefl _)
  have h2 := F.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

theorem natDegree_Wpoly_le {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) : (Wpoly G p).natDegree ≤ N := by
  unfold Wpoly
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun F hF => ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun q _ => ?_).trans ?_
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · simpa using card_edgePairs_le_of_mem hF

theorem eval_zero_Wpoly {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ)
    (h : (Wpoly G p).eval 0 ≠ 0) : (Wpoly G p).eval 0 = 1 := by
  have e : (Wpoly G p).eval 0 = ((regs N 2).card : ℝ)⁻¹ * (regs N 2).card := by
    simp [Wpoly, eval_finsetSum, eval_prod]
  rw [e] at h ⊢
  exact inv_mul_cancel₀ fun hc => h (by rw [hc]; simp)

/-- The edge expansion of `W_G`: the coefficient of `t^k` is a sum over the sets `S` of `k` edges of the
proportion of 2-factors which contain `S`, times `∏_{e ∈ S} Y_e`. -/
theorem coeff_Wpoly {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) (k : ℕ) :
    (Wpoly G p).coeff k = ((regs N 2).card : ℝ)⁻¹ *
      ∑ S ∈ powersetCard k (edgePairs (⊤ : SimpleGraph (Fin N))),
        (((regs N 2).filter fun F => S ⊆ edgePairs F).card : ℝ) * ∏ q ∈ S, Ymat G p q.1 q.2 := by
  unfold Wpoly
  rw [coeff_C_mul, finsetSum_coeff]
  congr 1
  have h1 : ∀ F : SimpleGraph (Fin N),
      (∏ q ∈ edgePairs F, (1 + C (Ymat G p q.1 q.2) * X)).coeff k =
        ∑ S ∈ powersetCard k (edgePairs (⊤ : SimpleGraph (Fin N))),
          if S ⊆ edgePairs F then ∏ q ∈ S, Ymat G p q.1 q.2 else 0 := by
    intro F
    have hsub : edgePairs F ⊆ edgePairs (⊤ : SimpleGraph (Fin N)) := by
      intro q hq
      simp only [edgePairs, mem_filter, mem_univ, true_and, SimpleGraph.top_adj] at hq ⊢
      exact ⟨hq.1, hq.1.ne⟩
    have hfil : (powersetCard k (edgePairs (⊤ : SimpleGraph (Fin N)))).filter (· ⊆ edgePairs F) =
        powersetCard k (edgePairs F) := by
      ext S
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hsub, h.2⟩, h.1⟩⟩
    rw [← sum_filter, hfil, prod_one_add, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, ← map_prod, prod_const, coeff_C_mul_X_pow]
    by_cases h : S.card = k
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem rpow_le_two_mul_bsize {n : ℕ} (h : 1 ≤ bsize n) :
    ((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * bsize n := by
  have h1 : ((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := by
    unfold bsize; exact Nat.lt_floor_add_one _
  have h2 : (1 : ℝ) ≤ bsize n := by exact_mod_cast h
  linarith

/-- `N^q ≤ 2^(200 q) j^(200 q)` for `j ≥ b`. -/
theorem pow_le_of_bsize_le {n j : ℕ} (h : 1 ≤ bsize n) (hj : bsize n ≤ j) (q : ℕ) :
    ((2 * n + 1 : ℕ) : ℝ) ^ q ≤ 2 ^ (200 * q) * (j : ℝ) ^ (200 * q) := by
  have e : (((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200)) ^ (200 * q) = ((2 * n + 1 : ℕ) : ℝ) ^ q := by
    rw [pow_mul, one_div, show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num,
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by norm_num)]
  rw [← e, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ((rpow_le_two_mul_bsize h).trans ?_) _
  have : (bsize n : ℝ) ≤ j := by exact_mod_cast hj
  linarith

theorem zeroFree_of_disc (h : ZeroFreeDisc) : ZeroFree := by
  obtain ⟨η, hη, h⟩ := h
  set L : ℕ := ⌈1000 / η⌉₊ with hL
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 200 * 5 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ n j : ℕ, 1 ≤ bsize n → bsize n ≤ j →
      ((2 * n + 1 : ℕ) : ℝ) ^ 5 ≤ c * (j : ℝ) ^ m :=
    ⟨_, fun n j h hj => by rw [hm]; exact pow_le_of_bsize_le h hj 5⟩
  refine ⟨η, hη, L, 2 * c, ?_⟩
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  filter_upwards [h, hlim.eventually_ge_atTop 2, tendsto_bsize.eventually_ge_atTop 1] with n hn h2 hb
    j hj hjd G hG hNB
  have hz := hn j hj hjd G hG hNB
  refine ⟨hz, ?_⟩
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hb.trans hj
  have hR : (2 : ℝ) ≤ (j : ℝ) ^ η :=
    h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hη.le)
  have h0 : (Wpoly G (pdens n j)).eval 0 = 1 := by
    refine eval_zero_Wpoly G _ fun h0 => hz 0 (by rw [norm_zero]; positivity) ?_
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, h0, map_zero]
  unfold Ptaylor
  refine (OneFactorizations.log_eval_one_approx _ h0 _ hR hz L).trans ?_
  have hLη : (m : ℝ) ≤ η * ((L + 1 : ℕ) : ℝ) := by
    have h1 : 1000 / η ≤ L := by rw [hL]; exact Nat.le_ceil _
    rw [div_le_iff₀ hη] at h1
    have h2 : (m : ℝ) = 1000 := by rw [hm]; norm_num
    rw [h2]
    push_cast
    linarith
  have hpow : (j : ℝ) ^ m ≤ ((j : ℝ) ^ η) ^ (L + 1) := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ η), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj1 hLη
  have hN := hc n j hb hj
  have hN0 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n + 1)
  have hdeg : ((Wpoly G (pdens n j)).natDegree : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast natDegree_Wpoly_le G (pdens n j)
  have hc0 : 0 ≤ c := by
    have h2' : (0 : ℝ) < (j : ℝ) ^ m := pow_pos (by linarith) _
    exact (pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos hN0 5) hN) h2'.le).le
  have hN5 : ((2 * n + 1 : ℕ) : ℝ) ^ 5 ≤ c * ((j : ℝ) ^ η) ^ (L + 1) :=
    hN.trans (mul_le_mul_of_nonneg_left hpow hc0)
  have hX : (0 : ℝ) < ((j : ℝ) ^ η) ^ (L + 1) := by positivity
  rw [inv_pow]
  generalize ((j : ℝ) ^ η) ^ (L + 1) = X at hN5 hX ⊢
  generalize ((2 * n + 1 : ℕ) : ℝ) = N at hN5 hN0 hdeg ⊢
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hX (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hdeg (pow_nonneg hN0.le 4)
  rw [← pow_succ'] at h1
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans hN5) two_pos.le

end

end TwoFactorizations
