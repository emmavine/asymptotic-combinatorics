module

public import HamBip.Zero.Disc

/-!
# `stepZeroFreeH`

The remainder, the disc `|t| ≤ j^η` with `η = etaZ`, and the Taylor polynomials.
-/

@[expose] public section

namespace HamBip.Zero

open Finset Equiv Polynomial Filter
open LatinSeq (Bip regs bsize NormBound Ymat pdens tendsto_bsize)
open LatinSeq.ZeroFree (lft rgt Ad Bm Bmat norm_Bmat side_cases lft_ne_rgt lft_inj rgt_inj)
open HamiltonDecompositions (etaZ saddleStep)
open scoped Classical Topology Matrix.Norms.L2Operator

noncomputable section

variable {n j : ℕ}

/-- `B = Y / n` as a complex matrix. -/
def Bc (n j : ℕ) (G : Bip n) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun c s => ((Bm n j G c s : ℝ) : ℂ)

theorem norm_Bc {G : Bip n} (h : NormBound 2 n j G) : ‖Bc n j G‖ ≤ 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have h1 := norm_Bmat h
  refine HamiltonDecompositions.norm_le_of_mulVec _ (by positivity) fun x => ?_
  have h2 := HamiltonDecompositions.sum_sq_mulVec (Bmat n j G) fun v => Fin.addCases (fun _ => 0) x v
  have splitC : ∀ f : Fin (n + n) → ℂ, ∑ v, f v = (∑ c, f (lft c)) + ∑ s, f (rgt s) := fun f => Fin.sum_univ_add f
  have split : ∀ f : Fin (n + n) → ℝ, ∑ v, f v = (∑ c, f (lft c)) + ∑ s, f (rgt s) := fun f => Fin.sum_univ_add f
  have xl : ∀ c : Fin n, (Fin.addCases (fun _ => 0) x (lft c) : ℂ) = 0 := fun c => Fin.addCases_left _
  have xr : ∀ s : Fin n, (Fin.addCases (fun _ => 0) x (rgt s) : ℂ) = x s := fun s => Fin.addCases_right _
  have e0 : ∀ c, (Matrix.mulVec (Bmat n j G) fun v => Fin.addCases (fun _ => 0) x v) (lft c) = (Matrix.mulVec (Bc n j G) x) c := fun c => by
    simp only [Matrix.mulVec, dotProduct, splitC, xl, xr, mul_zero, sum_const_zero, zero_add]
    refine sum_congr rfl fun s _ => ?_
    simp [Bmat, Bc]
  rw [split, split fun v => ‖(Fin.addCases (fun _ => 0) x v : ℂ)‖ ^ 2] at h2
  simp only [e0, xl, xr, norm_zero] at h2
  have s1 : (0 : ℝ) ≤ ∑ s, ‖x s‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have s2 : (0 : ℝ) ≤ ∑ s : Fin n, ‖(Matrix.mulVec (Bmat n j G) fun v => Fin.addCases (fun _ => 0) x v) (rgt s)‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ‖Bmat n j G‖ ^ 2 ≤ (2 * (j : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 := mul_le_mul_of_nonneg_right h3 s1
  have h5 : ∑ _c : Fin n, (0 : ℝ) ^ 2 = 0 := by simp
  rw [h5, zero_add] at h2
  linarith

theorem norm_ones : ‖(Matrix.of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ n := by
  refine HamiltonDecompositions.norm_le_of_mulVec _ (Nat.cast_nonneg _) fun x => ?_
  have e : ∀ c, (Matrix.mulVec (Matrix.of fun _ _ => 1 : Matrix (Fin n) (Fin n) ℂ) x) c = ∑ s, x s := fun c => by
    simp [Matrix.mulVec, dotProduct]
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ‖∑ s, x s‖ ^ 2 ≤ n * ∑ s, ‖x s‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun s => ‖x s‖)
    rwa [card_univ, Fintype.card_fin] at this
  calc (n : ℝ) * ‖∑ s, x s‖ ^ 2 ≤ n * (n * ∑ s, ‖x s‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **The remainder.** -/
theorem rm_le (hn : 1 ≤ n) (hj : 1 ≤ j) {G : Bip n} (h : NormBound 2 n j G) {t : ℂ}
    (hs : 24 * (‖t‖ + 1) * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ))) ≤ Real.exp (-4)) :
    ‖Rm fun c u => t * n * (Bm n j G c u : ℂ)‖ ≤ (n : ℝ) ^ (2 * n) * Real.exp (-(4 * n)) := by
  set β : ℝ := 2 * (j : ℝ) ^ (-(1 / 3 : ℝ)) with hβ
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  have β0 : 0 < β := by positivity
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have t0 : 0 ≤ ‖t‖ := norm_nonneg t
  set α : ℝ := (‖t‖ + 1) * n * β with hα
  have α0 : 0 < α := by positivity
  set A : Matrix (Fin n) (Fin n) ℂ := (t * n) • Bc n j G with hA
  have eA : ∀ c u, A c u = t * n * (Bm n j G c u : ℂ) := fun c u => rfl
  have nA : ‖A‖ ≤ α := by
    rw [hA, norm_smul, norm_mul, Complex.norm_natCast, hα]
    refine mul_le_mul ?_ (norm_Bc h) (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) n0.le
  have small : (‖t‖ + 1) * β ≤ 1 := by
    have : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    nlinarith
  have αn : α ≤ n := by
    calc α = (‖t‖ + 1) * β * n := by rw [hα]; ring
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right small n0.le
      _ = n := one_mul _
  set M : Matrix (Fin n) (Fin n) ℂ := (Matrix.of fun _ _ => 1) + A with hM
  have eM : ∀ c u, M c u = 1 + A c u := fun c u => rfl
  have nM : ‖M‖ ≤ 2 * n := (norm_add_le _ _).trans (by linarith [norm_ones (n := n)])
  have m0 : (0 : ℝ) < 2 * n := by positivity
  have a1 := ham_sum_le hn α0 m0 nA nM
  have a2 := ham_sum_le hn m0 α0 nM nA
  have a3 := ham_sum_le hn α0 α0 nA nA
  have e : (Rm fun c u => t * n * (Bm n j G c u : ℂ)) = ∑ q ∈ hp n, (∏ c, A c (q.1 c)) * ∏ c, M c (q.2 c) +
      ∑ q ∈ hp n, (∏ c, M c (q.1 c)) * ∏ c, A c (q.2 c) - ∑ q ∈ hp n, (∏ c, A c (q.1 c)) * ∏ c, A c (q.2 c) := rfl
  rw [e]
  set Z : ℝ := (8 * α * n) ^ n with hZ
  have b1 : (4 * α * (2 * n)) ^ n = Z := by rw [hZ]; congr 1; ring
  have b2 : (4 * (2 * n) * α) ^ n = Z := by rw [hZ]; congr 1; ring
  have b3 : (4 * α * α) ^ n ≤ Z := by
    refine pow_le_pow_left₀ (by positivity) ?_ n
    nlinarith
  rw [b1] at a1; rw [b2] at a2
  have tot := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a1 a2)) (a3.trans b3))
  refine tot.trans ?_
  have three : (3 : ℝ) ≤ 3 ^ n := by calc (3 : ℝ) = 3 ^ 1 := (pow_one _).symm
                                       _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have Z0 : 0 ≤ Z := by positivity
  calc Z + Z + Z = 3 * Z := by ring
    _ ≤ 3 ^ n * Z := mul_le_mul_of_nonneg_right three Z0
    _ = (n : ℝ) ^ (2 * n) * (24 * (‖t‖ + 1) * β) ^ n := by
        rw [hZ, ← mul_pow, pow_mul, ← mul_pow, hα]; congr 1; ring
    _ ≤ (n : ℝ) ^ (2 * n) * Real.exp (-4) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs n) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul]; congr 2; ring

/-! ## The polynomial `WH` -/

theorem aeval_WH (hn : 1 ≤ n) (G : Bip n) (t : ℂ) : aeval t (WH G (pdens n j)) =
    ((hp n).card : ℂ)⁻¹ * ∑ q ∈ hp n, (∏ c, (1 + t * n * (Bm n j G c (q.1 c) : ℂ))) * ∏ c, (1 + t * n * (Bm n j G c (q.2 c) : ℂ)) := by
  have nC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold WH
  rw [map_mul, map_sum, aeval_C]
  congr 1
  · simp
  · refine sum_congr rfl fun q _ => ?_
    rw [map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    simp only [map_mul, map_add, map_one, aeval_C, aeval_X, Complex.coe_algebraMap, LatinSeq.ZeroFree.Bm]
    push_cast
    field_simp

theorem natDegree_WH (G : Bip n) (p : ℝ) : (WH G p).natDegree ≤ 2 * n := by
  unfold WH
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun q _ => (natDegree_prod_le _ _).trans ?_)
  have one : ∀ y : ℝ, (1 + C y * X : ℝ[X]).natDegree ≤ 1 := fun y =>
    (natDegree_add_le _ _).trans (max_le (by simp) (by have := natDegree_C_mul_X_pow_le y 1; rwa [pow_one] at this))
  refine (sum_le_card_nsmul _ _ 2 fun c _ => (natDegree_mul_le).trans (add_le_add (one _) (one _))).trans ?_
  rw [card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **No zero for `|t| ≤ j^η`.** -/
theorem zeroFreeDisc (hH : HamCount) : ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n → ∀ G ∈ regs n j, NormBound 2 n j G →
    ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ etaZ → aeval t (WH G (pdens n j)) ≠ 0 := by
  obtain ⟨δ, hδ, hS⟩ := saddleStep
  have hη : (0 : ℝ) < etaZ := by norm_num [etaZ]
  have hη3 : (0 : ℝ) < 1 / 3 - etaZ := by norm_num [etaZ]
  set K : ℝ := max (2 / δ) 2 with hKd
  have hK : 2 ≤ K := le_max_right _ _
  have K0 : 0 < K := by linarith
  have hKδ : 2 / K ≤ δ := by
    rw [div_le_iff₀ K0]
    have := mul_le_mul_of_nonneg_left (le_max_left (2 / δ) 2) hδ.le
    have e : δ * (2 / δ) = 2 := by field_simp
    linarith
  have hb : Tendsto (fun n => (bsize n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tendsto_bsize
  have l1 : Tendsto (fun n => (bsize n : ℝ) ^ etaZ) atTop atTop := (tendsto_rpow_atTop hη).comp hb
  have l2 : Tendsto (fun n => (bsize n : ℝ) ^ (1 / 3 - etaZ)) atTop atTop := (tendsto_rpow_atTop hη3).comp hb
  filter_upwards [hS, twoColour, l1.eventually_ge_atTop (200 * K ^ 2), l2.eventually_ge_atTop (96 * Real.exp 4),
    tendsto_bsize.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hSn h2 a1 a2 hb1 hn j hj hjn G hG hNB t ht
  have hj1 : 1 ≤ j := hb1.trans hj
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have j0 : (0 : ℝ) < j := by linarith
  have hbj : (bsize n : ℝ) ≤ j := by exact_mod_cast hj
  have b1 : 200 * K ^ 2 ≤ (j : ℝ) ^ etaZ := a1.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hbj hη.le)
  have b2 : 96 * Real.exp 4 ≤ (j : ℝ) ^ (1 / 3 - etaZ) := a2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hbj hη3.le)
  set x : ℝ := (j : ℝ) ^ etaZ with hx
  have x1 : 1 ≤ x := Real.one_le_rpow j1 hη.le
  have x2 : (j : ℝ) ^ (2 * etaZ) = x * x := by rw [two_mul, Real.rpow_add j0]
  set r : ℝ := x * x / 50 with hr
  have r0 : 0 < r := by positivity
  have r100 : 100 * r = 2 * (j : ℝ) ^ (2 * etaZ) := by rw [x2, hr]; ring
  have hAL : ∀ z w : ℂ, ‖z‖ ≤ r → ‖w‖ ≤ r → AL (Bm n j G) z w ≠ 0 := fun z w hz hw =>
    AL_ne_zero (Bm n j G) z w (by omega) r0 (fun u v hu hv => by
      rw [← Lp_eq]; exact h2 j hj hjn G hG hNB u v (by rw [← r100]; exact hu) (by rw [← r100]; exact hv)) hz hw
  have ht' : ‖t‖ ≤ r / (4 * K ^ 2) := by
    refine ht.trans ?_
    rw [le_div_iff₀ (by positivity), hr]
    have := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ x)
    linarith
  have hsm : 24 * (‖t‖ + 1) * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ))) ≤ Real.exp (-4) := by
    have c1 : ‖t‖ + 1 ≤ 2 * x := by linarith
    have c2 : x * (j : ℝ) ^ (-(1 / 3 : ℝ)) = ((j : ℝ) ^ (1 / 3 - etaZ))⁻¹ := by
      rw [hx, ← Real.rpow_add j0, ← Real.rpow_neg j0.le]; congr 1; ring
    have c3 : ((j : ℝ) ^ (1 / 3 - etaZ))⁻¹ ≤ (96 * Real.exp 4)⁻¹ := inv_anti₀ (by positivity) b2
    have p0 : 0 ≤ (j : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
    calc 24 * (‖t‖ + 1) * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 24 * (2 * x) * (2 * (j : ℝ) ^ (-(1 / 3 : ℝ))) := by gcongr
      _ = 96 * (x * (j : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
      _ ≤ 96 * (96 * Real.exp 4)⁻¹ := by rw [c2]; exact mul_le_mul_of_nonneg_left c3 (by norm_num)
      _ = Real.exp (-4) := by rw [Real.exp_neg, mul_inv]; ring
  have main := disc (Bm n j G) hn hSn hK hKδ r0 hAL ht' (rm_le hn hj1 hNB hsm)
  rw [aeval_WH hn]
  refine mul_ne_zero (inv_ne_zero ?_) main
  rw [hH n hn]
  exact_mod_cast (Nat.mul_pos n.factorial_pos (n - 1).factorial_pos).ne'

/-- **Lemma 7.1.** The hypothesis `ForestCount` is not used. -/
theorem stepZeroFreeH : StepZeroFreeH := by
  intro hH _
  set η : ℝ := etaZ with hηd
  have hη : 0 < η := by rw [hηd]; norm_num [etaZ]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 200 * 5 := ⟨_, rfl⟩
  set c : ℝ := 2 ^ (200 * 5) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨η, hη, ⌈1000 / η⌉₊, 4 * c, fun L hL => ?_⟩
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  filter_upwards [zeroFreeDisc hH, hlim.eventually_ge_atTop 2, tendsto_bsize.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn h2 hb hn0 j hj hjn G hG hNB
  have hz : ∀ t : ℂ, ‖t‖ ≤ (j : ℝ) ^ η → aeval t (WH G (pdens n j)) ≠ 0 := hn j hj hjn G hG hNB
  refine ⟨hz, ?_⟩
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hb.trans hj
  have hR : (2 : ℝ) ≤ (j : ℝ) ^ η := h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hη.le)
  have h0 : (WH G (pdens n j)).eval 0 = 1 := by
    have h : ((hp n).card : ℝ) ≠ 0 := by
      rw [hH n hn0]; exact_mod_cast (Nat.mul_pos n.factorial_pos (n - 1).factorial_pos).ne'
    simp [WH, eval_finsetSum, eval_prod, h]
  refine (OneFactorizations.log_eval_one_approx _ h0 _ hR hz L).trans ?_
  have hLη : (m : ℝ) ≤ η * ((L + 1 : ℕ) : ℝ) := by
    have h1 : 1000 / η ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL)
    rw [div_le_iff₀ hη] at h1
    have h2 : (m : ℝ) = 1000 := by rw [hm]; norm_num
    rw [h2]; push_cast; linarith
  have hpow : (j : ℝ) ^ m ≤ ((j : ℝ) ^ η) ^ (L + 1) := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ η), ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj1 hLη
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hN : (n : ℝ) ^ 5 ≤ c * (j : ℝ) ^ m := by
    have h8 : (n : ℝ) ^ ((1 : ℝ) / 200) ≤ 2 * j := by
      have h9 := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 200))
      have h10 : (bsize n : ℝ) ≤ j := by exact_mod_cast hj
      have h11 : (n : ℝ) ^ ((1 : ℝ) / 200) < bsize n + 1 := h9
      linarith
    have e : ((n : ℝ) ^ ((1 : ℝ) / 200)) ^ (200 * 5) = (n : ℝ) ^ 5 := by
      rw [pow_mul, one_div, show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_inv_natCast_pow hn0'.le (by norm_num)]
    rw [← e, hc, hm, ← mul_pow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hn0'.le _) h8 _
  have hdeg : ((WH G (pdens n j)).natDegree : ℝ) ≤ 2 * n := by exact_mod_cast natDegree_WH G (pdens n j)
  have hN5 : (n : ℝ) ^ 5 ≤ c * ((j : ℝ) ^ η) ^ (L + 1) := hN.trans (mul_le_mul_of_nonneg_left hpow hc0)
  have hX : (0 : ℝ) < ((j : ℝ) ^ η) ^ (L + 1) := by positivity
  rw [inv_pow]
  generalize ((j : ℝ) ^ η) ^ (L + 1) = X at hN5 hX ⊢
  generalize ((WH G (pdens n j)).natDegree : ℝ) = D at hdeg ⊢
  generalize (n : ℝ) = N at hN5 hn0' hdeg ⊢
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hX (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hdeg (pow_nonneg hn0'.le 4)
  have h2 : 2 * N * N ^ 4 = 2 * N ^ 5 := by ring
  rw [h2] at h1
  clear_value c
  linarith

end

end HamBip.Zero
