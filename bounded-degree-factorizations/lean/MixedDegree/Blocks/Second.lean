module

public import MixedDegree.Blocks.Prob

@[expose] public section

/-!
# The number of simple data is at most `(1+o(1)) e^(-A) ∏ Cm`

All the estimates of the margins: with `X = N^(1/100)` and total size `T ≤ X`, one takes `r = X^(-40)`
(the `δ = N^(-2/5)` of the paper) and `η = X^(-10)`.
-/

namespace MixedDegree.Blocks

open Finset Equiv Filter Topology MeasureTheory BoundedDegree
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

variable {N k t : ℕ} {m : Fin t → ℕ} {a : (ι : Fin t) → Fin (m ι) → ℕ} {b : Fin k → ℕ}

/-- The main term of one block. -/
def Cm (N : ℕ) (b : Fin k → ℕ) : ℝ := Kf N b * (2 ^ (2 * (k - 1) + 1) * Gb N b)

lemma Gb_pos (hb : ∀ i, 0 < b i) (hs : 3 ≤ ∑ i, b i) (hN : 0 < N) : 0 < Gb N b := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  exact mul_pos (inv_pos.2 (det_Tb_pos hb (m_pos (b := b) (by omega)) hs))
    (pow_pos (Real.sqrt_pos.2 (div_pos (by positivity) NR)) _)

lemma Cm_pos (hb : ∀ i, 0 < b i) (hs : 3 ≤ ∑ i, b i) (hN : 0 < N) : 0 < Cm N b :=
  mul_pos (Kf_pos hb (by omega) hN) (mul_pos (pow_pos two_pos _) (Gb_pos hb hs hN))

/-- The bracket of the main estimate tends to `1`. -/
lemma tendsto_bracket : Tendsto (fun x : ℝ => Real.exp (500 * x ^ (-8 : ℤ)) * (1 + Real.exp (-x)) ^ 2
    + 5 * Real.exp (-x)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-8 : ℤ)) atTop (𝓝 0) := tendsto_zpow_atTop_zero (by norm_num)
  have h2 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 := (((h1.const_mul 500).rexp).mul ((h2.const_add 1).pow 2)).add (h2.const_mul 5)
  simpa using h3

lemma card_le_size (hb : ∀ i, 0 < b i) : k ≤ ∑ i, b i := by
  have := sum_le_sum (s := univ) fun i (_ : i ∈ univ) => Nat.succ_le_of_lt (hb i)
  simpa using this

lemma A0_bounds (hb : ∀ i, 0 < b i) (hs : 3 ≤ ∑ i, b i) :
    0 ≤ A0 b ∧ A0 b ≤ ((∑ i, b i : ℕ) : ℝ) ^ 2 := by
  have s2 : (2 : ℝ) ≤ ((∑ i, b i : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ ∑ i, b i by omega)
  have ks : (k : ℝ) ≤ ((∑ i, b i : ℕ) : ℝ) := by exact_mod_cast card_le_size hb
  have k1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast m_pos (b := b) (by omega)
  unfold A0
  set s : ℝ := ((∑ i, b i : ℕ) : ℝ)
  have d1 : 0 < s - 1 := by linarith
  refine ⟨add_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (div_nonneg (sq_nonneg _) (by positivity)), ?_⟩
  have t1 : (s - k) ^ 2 / (2 * (s - 1)) ≤ s := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : (s - k) ^ 2 ≤ (s - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have t2 : (s ^ 2 - 2 * s + k) ^ 2 / (4 * (s - 1) ^ 2) ≤ s ^ 2 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : 0 ≤ s ^ 2 - 2 * s + k := by nlinarith
    have h1 : s ^ 2 - 2 * s + k ≤ s * (s - 1) := by nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 2
    nlinarith
  have : s ≤ s ^ 2 / 2 := by nlinarith
  nlinarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **The number of simple data is at most `(1+o(1)) e^(-A) ∏ Cm`.** -/
theorem main_sum (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (t : ℕ) (m : Fin t → ℕ) (a : (ι : Fin t) → Fin (m ι) → ℕ),
      (∀ ι i, 0 < a ι i) → (∀ ι i, Even (N * a ι i)) → (∀ ι, bN N ≤ sz a ι) →
      (tz a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) → 1 ≤ t → t ≤ 2 →
      (∀ ι, 3 ≤ sz a ι) ∧
      ∑ π : Fam N a, ((simpleB π).card : ℝ) ≤ (1 + δ) * Real.exp (-Asum a) * ∏ ι, Cm N (a ι) := by
  have hX : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 200)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hX.eventually (tendsto_bracket.eventually (ge_mem_nhds (show (1 : ℝ) < 1 + δ by linarith))),
    hX.eventually (eventually_ge_atTop (3000000 : ℝ)), hY.eventually (eventually_ge_atTop (4 : ℝ)),
    eventually_ge_atTop 1] with N hbr hXN hYN hN1
  intro t m a ha heven hb hT ht ht2
  obtain ⟨X, hXX⟩ : ∃ X : ℝ, X = (N : ℝ) ^ ((1 : ℝ) / 100) := ⟨_, rfl⟩
  rw [← hXX] at hbr hXN hT
  have X6 : (3000000 : ℝ) ≤ X := hXN
  have X1 : (1 : ℝ) ≤ X := le_trans (by norm_num) X6
  have X0 : (0 : ℝ) < X := by linarith
  have NR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have NX : (N : ℝ) = X ^ 100 := by
    rw [hXX, ← Real.rpow_natCast, ← Real.rpow_mul NR.le]
    norm_num
  have pw : ∀ {i j : ℕ}, i ≤ j → X ^ i ≤ X ^ j := fun h => pow_le_pow_right₀ X1 h
  have b3 : 3 ≤ bN N := Nat.le_floor (show ((3 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 200) by
    push_cast; linarith)
  have s3 : ∀ ι, 3 ≤ sz a ι := fun ι => b3.trans (hb ι)
  have s2 : ∀ ι, 2 ≤ sz a ι := fun ι => by have := s3 ι; omega
  refine ⟨s3, ?_⟩
  have ht0 : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hT0 : 0 < tz a := by
    obtain ⟨ι⟩ := ht0
    have h1 := sz_le_tz (a := a) ι
    have h2 := s3 ι
    exact lt_of_lt_of_le (by norm_num) (le_trans h2 h1)
  have TR : (1 : ℝ) ≤ (tz a : ℝ) := by exact_mod_cast hT0
  have T0 : (0 : ℝ) ≤ (tz a : ℝ) := Nat.cast_nonneg _
  have sX : ∀ ι, ((sz a ι : ℕ) : ℝ) ≤ X := fun ι =>
    le_trans (by exact_mod_cast sz_le_tz (a := a) ι) hT
  have sR : ∀ ι, (3 : ℝ) ≤ (sz a ι : ℕ) := fun ι => by exact_mod_cast s3 ι
  have mX : ∀ ι, (m ι : ℝ) ≤ X := fun ι =>
    le_trans (by exact_mod_cast card_le_size (ha ι)) (sX ι)
  have m2 : ∀ ι, (m ι : ℝ) ^ 2 ≤ X ^ 2 := fun ι => pow_le_pow_left₀ (Nat.cast_nonneg _) (mX ι) 2
  have tR1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have tR2 : (t : ℝ) ≤ 2 := by exact_mod_cast ht2
  have sumt : ∀ c : ℝ, ∑ _ι : Fin t, c = t * c := fun c => by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (X ^ 40)⁻¹ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (X ^ 10)⁻¹ := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact inv_pos.2 (by positivity)
  have η0 : 0 ≤ η := by rw [hη]; exact (inv_pos.2 (by positivity)).le
  have big : ∀ j : ℕ, 1 ≤ j → (1000000 : ℝ) ≤ X ^ j := fun j hj =>
    le_trans (le_trans (show (1000000 : ℝ) ≤ 3000000 by norm_num) X6) (le_self_pow₀ X1 (by omega))
  have η1 : η ≤ 1 / 2 := by
    rw [hη, one_div]
    exact inv_anti₀ two_pos (le_trans (by norm_num) (big 10 (by norm_num)))
  -- conditions
  have h640 : ∀ ι, 640 * ((sz a ι : ℕ) : ℝ) ^ 3 * r ≤ 1 := by
    intro ι
    rw [hr, mul_inv_le_iff₀ (by positivity), one_mul]
    calc 640 * ((sz a ι : ℕ) : ℝ) ^ 3 ≤ 640 * X ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (sX ι) 3) (by norm_num)
      _ ≤ X * X ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg X0.le _)
      _ = X ^ 4 := by ring
      _ ≤ X ^ 40 := pw (by norm_num)
  have T2 : (tz a : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ T0 hT 2
  have T3 : (tz a : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ T0 hT 3
  have hbig : 168 * (tz a : ℝ) ^ 2 ≤ N / (2 * tz a) := by
    rw [le_div_iff₀ (by positivity), NX]
    calc 168 * (tz a : ℝ) ^ 2 * (2 * tz a) = 336 * (tz a : ℝ) ^ 3 := by ring
      _ ≤ X * X ^ 3 := mul_le_mul (by linarith) T3 (pow_nonneg T0 _) X0.le
      _ = X ^ 4 := by ring
      _ ≤ X ^ 100 := pw (by norm_num)
  have main := sum_simple_le (N := N) (a := a) ha s3 hT0 heven (by omega) η0 η1 r0 h640 hbig
  refine main.trans ?_
  -- the pieces
  set A := Asum a with hA
  set D : Fin t → ℝ := fun ι => Df N (a ι) r with hD
  set G : Fin t → ℝ := fun ι => 2 ^ (2 * (m ι - 1) + 1) * Gb N (a ι) with hG
  set ηL : Fin t → ℝ := fun ι => (N : ℝ) * (40 * (Real.sqrt (sz a ι : ℕ) * r) ^ 3) with hηL
  have D0 : ∀ ι, 0 ≤ D ι := fun ι => Df_nonneg r
  have Gbpos : ∀ ι, 0 < Gb N (a ι) := fun ι => Gb_pos (ha ι) (s3 ι) (by omega)
  have Gpos : ∀ ι, 0 < G ι := fun ι => mul_pos (pow_pos two_pos _) (Gbpos ι)
  have PG : 0 < ∏ ι, G ι := prod_pos fun ι _ => Gpos ι
  have KF : ∀ ι, 0 < Kf N (a ι) := fun ι => Kf_pos (ha ι) (by have := s3 ι; exact lt_of_lt_of_le (by norm_num) this) (by omega)
  have Gbl : ∀ ι, Real.exp (-X ^ 4) ≤ Gb N (a ι) := by
    intro ι
    have h1 : (Real.exp (-(50 * X))) ^ (m ι * m ι) ≤ Gb N (a ι) := by
      have e1 : Real.exp (-(50 * X)) ≤ Real.sqrt (2 * Real.pi / N) := by
        have h2 : (X ^ 50)⁻¹ ≤ Real.sqrt (2 * Real.pi / N) := by
          rw [Real.le_sqrt (inv_nonneg.2 (pow_nonneg X0.le _)) (div_nonneg (by positivity) NR.le), inv_pow,
            ← pow_mul, NX, inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (pow_nonneg X0.le _)
        refine le_trans ?_ h2
        rw [Real.exp_neg]
        refine inv_anti₀ (by positivity) ?_
        have h4 : X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
        refine (pow_le_pow_left₀ X0.le h4 50).trans_eq ?_
        rw [← Real.exp_nat_mul]; norm_num
      refine (pow_le_pow_left₀ (Real.exp_nonneg _) e1 _).trans ?_
      unfold Gb
      have dp := det_Tb_pos (ha ι) (m_pos (b := a ι) (lt_of_lt_of_le (by norm_num) (s3 ι))) (s3 ι)
      have dl := det_Tb_le (ha ι) (m_pos (b := a ι) (lt_of_lt_of_le (by norm_num) (s3 ι))) (s3 ι)
      exact le_mul_of_one_le_left (pow_nonneg (Real.sqrt_nonneg _) _) (one_le_inv_iff₀.2 ⟨dp, dl⟩)
    refine le_trans ?_ h1
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [Nat.cast_mul]
    have h2 : (m ι : ℝ) * m ι * (50 * X) ≤ X ^ 2 * (50 * X) := by
      rw [← pow_two]; exact mul_le_mul_of_nonneg_right (m2 ι) (by linarith)
    have h3 : X ^ 2 * (50 * X) ≤ X ^ 4 := by
      have h4 := mul_le_mul_of_nonneg_right (show (50 : ℝ) ≤ X by linarith) (pow_nonneg X0.le 3)
      calc X ^ 2 * (50 * X) = 50 * X ^ 3 := by ring
        _ ≤ X * X ^ 3 := h4
        _ = X ^ 4 := by ring
    linarith
  have GbG : ∀ ι, Gb N (a ι) ≤ G ι := fun ι => le_mul_of_one_le_left (Gbpos ι).le (one_le_pow₀ one_le_two)
  have Dle : ∀ ι, D ι ≤ Real.exp (-X ^ 18) := by
    intro ι
    simp only [hD]
    unfold Df
    rw [integral_Dom (ha ι)]
    have s0 : (0 : ℝ) < (sz a ι : ℕ) := by linarith [sR ι]
    have h1 : Real.sqrt (Real.pi / (1 / (4 * (sz a ι : ℕ)))) ≤ Real.exp (16 * X) := by
      have h2 : Real.pi / (1 / (4 * (sz a ι : ℕ))) ≤ 16 * X := by
        rw [div_div_eq_mul_div, div_one]
        have := mul_le_mul Real.pi_le_four (mul_le_mul_of_nonneg_left (sX ι) (show (0 : ℝ) ≤ 4 by norm_num))
          (by positivity) (by norm_num : (0 : ℝ) ≤ 4)
        linarith
      have h7 : (1 : ℝ) ≤ Real.exp (16 * X) := Real.one_le_exp (by linarith)
      have h8 : 16 * X ≤ Real.exp (16 * X) := by linarith [Real.add_one_le_exp (16 * X)]
      rw [Real.sqrt_le_left (Real.exp_nonneg _)]
      exact h2.trans (h8.trans (le_self_pow₀ h7 two_ne_zero))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 _) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : ((m ι * m ι : ℕ) : ℝ) * (16 * X) ≤ 16 * X ^ 3 := by
      rw [Nat.cast_mul, ← pow_two]
      exact (mul_le_mul_of_nonneg_right (m2 ι) (by linarith)).trans_eq (by ring)
    have e2 : X ^ 19 / 512 ≤ ((N : ℝ) - 1) * (r ^ 2 / (256 * (sz a ι : ℕ))) := by
      have h2 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ N := by rw [NX]; exact le_trans (by norm_num) (big 100 (by norm_num))
        linarith
      have h3 : r ^ 2 / (256 * X) ≤ r ^ 2 / (256 * (sz a ι : ℕ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [sX ι])
      refine le_trans (le_of_eq ?_) (mul_le_mul h2 h3 (div_nonneg (sq_nonneg _) (by linarith)) (by
        have : (0 : ℝ) ≤ (N : ℝ) / 2 := by linarith
        linarith))
      rw [NX, hr, inv_pow, ← pow_mul, show (100 : ℕ) = 19 + 40 * 2 + 1 from rfl, pow_add, pow_add, pow_one]
      field_simp
      ring
    have e3 : X ^ 18 + 16 * X ^ 3 + ((sz a ι : ℕ) : ℝ) / 2 ≤ X ^ 19 / 512 := by
      have p3 : X ^ 3 ≤ X ^ 18 := pw (by norm_num)
      have p1 : X ≤ X ^ 18 := le_self_pow₀ X1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right (show (9216 : ℝ) ≤ X by linarith) (pow_nonneg X0.le 18)
      rw [← pow_succ'] at h2
      change 9216 * X ^ 18 ≤ X ^ 19 at h2
      have := sX ι
      have : 0 ≤ X ^ 18 := pow_nonneg X0.le _
      linarith
    rw [neg_mul]
    linarith
  have D1 : ∀ ι, D ι ≤ 1 := fun ι => (Dle ι).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (pow_nonneg X0.le _)))
  -- the sum of the bad events
  have AE := Asum_eq ha s2
  rw [← hA] at AE
  have cross0 : 0 ≤ ∑ ι, ∑ ι' ∈ univ.erase ι, ((sz a ι : ℕ) : ℝ) * (sz a ι' : ℕ) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have sz0 : ∀ ι : Fin t, (0 : ℝ) ≤ (sz a ι : ℕ) := fun ι => Nat.cast_nonneg _
  have tzc : (∑ ι, ((sz a ι : ℕ) : ℝ)) = (tz a : ℝ) := by rw [Nat.cast_sum]
  have crossT : ∑ ι, ∑ ι' ∈ univ.erase ι, ((sz a ι : ℕ) : ℝ) * (sz a ι' : ℕ) ≤ (tz a : ℝ) ^ 2 := by
    rw [pow_two, ← tzc, sum_mul_sum]
    exact sum_le_sum fun ι _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      fun _ _ _ => mul_nonneg (sz0 _) (sz0 _)
  have A_0 : 0 ≤ A := by
    rw [AE]
    exact add_nonneg (sum_nonneg fun ι _ => (A0_bounds (ha ι) (s3 ι)).1) (div_nonneg cross0 (by norm_num))
  have A_1 : A ≤ 3 * X ^ 2 := by
    rw [AE]
    have h1 : ∑ ι, A0 (a ι) ≤ 2 * X ^ 2 := by
      refine (sum_le_sum fun ι _ => (A0_bounds (ha ι) (s3 ι)).2.trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (sX ι) 2)).trans ?_
      rw [sumt]
      exact mul_le_mul_of_nonneg_right tR2 (sq_nonneg _)
    linarith [sq_nonneg X]
  have a3A : A ≤ X ^ 3 := by
    have h := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ X by linarith) (sq_nonneg X)
    exact A_1.trans (h.trans_eq (by ring))
  -- the errors
  set ρ : ℝ := ((1 - η) / (1 + η)) ^ 2 with hρ
  set err : ℝ := (Fintype.card (Lb m) : ℝ) ^ 2 * (tz a : ℝ) ^ 6 / (4 * N) with herr
  set d1 : ℝ := 100 * (tz a : ℝ) ^ 2 / (N / (2 * tz a)) with hd1
  have cardL : (Fintype.card (Lb m) : ℝ) ≤ X ^ 2 := by
    have : Fintype.card (Lb m) = ∑ ι, m ι * m ι := by
      rw [Fintype.card_sigma]
      exact sum_congr rfl fun ι _ => by rw [Fintype.card_prod, Fintype.card_fin]
    rw [this, Nat.cast_sum]
    refine le_trans (sum_le_sum fun ι _ => ?_) (le_trans (le_of_eq (show
      (∑ ι, ((sz a ι : ℕ) : ℝ) ^ 2) = ∑ ι, ((sz a ι : ℕ) : ℝ) ^ 2 from rfl)) ?_)
    · rw [Nat.cast_mul, ← pow_two]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_size (ha ι)) 2
    · refine le_trans ?_ T2
      rw [← tzc]
      exact sum_sq_le_sq_sum_of_nonneg fun ι _ => sz0 ι
  have cancel : ∀ (c : ℝ) (i j : ℕ), c ≤ X → 0 ≤ c → i + j + 1 ≤ 100 → c * X ^ i / X ^ 100 ≤ (X ^ j)⁻¹ := by
    intro c i j hc hc0 h
    rw [div_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
    calc X ^ j * (c * X ^ i) ≤ X ^ j * (X * X ^ i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (pow_nonneg X0.le _)) (pow_nonneg X0.le _)
      _ = X ^ (i + j + 1) := by ring
      _ ≤ X ^ 100 := pw h
  have err0 : 0 ≤ err := by rw [herr]; positivity
  have d10 : 0 ≤ d1 := by rw [hd1]; positivity
  have d11 : d1 ≤ 1 := by
    rw [hd1, div_le_one (div_pos NR (by positivity))]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hbig
  have E3 : err ≤ (X ^ 8)⁻¹ := by
    have h1 : (tz a : ℝ) ^ 6 ≤ X ^ 6 := pow_le_pow_left₀ T0 hT 6
    have h2 : (Fintype.card (Lb m) : ℝ) ^ 2 ≤ X ^ 4 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) cardL 2).trans_eq (by ring)
    have h4 : err ≤ 1 * X ^ 10 / X ^ 100 := by
      rw [herr, NX]
      refine div_le_div₀ (by positivity) ?_ (by positivity) (le_mul_of_one_le_left (pow_nonneg X0.le _) (by norm_num))
      refine (mul_le_mul h2 h1 (pow_nonneg T0 _) (by positivity)).trans_eq ?_
      ring
    exact h4.trans (cancel 1 10 8 X1 zero_le_one (by norm_num))
  have E2 : d1 * A ≤ (X ^ 8)⁻¹ := by
    have h1 : d1 ≤ 200 * X ^ 3 / X ^ 100 := by
      have e : d1 = 200 * (tz a : ℝ) ^ 3 / N := by
        rw [hd1]
        have : (tz a : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [e, NX]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left T3 (by norm_num)) (pow_nonneg X0.le _)
    refine (mul_le_mul h1 A_1 A_0 (by positivity)).trans ?_
    have e : 200 * X ^ 3 / X ^ 100 * (3 * X ^ 2) = 600 * X ^ 5 / X ^ 100 := by ring
    rw [e]
    exact cancel 600 5 8 (by linarith) (by norm_num) (by norm_num)
  have E1 : (1 - ρ) * A ≤ 12 * (X ^ 8)⁻¹ := by
    have h1 : 1 - ρ ≤ 4 * η := by
      have h2 : 1 - 2 * η ≤ (1 - η) / (1 + η) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg η]
      have h3 := pow_le_pow_left₀ (show 0 ≤ 1 - 2 * η by linarith) h2 2
      rw [hρ]; nlinarith [sq_nonneg η]
    refine (mul_le_mul h1 A_1 A_0 (mul_nonneg (by norm_num) η0)).trans_eq ?_
    have p10 : X ^ 10 = X ^ 8 * X ^ 2 := by rw [← pow_add]
    rw [hη, p10]
    field_simp
    ring
  have ηL0 : ∀ ι, 0 ≤ ηL ι := fun ι =>
    mul_nonneg NR.le (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) r0.le) _))
  have E4 : ∀ ι, ηL ι ≤ (X ^ 8)⁻¹ := by
    intro ι
    have s0 : (0 : ℝ) ≤ (sz a ι : ℕ) := Nat.cast_nonneg _
    have h1 : Real.sqrt (sz a ι : ℕ) ^ 3 ≤ X ^ 2 := by
      have h2 : Real.sqrt (sz a ι : ℕ) ≤ (sz a ι : ℕ) := by
        rw [Real.sqrt_le_left s0]; exact le_self_pow₀ (by linarith [sR ι]) two_ne_zero
      have h3 : Real.sqrt (sz a ι : ℕ) ^ 3 = (sz a ι : ℕ) * Real.sqrt (sz a ι : ℕ) := by
        rw [pow_succ, Real.sq_sqrt s0]
      rw [h3, pow_two]
      exact mul_le_mul (sX ι) (h2.trans (sX ι)) (Real.sqrt_nonneg _) X0.le
    have h4 : ηL ι ≤ 40 * X ^ 2 / X ^ 20 := by
      simp only [hηL]
      rw [mul_pow, hr, inv_pow, ← pow_mul, NX]
      have e : X ^ 100 * (40 * (Real.sqrt (sz a ι : ℕ) ^ 3 * (X ^ (40 * 3))⁻¹))
          = 40 * Real.sqrt (sz a ι : ℕ) ^ 3 / X ^ 20 := by
        rw [show 40 * 3 = 100 + 20 from rfl, pow_add]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (pow_nonneg X0.le _)
    refine h4.trans ?_
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_right (show (40 : ℝ) ≤ X by linarith) (pow_nonneg X0.le 10)
    calc 40 * X ^ 2 * X ^ 8 = 40 * X ^ 10 := by ring
      _ ≤ X * X ^ 10 := h5
      _ = X ^ 11 := by ring
      _ ≤ X ^ 20 := pw (by norm_num)
  -- the atypical families
  set W : ℝ := (Fintype.card (Lb m) + Fintype.card (Lb m) ^ 2 : ℕ)
    * (2 * Real.exp (-(η ^ 2 * N / (4 * (tz a : ℝ) ^ 8)))) with hW
  set Z : ℝ := Real.exp (2 * N * (tz a : ℝ) * r) with hZ
  have WZ : W * Z ≤ Real.exp (-X ^ 70) := by
    have c1 : ((Fintype.card (Lb m) + Fintype.card (Lb m) ^ 2 : ℕ) : ℝ) * 2 ≤ Real.exp (6 * X) := by
      have h1 : ((Fintype.card (Lb m) + Fintype.card (Lb m) ^ 2 : ℕ) : ℝ) ≤ X ^ 2 + X ^ 4 := by
        rw [Nat.cast_add, Nat.cast_pow]
        exact add_le_add cardL ((pow_le_pow_left₀ (Nat.cast_nonneg _) cardL 2).trans_eq (by ring))
      have h2 : (X ^ 2 + X ^ 4) * 2 ≤ X ^ 6 := by
        have p : X ^ 2 ≤ X ^ 4 := pw (by norm_num)
        have h3 : (4 : ℝ) ≤ X ^ 2 := le_trans (by norm_num) (big 2 (by norm_num))
        have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg X0.le 4)
        have e : X ^ 2 * X ^ 4 = X ^ 6 := by ring
        rw [e] at h4
        linarith
      have h5 : X ^ 6 ≤ Real.exp (6 * X) := by
        have h6 : X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
        refine (pow_le_pow_left₀ X0.le h6 6).trans_eq ?_
        rw [← Real.exp_nat_mul]; norm_num
      exact (mul_le_mul_of_nonneg_right h1 two_pos.le).trans (h2.trans h5)
    have c2 : X ^ 72 / 4 ≤ η ^ 2 * N / (4 * (tz a : ℝ) ^ 8) := by
      have h1 : η ^ 2 * N = X ^ 80 := by
        rw [hη, inv_pow, ← pow_mul, NX, show (100 : ℕ) = 80 + 10 * 2 from rfl, pow_add]
        field_simp
      have h2 : 4 * (tz a : ℝ) ^ 8 ≤ 4 * X ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T0 hT 8) (by norm_num)
      rw [h1]
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (pow_nonneg X0.le _)
        (mul_pos (by norm_num) (pow_pos (by linarith) _)) h2)
      rw [show (80 : ℕ) = 72 + 8 from rfl, pow_add X 72 8]
      field_simp
    have c3 : 2 * N * (tz a : ℝ) * r ≤ 2 * X ^ 61 := by
      have h1 : 2 * (N : ℝ) * (tz a : ℝ) * r ≤ 2 * (N : ℝ) * X * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity)) r0.le
      refine h1.trans_eq ?_
      rw [NX, hr, show (100 : ℕ) = 60 + 40 from rfl, pow_add, show (61 : ℕ) = 60 + 1 from rfl, pow_succ X 60]
      field_simp
    have c4 : X ^ 70 + 6 * X + 2 * X ^ 61 ≤ X ^ 72 / 4 := by
      have p1 : X ≤ X ^ 70 := le_self_pow₀ X1 (by norm_num)
      have p2 : X ^ 61 ≤ X ^ 70 := pw (by norm_num)
      have h1 : (36 : ℝ) ≤ X ^ 2 := le_trans (by norm_num) (big 2 (by norm_num))
      have h4 := mul_le_mul_of_nonneg_right h1 (pow_nonneg X0.le 70)
      have e : X ^ 2 * X ^ 70 = X ^ 72 := by rw [← pow_add]
      rw [e] at h4
      have : 0 ≤ X ^ 70 := pow_nonneg X0.le _
      linarith
    have e : W * Z = (((Fintype.card (Lb m) + Fintype.card (Lb m) ^ 2 : ℕ) : ℝ) * 2)
        * Real.exp (-(η ^ 2 * N / (4 * (tz a : ℝ) ^ 8)) + 2 * N * (tz a : ℝ) * r) := by
      rw [hW, hZ, Real.exp_add]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right c1 (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  -- assembly
  have eA : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have one : ∀ ι, Gn N (a ι) r + D ι ≤ Real.exp (ηL ι) * G ι * (1 + Real.exp (-X)) := by
    intro ι
    have Gn_eq : Gn N (a ι) r = Real.exp (ηL ι) * G ι := by
      simp only [Gn, hG, hηL]
      ring
    have h5 : D ι ≤ Real.exp (-X) * G ι := by
      have h6 : Real.exp (-X ^ 18) ≤ Real.exp (-X) * Real.exp (-X ^ 4) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have p : X ^ 4 ≤ X ^ 17 := pw (by norm_num)
        have p1 : X ≤ X ^ 17 := le_self_pow₀ X1 (by norm_num)
        have h7 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ X by linarith) (pow_nonneg X0.le 17)
        rw [← pow_succ'] at h7
        simp only [Nat.reduceAdd] at h7
        linarith
      exact (Dle ι).trans (h6.trans (mul_le_mul_of_nonneg_left ((Gbl ι).trans (GbG ι)) (Real.exp_nonneg _)))
    have h8 : G ι ≤ Real.exp (ηL ι) * G ι := le_mul_of_one_le_left (Gpos ι).le (Real.one_le_exp (ηL0 ι))
    have h9 := h5.trans (mul_le_mul_of_nonneg_left h8 (Real.exp_nonneg _))
    rw [Gn_eq]
    linarith
  have n0 : ∀ ι, 0 ≤ Gn N (a ι) r + D ι := fun ι => add_nonneg
    (mul_nonneg (pow_nonneg two_pos.le _) (mul_nonneg (Real.exp_nonneg _) (Gbpos ι).le)) (D0 ι)
  have first : Real.exp (-(1 - d1) * (ρ * A - err)) * ∏ ι, (Gn N (a ι) r + D ι)
      ≤ Real.exp (-A) * (∏ ι, G ι) * (Real.exp (500 * X ^ (-8 : ℤ)) * (1 + Real.exp (-X)) ^ 2) := by
    have h1 : -(1 - d1) * (ρ * A - err) ≤ -A + ((1 - ρ) * A + d1 * A + err) := by
      have ρ1 : ρ ≤ 1 := by
        rw [hρ]
        refine pow_le_one₀ (div_nonneg (by linarith) (by linarith)) ?_
        rw [div_le_one (by linarith)]; linarith
      have h2 : d1 * (ρ * A) ≤ d1 * A := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left A_0 ρ1) d10
      have h3 : 0 ≤ d1 * err := mul_nonneg d10 err0
      nlinarith
    have h4 : ∏ ι, (Gn N (a ι) r + D ι)
        ≤ Real.exp (∑ ι, ηL ι) * (∏ ι, G ι) * (1 + Real.exp (-X)) ^ t := by
      refine (Finset.prod_le_prod₀ (fun ι _ => n0 ι) fun ι _ => one ι).trans_eq ?_
      rw [prod_mul_distrib, prod_mul_distrib, ← Real.exp_sum, prod_const, card_univ, Fintype.card_fin]
    refine (mul_le_mul (Real.exp_le_exp.2 h1) h4 (prod_nonneg fun ι _ => n0 ι) (Real.exp_nonneg _)).trans ?_
    have e : Real.exp (-A + ((1 - ρ) * A + d1 * A + err))
          * (Real.exp (∑ ι, ηL ι) * (∏ ι, G ι) * (1 + Real.exp (-X)) ^ t)
        = Real.exp (-A) * (∏ ι, G ι)
          * (Real.exp ((1 - ρ) * A + d1 * A + err + ∑ ι, ηL ι) * (1 + Real.exp (-X)) ^ t) := by
      rw [Real.exp_add (-A), Real.exp_add ((1 - ρ) * A + d1 * A + err) (∑ ι, ηL ι)]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 ?_)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.exp_nonneg _)) ht2) (pow_nonneg (by positivity) _)
      (Real.exp_nonneg _)) (mul_nonneg (Real.exp_nonneg _) PG.le)
    have h10 : ∑ ι, ηL ι ≤ 2 * (X ^ 8)⁻¹ := by
      refine (sum_le_sum fun ι _ => E4 ι).trans ?_
      rw [sumt]
      exact mul_le_mul_of_nonneg_right tR2 (inv_nonneg.2 (pow_nonneg X0.le _))
    have h11 : X ^ (-8 : ℤ) = (X ^ 8)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [h11]
    have h12 : 0 ≤ (X ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg X0.le _)
    linarith
  have Gt : Real.exp (-(2 * X ^ 4)) ≤ ∏ ι, G ι := by
    have h1 : ∏ _ι : Fin t, Real.exp (-X ^ 4) ≤ ∏ ι, G ι :=
      Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) fun ι _ => (Gbl ι).trans (GbG ι)
    refine le_trans ?_ h1
    rw [← Real.exp_sum, sumt]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right tR2 (pow_nonneg X0.le 4)
    linarith
  have base : ∀ x : ℝ, X + X ^ 3 + 2 * X ^ 4 ≤ x →
      Real.exp (-x) ≤ Real.exp (-A) * (∏ ι, G ι) * Real.exp (-X) := by
    intro x hx
    refine le_trans (Real.exp_le_exp.2 (show -x ≤ -A + -(2 * X ^ 4) + -X by linarith)) ?_
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Gt (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have small : ∀ j : ℕ, 5 ≤ j → X + X ^ 3 + 2 * X ^ 4 ≤ X ^ j := by
    intro j hj
    have p1 : X ≤ X ^ 4 := le_self_pow₀ X1 (by norm_num)
    have p3 : X ^ 3 ≤ X ^ 4 := pw (by norm_num)
    have h := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) (pow_nonneg X0.le 4)
    rw [← pow_succ'] at h
    simp only [Nat.reduceAdd] at h
    have := pw hj
    linarith
  have second : W * Z ≤ Real.exp (-A) * (∏ ι, G ι) * Real.exp (-X) := WZ.trans (base _ (small 70 (by norm_num)))
  have third : ∑ j, D j * ∏ ι ∈ univ.erase j, (1 + D ι)
      ≤ Real.exp (-A) * (∏ ι, G ι) * (4 * Real.exp (-X)) := by
    have h1 : ∀ j : Fin t, D j * ∏ ι ∈ univ.erase j, (1 + D ι) ≤ Real.exp (-X ^ 18) * 2 := by
      intro j
      have h2 : ∏ ι ∈ univ.erase j, (1 + D ι) ≤ 2 := by
        have h3 : ∏ ι ∈ univ.erase j, (1 + D ι) ≤ ∏ _ι ∈ univ.erase j, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun ι _ => by have := D0 ι; linarith) fun ι _ => by have := D1 ι; linarith
        rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3
        have h4 : (2 : ℝ) ^ (t - 1) ≤ 2 ^ 1 := pow_le_pow_right₀ one_le_two (by omega)
        rw [pow_one] at h4
        exact h3.trans h4
      exact mul_le_mul (Dle j) h2 (prod_nonneg fun ι _ => by have := D0 ι; linarith) (Real.exp_nonneg _)
    refine (sum_le_sum fun j _ => h1 j).trans ?_
    rw [sumt]
    have h5 := base _ (small 18 (by norm_num))
    have h6 : (t : ℝ) * (Real.exp (-X ^ 18) * 2) ≤ 2 * (Real.exp (-X ^ 18) * 2) :=
      mul_le_mul_of_nonneg_right tR2 (mul_nonneg (Real.exp_nonneg _) two_pos.le)
    linarith
  have total : Real.exp (-(1 - d1) * (ρ * A - err)) * (∏ ι, (Gn N (a ι) r + D ι)) + W * Z
        + ∑ j, D j * ∏ ι ∈ univ.erase j, (1 + D ι) ≤ (1 + δ) * Real.exp (-A) * ∏ ι, G ι := by
    refine (add_le_add (add_le_add first second) third).trans ?_
    have := mul_le_mul_of_nonneg_left hbr (mul_nonneg (Real.exp_nonneg (-A)) PG.le)
    have e : (1 + δ) * Real.exp (-A) * ∏ ι, G ι = Real.exp (-A) * (∏ ι, G ι) * (1 + δ) := by ring
    rw [e]
    refine le_trans (le_of_eq ?_) this
    ring
  refine (mul_le_mul_of_nonneg_left total (prod_nonneg fun ι _ => (KF ι).le)).trans_eq ?_
  unfold Cm
  rw [prod_mul_distrib (f := fun ι => Kf N (a ι)) (g := fun ι => 2 ^ (2 * (m ι - 1) + 1) * Gb N (a ι))]
  simp only [hG]
  ring

end

end MixedDegree.Blocks
