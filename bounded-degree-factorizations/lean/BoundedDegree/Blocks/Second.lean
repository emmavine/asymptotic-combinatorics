module

public import BoundedDegree.Blocks.Prob
public import BoundedDegree.Blocks.Reduction
public import BoundedDegree.Small.Final

@[expose] public section

/-!
# The second moments: `BlockSecondMoment` holds
-/

namespace BoundedDegree.Blocks

open Finset Equiv Filter Topology MeasureTheory BoundedDegree.Small
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

variable {N k σ t : ℕ}

/-- The main term of one block. -/
def Cm (N k σ : ℕ) : ℝ := Kf N k σ * (2 ^ (2 * (k - 1) + 1) * Gb N k σ)

lemma Gb_pos (hk : 0 < k) (hσ : 0 < σ) (hs : 3 ≤ k * σ) (hN : 0 < N) : 0 < Gb N k σ := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  exact mul_pos (inv_pos.2 (det_Tb_pos hk hσ hs))
    (pow_pos (Real.sqrt_pos.2 (div_pos (by positivity) NR)) _)

lemma Cm_pos (hk : 0 < k) (hσ : 0 < σ) (hs : 3 ≤ k * σ) (hN : 0 < N) : 0 < Cm N k σ :=
  mul_pos (Kf_pos hk hσ hN) (mul_pos (pow_pos two_pos _) (Gb_pos hk hσ hs hN))

/-! ## Elementary estimates -/

/-- The bracket of the main estimate tends to `1`. -/
lemma tendsto_bracket : Tendsto (fun a : ℝ => Real.exp (200 * a ^ (-18 : ℤ)) * (1 + Real.exp (-a)) ^ 2
    + 5 * Real.exp (-a)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun a : ℝ => a ^ (-18 : ℤ)) atTop (𝓝 0) := tendsto_zpow_atTop_zero (by norm_num)
  have h2 : Tendsto (fun a : ℝ => Real.exp (-a)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 := (((h1.const_mul 200).rexp).mul ((h2.const_add 1).pow 2)).add (h2.const_mul 5)
  simpa using h3

/-- `A` of one block is at most `s²`. -/
lemma A0_bounds (hk : 0 < k) (hσ : 0 < σ) (hs : 2 ≤ k * σ) :
    0 ≤ A0 k σ ∧ A0 k σ ≤ ((k * σ : ℕ) : ℝ) ^ 2 := by
  have s2 : (2 : ℝ) ≤ ((k * σ : ℕ) : ℝ) := by exact_mod_cast hs
  have ks : (k : ℝ) ≤ ((k * σ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right k hσ
  have k1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold A0
  set s : ℝ := ((k * σ : ℕ) : ℝ)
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
/-- **The number of simple data is at most `(1+o(1)) e^(-A) Cm^t`.** -/
theorem main_sum (Δ : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ k σ t : ℕ, 1 ≤ σ → σ ≤ Δ → Even (N * σ) → bN N ≤ k * σ → k * σ ≤ 4 * bN N →
      1 ≤ t → t ≤ 2 →
      3 ≤ k * σ ∧ 0 < k ∧
      ∑ π : Fam N t k σ, ((simpleB π).card : ℝ) ≤ (1 + δ) * Real.exp (-Asum t k σ) * Cm N k σ ^ t := by
  have ha : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 200)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ha.eventually (tendsto_bracket.eventually (ge_mem_nhds (show (1 : ℝ) < 1 + δ by linarith))),
    ha.eventually (eventually_ge_atTop (max (3000000 : ℝ) Δ)), eventually_ge_atTop 1] with N hbr haN hN1
  intro k σ t hσ hΔ heven hb hb4 ht ht2
  obtain ⟨a, haa⟩ : ∃ a : ℝ, a = (N : ℝ) ^ ((1 : ℝ) / 200) := ⟨_, rfl⟩
  rw [← haa] at hbr haN
  have a6 : (3000000 : ℝ) ≤ a := le_trans (le_max_left _ _) haN
  have aΔ : (Δ : ℝ) ≤ a := le_trans (le_max_right _ _) haN
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) a6
  have a0 : (0 : ℝ) < a := by linarith
  have NR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have Na : (N : ℝ) = a ^ 200 := by
    rw [haa, ← Real.rpow_natCast, ← Real.rpow_mul NR.le]
    norm_num
  have pw : ∀ {m n : ℕ}, m ≤ n → a ^ m ≤ a ^ n := fun h => pow_le_pow_right₀ a1 h
  -- the size of `s`
  have bup : (bN N : ℝ) ≤ a := by rw [haa]; exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have blo : a - 1 < (bN N : ℝ) := by
    have h : a < (bN N : ℝ) + 1 := by rw [haa]; exact Nat.lt_floor_add_one _
    linarith
  set s : ℕ := k * σ with hsn
  have s4 : (s : ℝ) ≤ 4 * a := by
    have : (s : ℝ) ≤ 4 * bN N := by exact_mod_cast hb4
    linarith
  have slo : a - 1 < (s : ℝ) := by
    have : (bN N : ℝ) ≤ s := by exact_mod_cast hb
    linarith
  have s3 : 3 ≤ s := by
    have : (3 : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hk : 0 < k := Nat.pos_of_mul_pos_right (show 0 < k * σ by omega)
  have σ0 : 0 < σ := hσ
  refine ⟨s3, hk, ?_⟩
  have sR : (3 : ℝ) ≤ s := by exact_mod_cast s3
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have s1 : (1 : ℝ) ≤ s := by linarith
  have σR : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have σa : (σ : ℝ) ≤ a := le_trans (by exact_mod_cast hΔ) aΔ
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ks : (k : ℝ) ≤ s := by exact_mod_cast Nat.le_mul_of_pos_right k σ0
  have k4 : (k : ℝ) ≤ 4 * a := ks.trans s4
  have k2 : (k : ℝ) ^ 2 ≤ 16 * a ^ 2 := (pow_le_pow_left₀ (by positivity) k4 2).trans_eq (by ring)
  have tR1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have tR2 : (t : ℝ) ≤ 2 := by exact_mod_cast ht2
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (a ^ 80)⁻¹ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (a ^ 20)⁻¹ := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact inv_pos.2 (by positivity)
  have η0 : 0 ≤ η := by rw [hη]; exact (inv_pos.2 (by positivity)).le
  have big : ∀ m : ℕ, 1 ≤ m → (1000000 : ℝ) ≤ a ^ m := fun m hm =>
    le_trans (le_trans (show (1000000 : ℝ) ≤ 3000000 by norm_num) a6) (le_self_pow₀ a1 (by omega))
  have r1 : r ≤ 1 / 4 := by
    rw [hr, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (big 80 (by norm_num)))
  have η1 : η ≤ 1 / 2 := by
    rw [hη, one_div]
    exact inv_anti₀ two_pos (le_trans (by norm_num) (big 20 (by norm_num)))
  -- `a^m * (a^n)⁻¹`
  have cancel : ∀ (c : ℝ) (m n j : ℕ), m + j ≤ n → c ≤ a → 0 ≤ c → c * a ^ m * (a ^ n)⁻¹ ≤ (a ^ j)⁻¹ * a := by
    intro c m n j h hc hc0
    rw [mul_inv_le_iff₀ (by positivity)]
    have e : (a ^ j)⁻¹ * a * a ^ n = a * ((a ^ j)⁻¹ * a ^ n) := by ring
    rw [e]
    refine mul_le_mul hc ?_ (pow_nonneg a0.le _) a0.le
    rw [le_inv_mul_iff₀ (by positivity), ← pow_add]
    exact pw (by omega)
  have inv18 : ∀ (x : ℝ) (m : ℕ), x * a ^ m ≤ 1 → (0 : ℝ) ≤ a ^ m := fun _ m _ => pow_nonneg a0.le _
  have key : ∀ (c : ℝ) (m : ℕ), 0 ≤ c → c ≤ a → m + 19 ≤ 200 → c * a ^ m / a ^ 200 ≤ (a ^ 18)⁻¹ := by
    intro c m hc0 hc hm
    rw [div_eq_mul_inv]
    refine (cancel c m 200 19 (by omega) hc hc0).trans_eq ?_
    rw [show (19 : ℕ) = 18 + 1 from rfl, pow_succ]
    field_simp
  -- conditions
  have h640 : 640 * (s : ℝ) ^ 3 * r ≤ 1 := by
    rw [hr, mul_inv_le_iff₀ (by positivity), one_mul]
    have h1 : (s : ℝ) ^ 3 ≤ 64 * a ^ 3 := (pow_le_pow_left₀ s0 s4 3).trans_eq (by ring)
    calc 640 * (s : ℝ) ^ 3 ≤ 640 * (64 * a ^ 3) := by linarith
      _ = 40960 * a ^ 3 := by ring
      _ ≤ a * a ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg a0.le _)
      _ = a ^ 4 := by ring
      _ ≤ a ^ 80 := pw (by norm_num)
  have ts : ((t * s : ℕ) : ℝ) ≤ 8 * a := by
    rw [Nat.cast_mul]
    exact (mul_le_mul tR2 s4 s0 two_pos.le).trans_eq (by ring)
  have ts2 : ((t * s : ℕ) : ℝ) ^ 2 ≤ 64 * a ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ts 2).trans_eq (by ring)
  set Ms : ℝ := N * ((σ : ℝ) / k) / 2 with hMs
  have Mlo : a ^ 199 / 8 ≤ Ms := by
    have h1 : (1 : ℝ) / (4 * a) ≤ (σ : ℝ) / k :=
      div_le_div₀ (by positivity) σR (by linarith) k4
    have h2 := mul_le_mul_of_nonneg_left h1 NR.le
    have e : (N : ℝ) * (1 / (4 * a)) = a ^ 199 / 4 := by
      rw [Na, show (200 : ℕ) = 199 + 1 from rfl, pow_succ]; field_simp
    rw [e] at h2
    rw [hMs]
    linarith
  have Ms0 : 0 < Ms := lt_of_lt_of_le (div_pos (by positivity) (by norm_num)) Mlo
  have hbig : 168 * ((t * s : ℕ) : ℝ) ^ 2 ≤ Ms := by
    refine le_trans ?_ Mlo
    rw [le_div_iff₀ (by norm_num)]
    calc 168 * ((t * s : ℕ) : ℝ) ^ 2 * 8 ≤ 168 * (64 * a ^ 2) * 8 := by linarith
      _ = 86016 * a ^ 2 := by ring
      _ ≤ a * a ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = a ^ 3 := by ring
      _ ≤ a ^ 199 := pw (by norm_num)
  have main := sum_simple_le (N := N) (k := k) (σ := σ) (t := t) hk σ0 ht s3 heven (by omega) η0 η1 r0 r1 h640 hbig
  rw [← hsn, ← hMs] at main
  refine main.trans ?_
  -- the pieces
  set A := Asum t k σ with hA
  set D := Df N k σ r with hD
  set G := 2 ^ (2 * (k - 1) + 1) * Gb N k σ with hG
  have D0 : 0 ≤ D := Df_nonneg r
  have Gbpos : 0 < Gb N k σ := Gb_pos hk σ0 s3 (by omega)
  have Gpos : 0 < G := mul_pos (pow_pos two_pos _) Gbpos
  have KF := Kf_pos (N := N) hk σ0 (by omega : 0 < N)
  have Gbl : Real.exp (-a ^ 4) ≤ Gb N k σ := by
    have h1 : (Real.exp (-(101 * a)) ) ^ (k * k) ≤ Gb N k σ := by
      have e1 : Real.exp (-(101 * a)) ≤ (σ : ℝ)⁻¹ * Real.sqrt (2 * Real.pi / N) := by
        have h2 : (a ^ 100)⁻¹ ≤ Real.sqrt (2 * Real.pi / N) := by
          rw [Real.le_sqrt (inv_nonneg.2 (pow_nonneg a0.le _)) (div_nonneg (by positivity) NR.le), inv_pow,
            ← pow_mul, Na, inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (pow_nonneg a0.le _)
        have h3 : a⁻¹ ≤ (σ : ℝ)⁻¹ := inv_anti₀ (by linarith) σa
        refine le_trans ?_ (mul_le_mul h3 h2 (inv_nonneg.2 (pow_nonneg a0.le _)) (inv_nonneg.2 (by linarith)))
        rw [← mul_inv, ← pow_succ', Real.exp_neg]
        refine inv_anti₀ (by positivity) ?_
        have h4 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
        refine (pow_le_pow_left₀ a0.le h4 101).trans_eq ?_
        rw [← Real.exp_nat_mul]; norm_num
      refine (pow_le_pow_left₀ (Real.exp_nonneg _) e1 _).trans ?_
      rw [mul_pow, inv_pow]
      unfold Gb
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.sqrt_nonneg _) _)
      exact inv_anti₀ (det_Tb_pos hk σ0 s3) (det_Tb_le hk σ0 s3)
    refine le_trans ?_ h1
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [Nat.cast_mul]
    have h2 : (k : ℝ) * k * (101 * a) ≤ 16 * a ^ 2 * (101 * a) := by
      rw [← pow_two]; exact mul_le_mul_of_nonneg_right k2 (by linarith)
    have h3 : 16 * a ^ 2 * (101 * a) ≤ a ^ 4 := by
      have h4 := mul_le_mul_of_nonneg_right (show (1616 : ℝ) ≤ a by linarith) (pow_nonneg a0.le 3)
      calc 16 * a ^ 2 * (101 * a) = 1616 * a ^ 3 := by ring
        _ ≤ a * a ^ 3 := h4
        _ = a ^ 4 := by ring
    linarith
  have GbG : Gb N k σ ≤ G := le_mul_of_one_le_left Gbpos.le (one_le_pow₀ one_le_two)
  have Dle : D ≤ Real.exp (-a ^ 38) := by
    rw [hD]
    unfold Df
    rw [integral_Dom, ← hsn]
    have h1 : Real.sqrt (Real.pi / ((σ : ℝ) ^ 2 / (4 * s))) ≤ Real.exp (64 * a) := by
      have h2 : Real.pi / ((σ : ℝ) ^ 2 / (4 * s)) ≤ 64 * a := by
        have h3 : (s : ℝ) / 1 ≤ ((σ : ℝ) ^ 2 / (4 * s))⁻¹ * (σ : ℝ) ^ 2 / 4 := by
          have := (lt_of_lt_of_le one_pos σR).ne'
          have : (s : ℝ) ≠ 0 := by linarith
          rw [div_one]; refine le_of_eq ?_; field_simp
        rw [div_le_iff₀ (div_pos (pow_pos (by linarith) 2) (by linarith))]
        have h4 : (1 : ℝ) / (4 * s) ≤ (σ : ℝ) ^ 2 / (4 * s) :=
          div_le_div_of_nonneg_right (one_le_pow₀ σR) (by linarith)
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 64 * a by linarith)
        have h6 : (4 : ℝ) ≤ 64 * a * (1 / (4 * s)) := by
          rw [mul_one_div, le_div_iff₀ (by linarith)]
          linarith
        linarith [Real.pi_le_four]
      have h7 : (1 : ℝ) ≤ Real.exp (64 * a) := Real.one_le_exp (by linarith)
      have h8 : 64 * a ≤ Real.exp (64 * a) := by linarith [Real.add_one_le_exp (64 * a)]
      rw [Real.sqrt_le_left (Real.exp_nonneg _)]
      exact h2.trans (h8.trans (le_self_pow₀ h7 two_ne_zero))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 _) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 : ((k * k : ℕ) : ℝ) * (64 * a) ≤ 1024 * a ^ 3 := by
      rw [Nat.cast_mul, ← pow_two]
      exact (mul_le_mul_of_nonneg_right k2 (by linarith)).trans_eq (by ring)
    have e2 : a ^ 39 / 2048 ≤ ((N : ℝ) - 1) * (r ^ 2 / (256 * s)) := by
      have h2 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ N := by rw [Na]; exact le_trans (by norm_num) (big 200 (by norm_num))
        linarith
      have h3 : r ^ 2 / (1024 * a) ≤ r ^ 2 / (256 * s) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      refine le_trans (le_of_eq ?_) (mul_le_mul h2 h3 (div_nonneg (sq_nonneg _) (by linarith)) (by
        have : (0 : ℝ) ≤ (N : ℝ) / 2 := by linarith
        linarith))
      rw [Na, hr, inv_pow, ← pow_mul, show (200 : ℕ) = 39 + 80 * 2 + 1 from rfl, pow_add, pow_add, pow_one]
      field_simp
      ring
    have e3 : a ^ 38 + 1024 * a ^ 3 + (s : ℝ) / 2 ≤ a ^ 39 / 2048 := by
      have p3 : a ^ 3 ≤ a ^ 38 := pw (by norm_num)
      have p1 : a ≤ a ^ 38 := le_self_pow₀ a1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right (show (2103296 : ℝ) ≤ a by linarith) (pow_nonneg a0.le 38)
      rw [← pow_succ'] at h2
      change 2103296 * a ^ 38 ≤ a ^ 39 at h2
      linarith
    rw [neg_mul]
    linarith
  have D1 : D ≤ 1 := Dle.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (pow_nonneg a0.le _)))
  have cmpD : ∀ x : ℝ, x + a + a ^ 4 ≤ a ^ 38 → Real.exp (-a ^ 38) ≤ Real.exp (-a) * Real.exp (-x) * Real.exp (-a ^ 4) := by
    intro x hx
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  -- the sum of the bad events
  have A0b := A0_bounds hk σ0 (show 2 ≤ k * σ by omega)
  rw [← hsn] at A0b
  have s2a : (s : ℝ) ^ 2 ≤ 16 * a ^ 2 := (pow_le_pow_left₀ s0 s4 2).trans_eq (by ring)
  have Aeq := Asum_eq (t := t) hk σ0 (show 2 ≤ k * σ by omega)
  rw [← hsn, ← hA] at Aeq
  have A_0 : 0 ≤ A := by
    rw [Aeq]
    refine add_nonneg (mul_nonneg t0 A0b.1) (div_nonneg (mul_nonneg (mul_nonneg t0 ?_) (sq_nonneg _)) (by norm_num))
    linarith
  have A_1 : A ≤ 48 * a ^ 2 := by
    rw [Aeq]
    have h1 : (t : ℝ) * A0 k σ ≤ 2 * (s : ℝ) ^ 2 := mul_le_mul tR2 A0b.2 A0b.1 two_pos.le
    have h2 : (t : ℝ) * ((t : ℝ) - 1) * (s : ℝ) ^ 2 ≤ 2 * 1 * (s : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul tR2 (by linarith) (by linarith) two_pos.le) (sq_nonneg _)
    nlinarith [sq_nonneg (s : ℝ)]
  have a3A : A ≤ a ^ 3 := by
    have h := mul_le_mul_of_nonneg_right (show (48 : ℝ) ≤ a by linarith) (sq_nonneg a)
    exact A_1.trans (h.trans_eq (by ring))
  -- the exponent
  set ρ : ℝ := ((1 - η) / (1 + η)) ^ 2 with hρ
  set err : ℝ := (Fintype.card (Lb t k) : ℝ) ^ 2 * (s : ℝ) ^ 4 / (4 * N * ((σ : ℝ) / k) ^ 2) with herr
  set d1 : ℝ := 100 * ((t * s : ℕ) : ℝ) ^ 2 / Ms with hd1
  have cardL : (Fintype.card (Lb t k) : ℝ) ≤ 32 * a ^ 2 := by
    have : Fintype.card (Lb t k) = t * (k * k) := by simp
    rw [this, Nat.cast_mul, Nat.cast_mul, ← pow_two]
    exact (mul_le_mul tR2 k2 (sq_nonneg _) two_pos.le).trans_eq (by ring)
  have err0 : 0 ≤ err := by
    rw [herr]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg s0 _))
      (mul_nonneg (mul_nonneg (by norm_num) NR.le) (sq_nonneg _))
  have d10 : 0 ≤ d1 := by
    rw [hd1]; exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) Ms0.le
  have d11 : d1 ≤ 1 := by
    rw [hd1, div_le_one Ms0]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hbig
  have E3 : err ≤ (a ^ 18)⁻¹ := by
    have h1 : (s : ℝ) ^ 4 ≤ 256 * a ^ 4 := (pow_le_pow_left₀ s0 s4 4).trans_eq (by ring)
    have h2 : ((Fintype.card (Lb t k) : ℝ)) ^ 2 ≤ 1024 * a ^ 4 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) cardL 2).trans_eq (by ring)
    have h3 : (1 : ℝ) / (16 * a ^ 2) ≤ ((σ : ℝ) / k) ^ 2 := by
      have : (1 : ℝ) / (4 * a) ≤ (σ : ℝ) / k := div_le_div₀ (by positivity) σR (by linarith) k4
      refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) this 2)
      rw [div_pow]; ring
    have h4 : err ≤ (1024 * a ^ 4) * (256 * a ^ 4) / (4 * a ^ 200 * (1 / (16 * a ^ 2))) := by
      rw [herr, Na]
      refine div_le_div₀ (by positivity) (mul_le_mul h2 h1 (pow_nonneg s0 _) (by positivity)) (by positivity)
        (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (pow_nonneg a0.le _)))
    refine h4.trans ?_
    have e : (1024 * a ^ 4) * (256 * a ^ 4) / (4 * a ^ 200 * (1 / (16 * a ^ 2))) = 1048576 * a ^ 10 / a ^ 200 := by
      field_simp
      ring
    rw [e]
    exact key _ _ (by norm_num) (by linarith) (by norm_num)
  have E2 : d1 * A ≤ (a ^ 18)⁻¹ := by
    have h1 : d1 ≤ 51200 * a ^ 2 / a ^ 199 := by
      rw [hd1]
      have h2 : 100 * ((t * s : ℕ) : ℝ) ^ 2 ≤ 6400 * a ^ 2 := by linarith
      refine (div_le_div₀ (by positivity) h2 (div_pos (by positivity) (by norm_num)) Mlo).trans_eq ?_
      field_simp
      ring
    refine (mul_le_mul h1 A_1 A_0 (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg a0.le _))).trans ?_
    have e : 51200 * a ^ 2 / a ^ 199 * (48 * a ^ 2) = 2457600 * a ^ 5 / a ^ 200 := by
      rw [show (200 : ℕ) = 199 + 1 from rfl, pow_succ]
      field_simp
      ring
    rw [e]
    have : 2457600 * a ^ 5 / a ^ 200 ≤ 3 * a ^ 5 / a ^ 200 * 1000000 := by
      have : (0 : ℝ) ≤ a ^ 5 / a ^ 200 := by positivity
      have e2 : 2457600 * a ^ 5 / a ^ 200 = 2457600 * (a ^ 5 / a ^ 200) := by ring
      have e3 : 3 * a ^ 5 / a ^ 200 * 1000000 = 3000000 * (a ^ 5 / a ^ 200) := by ring
      rw [e2, e3]
      exact mul_le_mul_of_nonneg_right (by norm_num) this
    refine this.trans ?_
    have h3 : 3 * a ^ 5 / a ^ 200 * 1000000 ≤ 3 * a ^ 6 / a ^ 200 := by
      have h4 : 3 * a ^ 5 * 1000000 ≤ 3 * a ^ 6 := by
        have h5 := mul_le_mul_of_nonneg_left (show (1000000 : ℝ) ≤ a by linarith)
          (show (0 : ℝ) ≤ 3 * a ^ 5 by positivity)
        exact h5.trans_eq (by ring)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h4 (pow_nonneg a0.le _)
    exact h3.trans (key 3 6 (by norm_num) (by linarith) (by norm_num))
  have E1 : (1 - ρ) * A ≤ 192 * (a ^ 18)⁻¹ := by
    have h1 : 1 - ρ ≤ 4 * η := by
      have h2 : 1 - 2 * η ≤ (1 - η) / (1 + η) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg η]
      have h3 := pow_le_pow_left₀ (show 0 ≤ 1 - 2 * η by linarith) h2 2
      rw [hρ]; nlinarith [sq_nonneg η]
    refine (mul_le_mul h1 A_1 A_0 (mul_nonneg (by norm_num) η0)).trans_eq ?_
    rw [hη, show (20 : ℕ) = 18 + 2 from rfl, pow_add]
    field_simp
    ring
  set ηL : ℝ := (N : ℝ) * (40 * (Real.sqrt s * r) ^ 3) with hηL
  have E4 : ηL ≤ (a ^ 18)⁻¹ := by
    have h1 : Real.sqrt s ^ 3 ≤ 16 * a ^ 2 := by
      have h2 : Real.sqrt s ≤ s := by
        rw [Real.sqrt_le_left s0]; exact le_self_pow₀ s1 two_ne_zero
      have h3 : Real.sqrt s ^ 3 = s * Real.sqrt s := by
        rw [pow_succ, Real.sq_sqrt s0]
      rw [h3]
      exact (mul_le_mul_of_nonneg_left h2 s0).trans (by rw [← pow_two]; exact s2a)
    have h4 : ηL ≤ 640 * a ^ 2 / a ^ 40 := by
      rw [hηL, mul_pow, hr, inv_pow, ← pow_mul, Na]
      have e : a ^ 200 * (40 * (Real.sqrt s ^ 3 * (a ^ (80 * 3))⁻¹))
          = 40 * Real.sqrt s ^ 3 / a ^ 40 := by
        rw [show 80 * 3 = 200 + 40 from rfl, pow_add]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg a0.le _)
    refine h4.trans ?_
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_right (show (640 : ℝ) ≤ a by linarith) (pow_nonneg a0.le 20)
    calc 640 * a ^ 2 * a ^ 18 = 640 * a ^ 20 := by ring
      _ ≤ a * a ^ 20 := h5
      _ = a ^ 21 := by ring
      _ ≤ a ^ 40 := pw (by norm_num)
  -- the atypical families
  set W : ℝ := (Fintype.card (Lb t k) + Fintype.card (Lb t k) ^ 2 : ℕ)
    * (2 * Real.exp (-(η ^ 2 * N / (4 * (s : ℝ) ^ 8)))) with hW
  set Z : ℝ := Real.exp (2 * N * s * r * t) with hZ
  have WZ : W * Z ≤ Real.exp (-a ^ 140) := by
    have c1 : ((Fintype.card (Lb t k) + Fintype.card (Lb t k) ^ 2 : ℕ) : ℝ) * 2 ≤ Real.exp (6 * a) := by
      have h1 : ((Fintype.card (Lb t k) + Fintype.card (Lb t k) ^ 2 : ℕ) : ℝ) ≤ 32 * a ^ 2 + 1024 * a ^ 4 := by
        rw [Nat.cast_add, Nat.cast_pow]
        exact add_le_add cardL ((pow_le_pow_left₀ (Nat.cast_nonneg _) cardL 2).trans_eq (by ring))
      have h2 : (32 * a ^ 2 + 1024 * a ^ 4) * 2 ≤ a ^ 6 := by
        have p : a ^ 2 ≤ a ^ 4 := pw (by norm_num)
        have h3 : (2112 : ℝ) ≤ a ^ 2 := by
          rw [pow_two]
          exact le_trans (by norm_num) (mul_le_mul a6 a6 (by norm_num) a0.le)
        have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg a0.le 4)
        have e : a ^ 2 * a ^ 4 = a ^ 6 := by ring
        rw [e] at h4
        linarith
      have h5 : a ^ 6 ≤ Real.exp (6 * a) := by
        have h6 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
        refine (pow_le_pow_left₀ a0.le h6 6).trans_eq ?_
        rw [← Real.exp_nat_mul]; norm_num
      exact (mul_le_mul_of_nonneg_right h1 two_pos.le).trans (h2.trans h5)
    have c2 : a ^ 152 / 262144 ≤ η ^ 2 * N / (4 * (s : ℝ) ^ 8) := by
      have h1 : η ^ 2 * N = a ^ 160 := by
        rw [hη, inv_pow, ← pow_mul, Na, show (200 : ℕ) = 160 + 20 * 2 from rfl, pow_add]
        field_simp
      have h2 : 4 * (s : ℝ) ^ 8 ≤ 262144 * a ^ 8 := by
        have := pow_le_pow_left₀ s0 s4 8
        rw [mul_pow] at this
        norm_num at this
        linarith
      rw [h1]
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (pow_nonneg a0.le _)
        (mul_pos (by norm_num) (pow_pos (by linarith) _)) h2)
      rw [show (160 : ℕ) = 152 + 8 from rfl, pow_add a 152 8]
      field_simp
    have c3 : 2 * N * s * r * t ≤ 16 * a ^ 121 := by
      have h1 : 2 * (N : ℝ) * s * r * t ≤ 2 * (N : ℝ) * (4 * a) * r * 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s4 (by positivity)) r0.le) tR2
          t0 (mul_nonneg (mul_nonneg (by positivity) (by linarith)) r0.le)
      refine h1.trans_eq ?_
      rw [Na, hr, show (200 : ℕ) = 120 + 80 from rfl, pow_add, show (121 : ℕ) = 120 + 1 from rfl, pow_succ a 120]
      field_simp
      ring
    have c4 : a ^ 140 + 6 * a + 16 * a ^ 121 ≤ a ^ 152 / 262144 := by
      have p1 : a ≤ a ^ 140 := le_self_pow₀ a1 (by norm_num)
      have p2 : a ^ 121 ≤ a ^ 140 := pw (by norm_num)
      have h1 : (262144 * 23 : ℝ) ≤ a ^ 12 := by
        have h2 : a ^ 2 ≤ a ^ 12 := pw (by norm_num)
        have h3 : (262144 * 23 : ℝ) ≤ a ^ 2 := by
          rw [pow_two]
          exact le_trans (by norm_num) (mul_le_mul a6 a6 (by norm_num) a0.le)
        linarith
      have h4 := mul_le_mul_of_nonneg_right h1 (pow_nonneg a0.le 140)
      have e : a ^ 12 * a ^ 140 = a ^ 152 := by rw [← pow_add]
      rw [e] at h4
      linarith
    have e : W * Z = (((Fintype.card (Lb t k) + Fintype.card (Lb t k) ^ 2 : ℕ) : ℝ) * 2)
        * Real.exp (-(η ^ 2 * N / (4 * (s : ℝ) ^ 8)) + 2 * N * s * r * t) := by
      rw [hW, hZ, Real.exp_add]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right c1 (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  -- assembly
  have Gn_eq : Gn N k σ r = Real.exp ηL * G := by
    unfold Gn
    rw [← hsn, hG, hηL]
    ring
  have eA : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have first : Real.exp (-(1 - d1) * (ρ * A - err)) * (Gn N k σ r + D) ^ t
      ≤ Real.exp (-A) * G ^ t * (Real.exp (200 * a ^ (-18 : ℤ)) * (1 + Real.exp (-a)) ^ 2) := by
    have h1 : -(1 - d1) * (ρ * A - err) ≤ -A + ((1 - ρ) * A + d1 * A + err) := by
      have ρ1 : ρ ≤ 1 := by
        rw [hρ]
        refine pow_le_one₀ (div_nonneg (by linarith) (by linarith)) ?_
        rw [div_le_one (by linarith)]; linarith
      have h2 : d1 * (ρ * A) ≤ d1 * A := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left A_0 ρ1) d10
      have h3 : 0 ≤ d1 * err := mul_nonneg d10 err0
      nlinarith
    have h4 : Gn N k σ r + D ≤ Real.exp ηL * G * (1 + Real.exp (-a)) := by
      have h5 : D ≤ Real.exp (-a) * G := by
        have h6 := cmpD 0 (by
          have p : a ^ 4 ≤ a ^ 37 := pw (by norm_num)
          have p1 : a ≤ a ^ 37 := le_self_pow₀ a1 (by norm_num)
          have h7 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ a by linarith) (pow_nonneg a0.le 37)
          rw [← pow_succ'] at h7
          simp only [Nat.reduceAdd] at h7
          linarith)
        rw [neg_zero, Real.exp_zero, mul_one] at h6
        exact Dle.trans (h6.trans (mul_le_mul_of_nonneg_left (Gbl.trans GbG) (Real.exp_nonneg _)))
      have h8 : G ≤ Real.exp ηL * G := le_mul_of_one_le_left Gpos.le (Real.one_le_exp (by
        rw [hηL]
        exact mul_nonneg NR.le (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) r0.le) _))))
      have h9 := h5.trans (mul_le_mul_of_nonneg_left h8 (Real.exp_nonneg _))
      rw [Gn_eq]
      linarith
    have n0 : 0 ≤ Gn N k σ r + D := by rw [Gn_eq]; exact add_nonneg (mul_nonneg (Real.exp_nonneg _) Gpos.le) D0
    refine (mul_le_mul (Real.exp_le_exp.2 h1) (pow_le_pow_left₀ n0 h4 t) (pow_nonneg n0 _)
      (Real.exp_nonneg _)).trans ?_
    have e : Real.exp (-A + ((1 - ρ) * A + d1 * A + err)) * (Real.exp ηL * G * (1 + Real.exp (-a))) ^ t
        = Real.exp (-A) * G ^ t * (Real.exp ((1 - ρ) * A + d1 * A + err + t * ηL) * (1 + Real.exp (-a)) ^ t) := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, Real.exp_add (-A),
        Real.exp_add ((1 - ρ) * A + d1 * A + err) (t * ηL)]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 ?_)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.exp_nonneg _)) ht2) (pow_nonneg (by positivity) _)
      (Real.exp_nonneg _)) (mul_nonneg (Real.exp_nonneg _) (pow_nonneg Gpos.le _))
    have h10 : (t : ℝ) * ηL ≤ 2 * (a ^ 18)⁻¹ :=
      mul_le_mul tR2 E4 (by
        rw [hηL]
        exact mul_nonneg NR.le (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) r0.le) _)))
        two_pos.le
    have h11 : a ^ (-18 : ℤ) = (a ^ 18)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [h11]
    have h12 : 0 ≤ (a ^ 18)⁻¹ := inv_nonneg.2 (pow_nonneg a0.le _)
    linarith
  have Gt : Real.exp (-(2 * a ^ 4)) ≤ G ^ t := by
    have h1 : Real.exp (-a ^ 4) ^ t ≤ G ^ t := pow_le_pow_left₀ (Real.exp_nonneg _) (Gbl.trans GbG) t
    refine le_trans ?_ h1
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right tR2 (pow_nonneg a0.le 4)
    linarith
  have base : ∀ x : ℝ, a + a ^ 3 + 2 * a ^ 4 ≤ x →
      Real.exp (-x) ≤ Real.exp (-A) * G ^ t * Real.exp (-a) := by
    intro x hx
    refine le_trans (Real.exp_le_exp.2 (show -x ≤ -A + -(2 * a ^ 4) + -a by linarith)) ?_
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Gt (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have small : ∀ j : ℕ, 5 ≤ j → a + a ^ 3 + 2 * a ^ 4 ≤ a ^ j := by
    intro j hj
    have p1 : a ≤ a ^ 4 := le_self_pow₀ a1 (by norm_num)
    have p3 : a ^ 3 ≤ a ^ 4 := pw (by norm_num)
    have h := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ a by linarith) (pow_nonneg a0.le 4)
    rw [← pow_succ'] at h
    simp only [Nat.reduceAdd] at h
    have := pw hj
    linarith
  have second : W * Z ≤ Real.exp (-A) * G ^ t * Real.exp (-a) := WZ.trans (base _ (small 140 (by norm_num)))
  have third : (t : ℝ) * (D * (1 + D) ^ (t - 1)) ≤ Real.exp (-A) * G ^ t * (4 * Real.exp (-a)) := by
    have h1 : (1 + D) ^ (t - 1) ≤ 2 := by
      have : (1 + D) ^ (t - 1) ≤ (1 + D) ^ 1 := pow_le_pow_right₀ (by linarith) (by omega)
      rw [pow_one] at this
      linarith
    have h2 : (t : ℝ) * (D * (1 + D) ^ (t - 1)) ≤ 2 * (D * 2) :=
      mul_le_mul tR2 (mul_le_mul_of_nonneg_left h1 D0) (mul_nonneg D0 (pow_nonneg (by linarith) _)) two_pos.le
    have h3 := Dle.trans (base _ (small 38 (by norm_num)))
    linarith
  have total : Real.exp (-(1 - d1) * (ρ * A - err)) * (Gn N k σ r + D) ^ t + W * Z
        + (t : ℝ) * (D * (1 + D) ^ (t - 1)) ≤ (1 + δ) * Real.exp (-A) * G ^ t := by
    refine (add_le_add (add_le_add first second) third).trans ?_
    have := mul_le_mul_of_nonneg_left hbr (mul_nonneg (Real.exp_nonneg (-A)) (pow_nonneg Gpos.le t))
    have e : (1 + δ) * Real.exp (-A) * G ^ t = Real.exp (-A) * G ^ t * (1 + δ) := by ring
    rw [e]
    refine le_trans (le_of_eq ?_) this
    ring
  refine (mul_le_mul_of_nonneg_left total (pow_nonneg KF.le t)).trans_eq ?_
  unfold Cm
  rw [← hG, mul_pow]
  ring

end

end BoundedDegree.Blocks
