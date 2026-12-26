module

public import Schedules.T2G

/-!
# Theorem 2: the mean number of bichromatic 4-cycles
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix Sequential Filter
open scoped Topology

variable {N : ℕ}

/-! ## The theorem -/

theorem eventually_tail : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ 8 ≤ 10 ^ kk N := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 16 (show (1 : ℝ) < 10 by norm_num)
  have l2 := (lim.comp (tendsto_add_atTop_nat 1)).eventually_le_const
    (show (0 : ℝ) < 1 / 10 ^ 17 by positivity)
  have kt : Tendsto kk atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨(10 * b) ^ 2, fun N hN => ?_⟩
    have : 10 * b ≤ Nat.sqrt N := Nat.le_sqrt'.2 hN
    unfold kk
    omega
  filter_upwards [kt.eventually l2] with N h
  set k := kk N with hk
  simp only [Function.comp_apply] at h
  have N1 : N ≤ (10 * (k + 1)) ^ 2 := by
    have a := Nat.lt_succ_sqrt' N
    have b : Nat.sqrt N + 1 ≤ 10 * (k + 1) := by rw [hk]; unfold kk; omega
    exact a.le.trans (Nat.pow_le_pow_left b 2)
  have N2 : (N : ℝ) ≤ (10 * ((k : ℝ) + 1)) ^ 2 := by exact_mod_cast N1
  have N3 := pow_le_pow_left₀ (Nat.cast_nonneg _) N2 8
  refine N3.trans ?_
  have p : (0 : ℝ) < 10 ^ (k + 1) := by positivity
  rw [div_le_iff₀ p] at h
  push_cast at h
  have e : ((10 * ((k : ℝ) + 1)) ^ 2) ^ 8 = 10 ^ 16 * ((k : ℝ) + 1) ^ 16 := by
    rw [← pow_mul, mul_pow]
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  rw [pow_succ]
  ring

theorem EU_Y (ne : (factorizations N).Nonempty) (h2 : 2 ≤ N - 1) {a t : ℕ} (ta : t < a) (tD : t < N - 1) :
    EU N (fun F => YA (range a) (rounds t F) (ext F t)) = t * gam N := by
  have e : ∀ F : Fin (N - 1) → Perm (Fin N), YA (range a) (rounds t F) (ext F t) = ∑ i ∈ range t, Zc F i t t := by
    intro F
    have At_t : At (range a) (rounds t F) = range t := by
      unfold At
      rw [length_rounds]
      exact filter_true_of_mem fun i hi => mem_range.2 ((mem_range.1 hi).trans ta)
    unfold YA
    rw [At_t]
    exact sum_congr rfl fun i hi => by rw [rnd_rounds (mem_range.1 hi), Zc_ijj]
  simp only [e]
  rw [EU_sum]
  rw [sum_congr rfl fun i hi => EU_Zc_two h2 ((mem_range.1 hi).trans tD) tD (mem_range.1 hi).ne,
    sum_const, card_range, nsmul_eq_mul]

theorem EU_B (ne : (factorizations N).Nonempty) (big : Big N) {a t : ℕ} (ta : t < a) (ha : 1000 * a ≤ N) :
    |EU N (fun F => Bst (range a) (rounds t F)) - t * (1 + 2 / (N : ℝ))| ≤
      t * (10000000 * ((t : ℝ) + 1) * (1 + gam N) / (N : ℝ) ^ 2) := by
  have e : ∀ F : Fin (N - 1) → Perm (Fin N), Bst (range a) (rounds t F) =
      ∑ i ∈ range t, ex (hostGraph (rounds t F)) (fun σ => (Yst (ext F i) σ : ℝ)) := by
    intro F
    have At_t : At (range a) (rounds t F) = range t := by
      unfold At
      rw [length_rounds]
      exact filter_true_of_mem fun i hi => mem_range.2 ((mem_range.1 hi).trans ta)
    have y : (fun σ => YA (range a) (rounds t F) σ) =
        fun σ => ∑ i ∈ range t, (Yst (ext F i) σ : ℝ) := by
      funext σ
      unfold YA
      rw [At_t]
      exact sum_congr rfl fun i hi => by rw [rnd_rounds (mem_range.1 hi)]
    rw [Bst_eq, show YA (range a) (rounds t F) = fun σ => ∑ i ∈ range t, (Yst (ext F i) σ : ℝ) from y]
    unfold ex
    rw [sum_comm, sum_div]
  simp only [e]
  rw [EU_sum]
  have c : (t : ℝ) * (1 + 2 / (N : ℝ)) = ∑ i ∈ range t, (1 + 2 / (N : ℝ)) := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [c, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i hi => EU_cond ne big (t := t) (i := i)
    (le_trans (Nat.mul_le_mul_left _ ta.le) ha) (mem_range.1 hi)).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

theorem sum_cast_range (a : ℕ) : ∑ t ∈ range a, (t : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih]; push_cast; ring

set_option maxHeartbeats 3200000 in
/-- The estimate of `gam` for one choice of the window `a = N / m`. -/
theorem gam_estimate (big : Big N) (ne : (factorizations N).Nonempty) (tail : (N : ℝ) ^ 8 ≤ 10 ^ kk N)
    {m : ℕ} (hm : 1000 ≤ m) (hmN : 4 * m ≤ N) (hb : 1000 * blockSize N ≤ N) :
    |(N : ℝ) * (gam N - 1 - 2 / N)| ≤
      (100000000000000000000 : ℝ) * (1 + gam N) / m + 16 * (m : ℝ) ^ 4 * |relEnt N (N - 1 - blockSize N)| := by
  set a := N / m with ha
  set k := N - 1 - blockSize N with hk
  set H := |relEnt N k| with hH
  have NN := big.large
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast NN
  have hN0 : (0 : ℝ) < N := by linarith
  have mR : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := by linarith
  have am : a * m ≤ N := Nat.div_mul_le_self N m
  have am2 : N < (a + 1) * m := by
    have h1 := Nat.div_add_mod N m
    have h2 := Nat.mod_lt N (show 0 < m by omega)
    rw [← ha] at h1
    have e : (a + 1) * m = m * a + m := by ring
    omega
  have a4 : 4 ≤ a := by rw [ha, Nat.le_div_iff_mul_le (by omega)]; exact hmN
  have aN : 1000 * a ≤ N := (Nat.mul_le_mul_right a hm).trans (by rw [Nat.mul_comm]; exact am)
  have ak : a ≤ k := by omega
  have kD : k ≤ N - 1 := by omega
  have aD : a < N - 1 := by omega
  have amR : (a : ℝ) * m ≤ N := by exact_mod_cast am
  have am2R : (N : ℝ) < ((a : ℝ) + 1) * m := by exact_mod_cast am2
  have a4R : (4 : ℝ) ≤ a := by exact_mod_cast a4
  set θ : ℝ := 1 / (m : ℝ) ^ 2 with hθ
  have θ0 : 0 < θ := by positivity
  have θ4 : θ ≤ 1 / 4 := by
    rw [hθ]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  set S : ℝ := ∑ t ∈ range a, (t : ℝ) with hS
  have Sv : S = (a : ℝ) * ((a : ℝ) - 1) / 2 := sum_cast_range a
  have Sl : (a : ℝ) ^ 2 / 4 ≤ S := by rw [Sv]; nlinarith
  have S0 : 0 < S := lt_of_lt_of_le (by positivity) Sl
  obtain ⟨g0, gN⟩ := gam_bounds ne
  set g := gam N with hg
  -- the martingale part
  set Δ := EU N (fun F => ∑ t ∈ range a, (YA (range a) (rounds t F) (ext F t) - Bst (range a) (rounds t F))) with hΔ
  have Δb : |Δ| ≤ N * H / θ + 1000000000000000000 * a * θ := by
    have up := EU_martingale (θ := θ) big aN ak kD ne tail (by rw [abs_of_pos θ0]; exact θ4)
    have dn := EU_martingale (θ := -θ) big aN ak kD ne tail (by rw [abs_neg, abs_of_pos θ0]; exact θ4)
    rw [← hΔ] at up dn
    have q : relEnt N k + a * (10 ^ 18 * θ ^ 2 / N) ≤ H + a * (10 ^ 18 * θ ^ 2 / N) :=
      add_le_add (le_abs_self _) le_rfl
    have q' : relEnt N k + a * (10 ^ 18 * (-θ) ^ 2 / N) ≤ H + a * (10 ^ 18 * θ ^ 2 / N) := by
      rw [neg_sq]; exact q
    have u1 := up.trans q
    have d1 := dn.trans q'
    have c : 0 < θ / (N : ℝ) := div_pos θ0 hN0
    have e : θ / (N : ℝ) * (N * H / θ + 1000000000000000000 * a * θ) = H + a * (10 ^ 18 * θ ^ 2 / N) := by
      field_simp
      ring
    rw [neg_div, neg_mul] at d1
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_left ?_ c
      rw [mul_neg, e]
      linarith
    · refine le_of_mul_le_mul_left ?_ c
      rw [e]; exact u1
  -- the two other sides
  have YB : Δ = S * g - ∑ t ∈ range a, EU N (fun F => Bst (range a) (rounds t F)) := by
    rw [hΔ, EU_sum, hS, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    have ta := mem_range.1 ht
    have s : EU N (fun F => YA (range a) (rounds t F) (ext F t) - Bst (range a) (rounds t F)) =
        EU N (fun F => YA (range a) (rounds t F) (ext F t)) - EU N (fun F => Bst (range a) (rounds t F)) := by
      unfold EU
      rw [sum_sub_distrib, smul_sub]
    rw [s, EU_Y ne (by omega) ta (ta.trans aD)]
  set E : ℝ := 10000000 * (a : ℝ) * (1 + g) / (N : ℝ) ^ 2 with hE
  have E0 : 0 ≤ E := by positivity
  have Bb : |(∑ t ∈ range a, EU N (fun F => Bst (range a) (rounds t F))) - S * (1 + 2 / (N : ℝ))| ≤ S * E := by
    rw [hS, sum_mul, ← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
    have ta := mem_range.1 ht
    refine (EU_B ne big ta aN).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hE]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (by linarith)) (sq_nonneg _)
    exact_mod_cast ta
  have main : S * |g - 1 - 2 / N| ≤ S * E + (N * H / θ + 1000000000000000000 * a * θ) := by
    have e : S * |g - 1 - 2 / (N : ℝ)| = |S * (g - 1 - 2 / N)| := by rw [abs_mul, abs_of_pos S0]
    have e2 : S * (g - 1 - 2 / (N : ℝ)) =
        Δ + ((∑ t ∈ range a, EU N (fun F => Bst (range a) (rounds t F))) - S * (1 + 2 / (N : ℝ))) := by
      rw [YB]; ring
    rw [e, e2]
    exact (abs_add_le _ _).trans (by linarith)
  have t1 : (N : ℝ) * E ≤ 10000000 * (1 + g) / m := by
    have e : (N : ℝ) * E = 10000000 * (1 + g) * (a / N) := by
      rw [hE]; field_simp
    rw [e, div_eq_mul_one_div (10000000 * (1 + g))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ hN0 m0, one_mul]; exact amR
  have am3 : (N : ℝ) / 2 ≤ (a : ℝ) * m := by
    have : (m : ℝ) ≤ N / 4 := by
      have : (4 : ℝ) * m ≤ N := by exact_mod_cast hmN
      linarith
    nlinarith
  have S16 : (N : ℝ) ^ 2 ≤ 16 * (m : ℝ) ^ 2 * S := by
    have p := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ N / 2) am3 2
    have q := mul_le_mul_of_nonneg_left Sl (show (0 : ℝ) ≤ 16 * (m : ℝ) ^ 2 by positivity)
    nlinarith
  have t2 : (N : ℝ) * (N * H / θ) ≤ S * (16 * (m : ℝ) ^ 4 * H) := by
    have e : (N : ℝ) * (N * H / θ) = (N : ℝ) ^ 2 * ((m : ℝ) ^ 2 * H) := by
      rw [hθ]; field_simp
    have H0 : 0 ≤ H := abs_nonneg _
    rw [e]
    refine (mul_le_mul_of_nonneg_right S16 (by positivity)).trans (le_of_eq (by ring))
  have t3 : (N : ℝ) * (1000000000000000000 * a * θ) ≤ S * (16000000000000000000 / m) := by
    have e : (N : ℝ) * (1000000000000000000 * a * θ) = 1000000000000000000 * ((N : ℝ) * a) / (m : ℝ) ^ 2 := by
      rw [hθ]; field_simp
    have e2 : S * (16000000000000000000 / (m : ℝ)) = 16000000000000000000 * S * m / (m : ℝ) ^ 2 := by
      field_simp
    rw [e, e2]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have n1 : (N : ℝ) ≤ 2 * ((a : ℝ) * m) := by linarith
    have q := mul_le_mul_of_nonneg_right n1 (show (0 : ℝ) ≤ a by positivity)
    have r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Sl (show (0 : ℝ) ≤ 8 by norm_num)) m0.le
    nlinarith
  have all : S * |(N : ℝ) * (g - 1 - 2 / N)| ≤
      S * (100000000000000000000 * (1 + g) / m + 16 * (m : ℝ) ^ 4 * H) := by
    have e : S * |(N : ℝ) * (g - 1 - 2 / N)| = N * (S * |g - 1 - 2 / N|) := by
      rw [abs_mul, abs_of_pos hN0]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left main hN0.le).trans ?_
    have e2 : (N : ℝ) * (S * E + (N * H / θ + 1000000000000000000 * a * θ)) =
        S * (N * E) + N * (N * H / θ) + N * (1000000000000000000 * a * θ) := by ring
    rw [e2]
    have a1 := mul_le_mul_of_nonneg_left t1 S0.le
    have last : 10000000 * (1 + g) / (m : ℝ) + 16000000000000000000 / m ≤ 100000000000000000000 * (1 + g) / m := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ m0.le
      linarith
    have a2 := mul_le_mul_of_nonneg_left last S0.le
    rw [mul_add] at a2
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left all S0

theorem sum_pairs_eq (F : Fin (N - 1) → Perm (Fin N)) (Fo : IsOneFactorization F) :
    4 * (bichromaticFourCycles F : ℝ) =
      ∑ p ∈ univ.filter (fun p : Fin (N - 1) × Fin (N - 1) => p.1 < p.2), Zc F p.1.1 p.2.1 p.2.1 := by
  unfold bichromaticFourCycles
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have lt : p.1 < p.2 := (mem_filter.1 hp).2
  have d : ∀ v, F p.1 v ≠ F p.2 v := by
    intro v q
    have := ext_inj Fo p.1.2 p.2.2 (x := v) (by rw [ext_of_lt F p.1.2, ext_of_lt F p.2.2]; exact q)
    exact lt.ne (Fin.ext this)
  rw [Zc_ijj, ext_of_lt F p.1.2, ext_of_lt F p.2.2]
  exact_mod_cast four_mul_fourCycles (Fo.1 _) (Fo.1 _) d

theorem EU_X (ne : (factorizations N).Nonempty) (h2 : 2 ≤ N - 1) :
    EU N (fun F => (bichromaticFourCycles F : ℝ)) = ((N : ℝ) - 1) * ((N : ℝ) - 2) / 8 * gam N := by
  set P := univ.filter (fun p : Fin (N - 1) × Fin (N - 1) => p.1 < p.2) with hP
  have four : EU N (fun F => 4 * (bichromaticFourCycles F : ℝ)) = P.card * gam N := by
    rw [EU_congr fun F hF => sum_pairs_eq F (mem_factorizations.1 hF), EU_sum]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    have lt : p.1 < p.2 := (mem_filter.1 hp).2
    exact EU_Zc_two h2 p.1.2 p.2.2 fun q => lt.ne (Fin.ext q)
  rw [EU_const_mul] at four
  have cardP : (P.card : ℝ) = ((N : ℝ) - 1) * ((N : ℝ) - 2) / 2 := by
    have c : P.card = ∑ j : Fin (N - 1), j.1 := by
      rw [hP, card_filter, ← univ_product_univ, sum_product_right]
      refine sum_congr rfl fun j _ => ?_
      rw [← card_filter, show (univ.filter fun i : Fin (N - 1) => i < j) = Iio j by ext; simp, Fin.card_Iio]
    rw [c, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)), sum_cast_range,
      Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [cardP] at four
  linear_combination four / 4

set_option maxHeartbeats 3200000 in
theorem theoremMean : TheoremMean := by
  unfold TheoremMean
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1000000000000000000000000 (100000000000000000000000 / ε))
  have mB : (1000000000000000000000000 : ℝ) ≤ m := (le_max_left _ _).trans hm
  have mR : (1000 : ℝ) ≤ m := le_trans (by norm_num) mB
  have m1000 : 1000 ≤ m := by exact_mod_cast mR
  have m0 : (0 : ℝ) < m := by linarith
  have mε : 100000000000000000000000 ≤ ε * m := by
    have := (le_max_right _ _).trans hm
    rwa [div_le_iff₀ hε, mul_comm] at this
  have two : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id
  have big : ∀ᶠ n : ℕ in atTop, Big (2 * n) := by
    filter_upwards [two.eventually eventually_big] with n h using h (even_two_mul n)
  have ne : ∀ᶠ n : ℕ in atTop, (factorizations (2 * n)).Nonempty := eventually_nonempty
  have tail := two.eventually eventually_tail
  have large : ∀ᶠ n : ℕ in atTop, 4 * m ≤ 2 * n ∧ (100000 : ℝ) ≤ (2 * n : ℕ) ∧ 1 ≤ ε * (2 * n : ℕ) / 8 := by
    obtain ⟨K, hK⟩ := exists_nat_ge (max (max (4 * (m : ℝ)) 100000) (8 / ε))
    refine eventually_atTop.2 ⟨K, fun n hn => ?_⟩
    have c : (K : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (show K ≤ 2 * n by omega)
    have a1 : (4 * (m : ℝ)) ≤ (2 * n : ℕ) := ((le_max_left _ _).trans (le_max_left _ _)).trans (hK.trans c)
    refine ⟨by exact_mod_cast a1, ((le_max_right _ _).trans (le_max_left _ _)).trans (hK.trans c), ?_⟩
    have := (le_max_right _ _).trans (hK.trans c)
    rw [div_le_iff₀ hε] at this
    linarith
  have hb : ∀ᶠ n : ℕ in atTop, 1000 * blockSize (2 * n) ≤ 2 * n := by
    have l := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - 1 / 200 by norm_num)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp two)
    filter_upwards [l.eventually_le_const (show (0 : ℝ) < 1 / 1000 by norm_num), eventually_ge_atTop 1]
      with n h n1
    simp only [Function.comp_apply] at h
    have x0 : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
    have e : ((2 * n : ℕ) : ℝ) ^ (-(1 - 1 / 200) : ℝ) = ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) / (2 * n : ℕ) := by
      rw [show (-(1 - 1 / 200) : ℝ) = 1 / 200 - 1 by ring, Real.rpow_sub x0, Real.rpow_one]
    rw [e, div_le_iff₀ x0] at h
    have f : (blockSize (2 * n) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200) := by
      unfold blockSize
      exact Nat.floor_le (Real.rpow_nonneg x0.le _)
    have : (1000 : ℝ) * blockSize (2 * n) ≤ (2 * n : ℕ) := by linarith
    exact_mod_cast this
  have ent : ∀ᶠ n : ℕ in atTop, 16 * (m : ℝ) ^ 4 * |relEnt (2 * n) (2 * n - 1 - blockSize (2 * n))| ≤ min ε 1 := by
    have l := (theoremEntropy.abs).const_mul (16 * (m : ℝ) ^ 4)
    rw [abs_zero, mul_zero] at l
    exact l.eventually_le_const (lt_min hε one_pos)
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (big.and (ne.and (tail.and (large.and (hb.and ent)))))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨b, f, tl, ⟨l1, l2, l3⟩, bs, et⟩ := h n hn
  set N := 2 * n with hN
  clear_value N
  have hN0 : (0 : ℝ) < N := by linarith
  have est := gam_estimate b f tl m1000 l1 bs
  obtain ⟨g0, gN⟩ := gam_bounds f
  set g := gam N with hg
  set δ := g - 1 - 2 / (N : ℝ) with hδ
  have est2 : |(N : ℝ) * δ| ≤ 100000000000000000000 * (1 + g) / m + min ε 1 := est.trans (add_le_add le_rfl et)
  have c : 100000000000000000000 * (1 + g) / (m : ℝ) ≤ ε * (1 + g) / 1000 := by
    rw [div_le_div_iff₀ m0 (by norm_num)]
    have := mul_le_mul_of_nonneg_left mε (show 0 ≤ 1 + g by linarith)
    nlinarith
  -- `g` is bounded
  have g4 : g ≤ 4 := by
    by_contra gc
    push Not at gc
    have m100 : (100000000000000000000 : ℝ) * (1 + g) / m ≤ (1 + g) / 1000 := by
      rw [div_le_div_iff₀ m0 (by norm_num)]
      have := mul_le_mul_of_nonneg_left mB (show 0 ≤ 1 + g by linarith)
      linarith
    have u := (abs_le.1 (est2.trans (add_le_add m100 (min_le_right ε 1)))).2
    have d1 : (N : ℝ) * (g - 2) ≤ N * δ := by
      refine mul_le_mul_of_nonneg_left ?_ hN0.le
      have : 2 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; linarith
      rw [hδ]; linarith
    have d2 := mul_le_mul_of_nonneg_right l2 (show 0 ≤ g - 2 by linarith)
    linarith
  have est3 : |(N : ℝ) * δ| ≤ ε / 100 + ε := by
    refine est2.trans (add_le_add (c.trans ?_) (min_le_left ε 1))
    have := mul_le_mul_of_nonneg_left (show 1 + g ≤ 5 by linarith) hε.le
    linarith
  rw [Real.dist_eq, sub_zero, EU_X f (by omega), ← hg]
  have e : (((N : ℝ) - 1) * ((N : ℝ) - 2) / 8 * g - N * ((N : ℝ) - 1) / 8) / N =
      ((N : ℝ) - 1) / N * ((((N : ℝ) - 2) * δ - 4 / N) / 8) := by
    rw [hδ]; field_simp; ring
  rw [e, abs_mul]
  have q1 : |((N : ℝ) - 1) / N| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (by linarith) hN0.le), div_le_one hN0]; linarith
  have q2 : |((N : ℝ) - 2) * δ - 4 / N| ≤ ε / 100 + ε + 4 / N := by
    have a1 : |((N : ℝ) - 2) * δ| ≤ |(N : ℝ) * δ| := by
      rw [abs_mul, abs_mul, abs_of_pos hN0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N - 2)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have a2 : |(4 : ℝ) / N| = 4 / N := abs_of_nonneg (by positivity)
    have := abs_sub (((N : ℝ) - 2) * δ) (4 / N)
    rw [a2] at this
    linarith
  have q3 : 4 / (N : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hN0]; linarith
  have q4 : |(((N : ℝ) - 2) * δ - 4 / N) / 8| < ε := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_lt_iff₀ (by norm_num)]
    linarith
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) q1) q4

end Schedules
