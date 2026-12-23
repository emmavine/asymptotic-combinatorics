module

public import Tours.Upper

/-!
# The construction with all the parameters fixed
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace Tours

variable {s : ℝ} {ρ : Measure ℝ}

/-- Number of auxiliary graphs. -/
def mN (K n : ℕ) : ℕ := (2 + K) * Nat.size n
/-- The threshold of the auxiliary graphs. -/
noncomputable def tN (n : ℕ) : ℝ := Real.log n ^ 2 / n

/-- The bound for the cost of an edge of the auxiliary graphs. -/
noncomputable def bN (s C θ : ℝ) (K n : ℕ) : ℝ :=
  C * (((n-1 : ℕ):ℝ) * (4 * mN K n * tN n / θ)) ^ (1/s)

/-- The total cost of the closings. -/
noncomputable def clN (s C θ : ℝ) (K n : ℕ) : ℝ :=
  mN K n * ((mN K n * (2 * Nat.size n + 1) + 1) * bN s C θ K n)

lemma size_le {n : ℕ} (hn : 0 < n) (h1 : 1 ≤ Real.log n) :
    (Nat.size n : ℝ) ≤ 3 * Real.log n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨j, hj⟩ : ∃ j, Nat.size n = j + 1 := ⟨Nat.size n - 1, by
    have := Nat.size_pos.2 hn; omega⟩
  have h2 : 2 ^ j ≤ n := Nat.lt_size.1 (by omega)
  have h3 : (j:ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
  have h4 := Real.log_two_gt_d9
  have h5 : (j:ℝ) * (1/2) ≤ j * Real.log 2 := by gcongr; linarith
  rw [hj]; push_cast; linarith

lemma tendsto_log_pow (r : ℝ) :
    Tendsto (fun n : ℕ => Real.log n ^ r / n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop r one_pos).tendsto_div_nhds_zero
  have h2 := h.comp tendsto_natCast_atTop_atTop
  refine h2.congr fun n => ?_
  simp

lemma tendsto_clN (hs : 0 < s) {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) (K : ℕ) :
    Tendsto (fun n : ℕ => clN s C θ K n / n) atTop (𝓝 0) := by
  set a : ℝ := 3 * (2 + K) with ha
  have ha1 : 1 ≤ a := by have : (0:ℝ) ≤ K := Nat.cast_nonneg K; rw [ha]; linarith
  set D : ℝ := a * (8 * a * (C * (4 * a / θ) ^ (1/s))) with hD
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (tendsto_log_pow (3 + 3 * (1/s))).const_mul D
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · refine Eventually.of_forall fun n => ?_
    unfold clN bN tN; positivity
  · filter_upwards [hlog.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with n hl hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    set ℓ := Real.log n with hℓ
    have hsz := size_le hn hl
    have hm : (mN K n : ℝ) ≤ a * ℓ := by
      unfold mN; push_cast; rw [ha]
      have : (0:ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
    have hd : ((n-1 : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hb : bN s C θ K n ≤ C * (4 * a / θ) ^ (1/s) * ℓ ^ (3 * (1/s)) := by
      unfold bN tN
      have h2 : ((n-1 : ℕ):ℝ) * (4 * mN K n * (ℓ ^ 2 / n) / θ) ≤ 4 * a / θ * ℓ ^ 3 := by
        calc _ ≤ (n:ℝ) * (4 * (a * ℓ) * (ℓ ^ 2 / n) / θ) := by gcongr
          _ = _ := by field_simp
      calc _ ≤ C * (4 * a / θ * ℓ ^ 3) ^ (1/s) := by gcongr
        _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ℓ 3,
            ← Real.rpow_mul (by linarith)]
          push_cast; ring
    have h3 : (mN K n : ℝ) * (2 * Nat.size n + 1) + 1 ≤ 8 * a * ℓ ^ 2 := by
      have h4 : (2 * (Nat.size n : ℝ) + 1) ≤ 7 * ℓ := by linarith
      have h5 : (mN K n : ℝ) * (2 * Nat.size n + 1) ≤ (a * ℓ) * (7 * ℓ) := by gcongr
      have h6 : 1 ≤ a * ℓ ^ 2 := by nlinarith
      nlinarith
    have hb0 : 0 ≤ bN s C θ K n := by unfold bN tN; positivity
    have h7 : clN s C θ K n ≤ D * ℓ ^ (3 + 3 * (1/s)) := by
      unfold clN
      calc _ ≤ (a * ℓ) * ((8 * a * ℓ ^ 2) * (C * (4 * a / θ) ^ (1/s) * ℓ ^ (3 * (1/s)))) := by
            gcongr
        _ = D * (ℓ ^ 3 * ℓ ^ (3 * (1/s))) := by rw [hD]; ring
        _ = _ := by
            rw [Real.rpow_add (by linarith), ← Real.rpow_natCast ℓ 3]; norm_num
    rw [← mul_div_assoc]
    gcongr

/-- The numerical conditions hold for `n` large. -/
lemma eventually_params (K : ℕ) : ∀ᶠ n : ℕ in atTop, 40000 ≤ n ∧ 100000 ≤ tN n * n ∧
    Real.exp (-(tN n * n / 2)) ≤ (1 / (n:ℝ)) ^ (14 + K) ∧ (n:ℝ) < 4 ^ Nat.size n ∧
    ((n+1 : ℕ):ℝ) ^ (2 + K) < 2 ^ (mN K n + 1) ∧
    4 * (1 / (n:ℝ)) ^ K + 2 * (1/2) ^ n + mN K n * Real.exp (-(tN n * (((n:ℝ)/100) ^ 2 / 2)))
      ≤ 8 * (1 / (n:ℝ)) ^ K := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun n : ℕ => (n:ℝ) ^ K * (1/2:ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one K (by norm_num [abs_of_pos])
  have t2 : Tendsto (fun n : ℕ => (n:ℝ) ^ (K+1) * (Real.exp (-1)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one (K+1) (by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by norm_num))
  have t3 := tendsto_log_pow 1
  filter_upwards [eventually_ge_atTop 40000,
    hlog.eventually (eventually_ge_atTop (max 400 (2 * (14 + K : ℝ)))),
    t1.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    t2.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    t3.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (3 * (2 + K)) by positivity))]
    with n hn hl h1 h2 h3
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  set ℓ := Real.log n with hℓ
  have hl1 : 400 ≤ ℓ := (le_max_left _ _).trans hl
  have hl2 : 2 * (14 + K : ℝ) ≤ ℓ := (le_max_right _ _).trans hl
  have htn : tN n * n = ℓ ^ 2 := by unfold tN; field_simp; rfl
  have hsz : n < 2 ^ Nat.size n := Nat.lt_size_self n
  refine ⟨hn, by rw [htn]; nlinarith, ?_, ?_, ?_, ?_⟩
  · rw [htn, one_div, inv_pow, ← Real.exp_log (show (0:ℝ) < (n:ℝ) ^ (14+K) by positivity),
      ← Real.exp_neg, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    push_cast; nlinarith
  · calc (n:ℝ) < 2 ^ Nat.size n := by exact_mod_cast hsz
      _ ≤ 4 ^ Nat.size n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · have h4 : n + 1 ≤ 2 ^ Nat.size n := hsz
    have h5 : (n+1) ^ (2+K) ≤ 2 ^ mN K n := by
      refine (Nat.pow_le_pow_left h4 _).trans_eq ?_
      rw [← pow_mul]; unfold mN; ring_nf
    have h6 : (n+1) ^ (2+K) < 2 ^ (mN K n + 1) := by
      rw [pow_succ]; have : 0 < 2 ^ mN K n := by positivity
      omega
    exact_mod_cast h6
  · have hK : 0 < (n:ℝ) ^ K := by positivity
    have e1 : (1 / (n:ℝ)) ^ K = 1 / (n:ℝ) ^ K := by rw [one_div_pow]
    have a1 : (1/2:ℝ) ^ n ≤ (1 / (n:ℝ)) ^ K := by
      rw [e1, le_div_iff₀ hK]; linarith
    have hm : (mN K n : ℝ) ≤ n := by
      have h4 := size_le hn0 (by linarith)
      rw [Real.rpow_one, div_lt_iff₀ hn'] at h3
      have h5 : ℓ * (3 * (2 + K)) < n := by
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h3; exact h3
      unfold mN; push_cast
      have : (0:ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
    have a2 : (mN K n : ℝ) * Real.exp (-(tN n * (((n:ℝ)/100) ^ 2 / 2))) ≤ (1 / (n:ℝ)) ^ K := by
      have h6 : (n:ℝ) ≤ tN n * (((n:ℝ)/100) ^ 2 / 2) := by
        have : tN n * (((n:ℝ)/100) ^ 2 / 2) = ℓ ^ 2 * n / 20000 := by
          rw [← htn]; ring
        have h8 : 20000 ≤ ℓ ^ 2 := by nlinarith
        rw [this, le_div_iff₀ (by norm_num), mul_comm]
        exact mul_le_mul_of_nonneg_right h8 hn'.le
      have h7 : Real.exp (-(tN n * (((n:ℝ)/100) ^ 2 / 2))) ≤ Real.exp (-1) ^ n := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith)
      rw [e1, le_div_iff₀ hK]
      calc _ ≤ (n:ℝ) * Real.exp (-1) ^ n * (n:ℝ) ^ K := by gcongr
        _ = (n:ℝ) ^ (K+1) * Real.exp (-1) ^ n := by ring
        _ ≤ 1 := h2.le
    have a3 : 0 ≤ (1 / (n:ℝ)) ^ K := by positivity
    linarith

lemma asm_nonneg (n k m : ℕ) : ∀ᵐ x ∂smpLaw n k m, ∀ i, 0 ≤ asm x i := by
  have h1 : ∀ᵐ ω ∂(Measure.pi fun _ : Idx n k m => expMeasure 1), ∀ i, 0 ≤ ω i :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ => expMeasure 1) i).quasiMeasurePreserving.ae
      exp_ae_nonneg
  exact mp_asm.quasiMeasurePreserving.ae h1

lemma tourCost_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (z : Sym2 (Fin n) → ℝ) :
    tourCost (fun e => c * z e) = c * tourCost z := by
  classical
  unfold tourCost leastCost
  split_ifs with h
  · obtain ⟨M, hM, he⟩ := exists_mem_eq_inf' h fun M => ∑ e ∈ M, z e
    rw [he]
    refine le_antisymm ?_ ?_
    · refine (inf'_le _ hM).trans_eq (mul_sum _ _ _).symm
    · refine le_inf' _ _ fun M' hM' => ?_
      rw [← mul_sum, ← he]
      exact mul_le_mul_of_nonneg_left (inf'_le (fun M => ∑ e ∈ M, z e) hM') hc
  · rw [mul_zero]

/-- **The construction**, with probability `1 - O(n^{-K})`. -/
theorem bundle (hs : 0 < s) (hρ : IsCostLaw s ρ) {Z : ℝ} (hZ : ρ (Set.Ioi Z) = 0) {θ c : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) (hc : (1 / (1 - θ)) ^ (1/s) < c) {K : ℕ} (hK : 10400 ≤ K) :
    ∃ A : ℝ, 0 < A ∧ ∃ cl : ℕ → ℝ, Tendsto (fun n : ℕ => cl n / n) atTop (𝓝 0) ∧
      ∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, 0 < mN K n ∧
        ∃ 𝒢 : Set (Smp n (5 + 2*K) (mN K n)),
          (smpLaw n (5 + 2*K) (mN K n)).real 𝒢ᶜ ≤ 8 * (1 / (n:ℝ)) ^ K ∧ ∀ x ∈ 𝒢, ∃ N : ℝ,
            ((n-1 : ℕ):ℝ) ^ (1/s) * tourCost (zOf ρ θ x)
              ≤ c * ∑ e ∈ Mopt L (primW s ρ x.1), primW s ρ x.1 e + N + cl n ∧
            N ≤ R1 s A (n-1) x.2.1 ∧ ∀ δ : ℝ, 0 < δ →
              ((pdat (Mopt L (primW s ρ x.1))).1.length : ℝ) ≤ δ * n →
              N ≤ Real.sqrt (2 * (5 + 2*K : ℕ) * (6 * (δ * n) * Real.log (1 + 1 / δ)))
                * Real.sqrt (R2 s A (n-1) x.2.1) := by
  obtain ⟨-, C, hC, hgC⟩ := gF_bound hs hρ hZ
  obtain ⟨y₀, hy₀, hratio⟩ := gF_ratio hs hρ h1 h0.le hc
  have hθ : 0 < 1 - θ := by linarith
  have hc0 : 0 < c := lt_trans (by positivity) hc
  set k := 5 + 2*K with hk
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  set A := C * (4 * k / θ) ^ (1/s) with hA
  refine ⟨A, by positivity, clN s C θ K, tendsto_clN hs hC h0 K, fun L hL => ?_⟩
  -- open edges have small primary variables
  obtain ⟨y₁, hy₁, hy₁0, hgy⟩ : ∃ y₁, y₁ ≤ y₀ ∧ 0 < y₁ ∧ 0 < gF ρ y₁ := by
    have ha := (gF_asymp hs hρ).eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ha
    have hu : 0 < u := hu
    refine ⟨min y₀ (u/2), min_le_left _ _, by positivity, ?_⟩
    have h2 : min y₀ (u/2) ∈ Set.Ioo 0 u :=
      ⟨by positivity, (min_le_right _ _).trans_lt (by linarith)⟩
    have h3 : 0 < gF ρ (min y₀ (u/2)) / (min y₀ (u/2)) ^ (1/s) := hsub h2
    have h4 : 0 < (min y₀ (u/2)) ^ (1/s) := by positivity
    have := mul_pos h3 h4; rwa [div_mul_cancel₀ _ h4.ne'] at this
  have hbig : Tendsto (fun n : ℕ => ((n-1 : ℕ):ℝ) ^ (1/s) * gF ρ y₁) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_sub_atTop_nat 1))).atTop_mul_const hgy
  filter_upwards [eventually_params K, hbig.eventually (eventually_gt_atTop (2 * L))]
    with n ⟨hn, p1, p2, p3, p4, p5⟩ hnL
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hm : 0 < mN K n := Nat.mul_pos (by omega) (Nat.size_pos.2 hn0)
  have hm' : (0:ℝ) < mN K n := by exact_mod_cast hm
  refine ⟨hm, {x | (∀ i, 0 ≤ asm x i) ∧ Succ s ρ L (tN n) (Nat.size n) (mN K n) x}, ?_, ?_⟩
  · have h2 := succ_prob (k := k) (m := mN K n) hρ hK rfl hn p1 p2 p3 p4 L
    refine le_trans ?_ (h2.trans p5)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [asm_nonneg n k (mN K n)] with x hx hx' hS
    exact hx' ⟨hx, hS⟩
  · rintro x ⟨hx0, hS⟩
    set d : ℝ := ((n-1 : ℕ):ℝ) with hd
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hds : 0 ≤ d ^ (1/s) := by positivity
    set W := primW s ρ x.1 with hW
    have hW0 : ∀ e, 0 ≤ W e := fun e => mul_nonneg hds (gF_nonneg _)
    set M := Mopt L W with hM
    have hMp := Mopt_pfac L W
    have hspec := pdat_spec hMp
    obtain ⟨hCp, -, hF, hQ, -⟩ := hspec
    have hyb : ∀ ℓ u v, 0 ≤ x.2.1 (ℓ, u, v) := fun ℓ u v => hx0 (.inr (.inl (ℓ, u, v)))
    have hpay := Ye_le h0 h1 hk0 hm x
    have hgm := gF_mono hρ
    have hgraph : ∀ (e : Sym2 (Fin n)) (t : ℝ), t ≤ tN n → Ye θ x e ≤ t * (4 * mN K n / θ) →
        d ^ (1/s) * zOf ρ θ x e ≤ bN s C θ K n := by
      intro e t ht hY
      have h2 : Ye θ x e ≤ 4 * mN K n * tN n / θ := by
        refine hY.trans ?_
        calc _ ≤ tN n * (4 * mN K n / θ) := by gcongr
          _ = _ := by ring
      have h3 : 0 ≤ 4 * mN K n * tN n / θ := by unfold tN; positivity
      unfold zOf bN
      calc _ ≤ d ^ (1/s) * (C * (4 * mN K n * tN n / θ) ^ (1/s)) := by
            gcongr; exact (hgm h2).trans (hgC _ h3)
        _ = _ := by rw [Real.mul_rpow hd0 h3]; ring
    have hP : Paid n k (mN K n) s A (n-1) M (fun e => c * W e) x.2.1 (Jb (thr (tN n) x.2.2.1))
        (fun j => thr (tN n) (x.2.2.2 j)) (bN s C θ K n) (fun e => d ^ (1/s) * zOf ρ θ x e) := by
      refine ⟨fun e => mul_nonneg hds (gF_nonneg _), fun e => mul_nonneg hc0.le (hW0 e),
        fun e he => ?_, fun ℓ u v huv => ?_, by unfold bN tN; positivity,
        fun u v h => ?_, fun j u v h => ?_⟩
      · have hdiag : ¬ e.IsDiag := edge_not_diag _ ((mem_pfac.1 hMp).1 he)
        have h2 : Ye θ x e ≤ x.1 e / (1 - θ) := hpay (.inl e) hdiag
        have h3 : 0 ≤ x.1 e := hx0 (.inl e)
        have h4 : x.1 e < y₀ := by
          by_contra hcon
          rw [not_lt] at hcon
          have h5 := Mopt_open L W hW0 e he
          have h6 : d ^ (1/s) * gF ρ y₁ ≤ W e := by
            rw [hW]; unfold primW; gcongr; exact hgm (hy₁.trans hcon)
          linarith
        calc _ ≤ d ^ (1/s) * (c * gF ρ (x.1 e)) := by
              unfold zOf; gcongr; exact (hgm h2).trans (hratio _ h3 h4)
          _ = _ := by rw [hW]; unfold primW; ring
      · have h2 : Ye θ x s(u, v) ≤ x.2.1 (ℓ, u, v) / (θ / (4 * k)) :=
          hpay (.inr (.inl (ℓ, u, v))) (by simpa [ekey] using huv)
        have h3 := hyb ℓ u v
        have h4 : x.2.1 (ℓ, u, v) / (θ / (4 * k)) = 4 * k / θ * x.2.1 (ℓ, u, v) := by field_simp
        rw [h4] at h2
        unfold zOf cJ
        rw [max_eq_left h3]
        calc _ ≤ d ^ (1/s) * (C * (4 * k / θ * x.2.1 (ℓ, u, v)) ^ (1/s)) := by
              gcongr; exact (hgm h2).trans (hgC _ (by positivity))
          _ = _ := by
              rw [Real.mul_rpow (by positivity) h3, Real.mul_rpow hd0 h3, hA]; ring
      · have h2 : Ye θ x s(u, v) ≤ x.2.2.1 s(u, v) / (θ / 4) :=
          hpay (.inr (.inr (.inl s(u, v)))) (by simpa [ekey] using h.1)
        have h3 : 0 ≤ x.2.2.1 s(u, v) := hx0 (.inr (.inr (.inl s(u, v))))
        refine hgraph _ (x.2.2.1 s(u, v)) (by simpa [thr] using h.2) (h2.trans ?_)
        have : (1:ℝ) ≤ mN K n := by exact_mod_cast hm
        rw [div_eq_mul_inv, inv_div]
        gcongr
        linarith
      · have h2 : Ye θ x s(u, v) ≤ x.2.2.2 j s(u, v) / (θ / (4 * mN K n)) :=
          hpay (.inr (.inr (.inr (j, s(u, v))))) (by simpa [ekey] using h.1)
        refine hgraph _ (x.2.2.2 j s(u, v)) (by simpa [thr] using h.2) (h2.trans_eq ?_)
        rw [div_eq_mul_inv, inv_div]
    have hσ : sigOf s ρ L x.1 x.2.1 ∈ Opt (pdat M).2.1 (pdat M).2.2 (6*n+1) x.2.1 :=
      selS_mem (Opt_nonempty _)
    obtain ⟨N, e1, e2, e3⟩ := construct (by positivity : 0 ≤ A) hP (by omega) hCp hF hQ hS.ex
      hS.ex0 hσ (cycL_spec _).2.2 hS.cl
    refine ⟨N, ?_, e2, fun δ hδ hlen => ?_⟩
    · rw [tourCost_smul hds, ← mul_sum] at e1
      exact e1
    · have := e3 δ hδ hlen
      exact_mod_cast this

end Tours
