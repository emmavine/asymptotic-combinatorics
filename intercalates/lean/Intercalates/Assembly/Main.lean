module

public import Intercalates.Assembly.Blocks

@[expose] public section

/-!
# `StepAssembly` (`Proposition12 → TheoremTVLinear → TheoremNormal`)

Common centrings for the pairs of blocks, sum of the centrings, limit
theorem of `Schedules/Limit.lean`, theorem of Lévy, distribution functions.
-/

namespace Intercalates.Assembly

open Finset Equiv Filter MeasureTheory ProbabilityTheory
open Schedules (sz sum_sz sum_quad tendsto_zero_of_exp)
open scoped Topology NNReal

/-! ## Means -/

theorem EU_mul {n : ℕ} (c : ℂ) (f : (Fin n → Perm (Fin n)) → ℂ) : EU n (fun F => c * f F) = c * EU n f := by
  unfold EU
  rw [← mul_sum, mul_smul_comm]

/-- The uniform law on the Latin squares, as a measure. -/
noncomputable def lawU (n : ℕ) : @Measure (Fin n → Perm (Fin n)) ⊤ :=
  letI : MeasurableSpace (Fin n → Perm (Fin n)) := ⊤
  Measure.uniformOfFinset (latinSquares n)

local instance instMeas {n : ℕ} : MeasurableSpace (Fin n → Perm (Fin n)) := ⊤

local instance instSing {n : ℕ} : MeasurableSingletonClass (Fin n → Perm (Fin n)) := ⟨fun _ => trivial⟩

instance (n : ℕ) : IsProbabilityMeasure (lawU n) := by
  have hc : ((latinSquares n).card : ENNReal) ≠ 0 := by exact_mod_cast (card_pos.2 (nonempty_latin n)).ne'
  refine ⟨?_⟩
  unfold lawU
  rw [Measure.uniformOfFinset, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _)

theorem integral_lawU {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin n → Perm (Fin n)) → E) : ∫ F, f F ∂(lawU n) = EU n f := by
  have hc : ((latinSquares n).card : ENNReal) ≠ 0 := by exact_mod_cast (card_pos.2 (nonempty_latin n)).ne'
  unfold lawU
  rw [Measure.uniformOfFinset, integral_finsetSum_measure fun F _ =>
    (Integrable.of_finite (μ := Measure.dirac F)).smul_measure (ENNReal.inv_ne_top.2 hc)]
  simp only [integral_smul_measure, integral_dirac]
  unfold EU
  rw [smul_sum]
  simp

theorem lawU_real {n : ℕ} (P : (Fin n → Perm (Fin n)) → Prop) : (lawU n).real {F | P F} = prob n P := by
  classical
  rw [← integral_indicator_one (μ := lawU n) (s := {F | P F}) trivial, integral_lawU]
  unfold EU prob
  rw [smul_eq_mul, div_eq_inv_mul]
  congr 1
  simp [Set.indicator_apply, sum_boole]

/-! ## Common centrings -/

/-- **Few blocks, with centrings which do not depend on the family of blocks.** -/
theorem stepB {C : ℝ} (hC : Prop12With C) (hTV : LatinSeq.TheoremTVLinear) {K : ℕ} (hK : 2000 < K) :
    ∃ m : ℕ → Fin K → Fin K → ℝ,
      (∀ J : Finset (Fin K), 1000 * J.card < K → ∀ lam : Fin K → Fin K → ℝ,
        Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * ((∑ x ∈ J, ∑ y ∈ J, if x ≤ y then
            lam x y * (((blockS K F x y : ℝ) - m n x y) / n) else 0 : ℝ) : ℂ)))
          atTop (𝓝 (Complex.exp (-(((∑ x ∈ J, ∑ y ∈ J, if x ≤ y then lam x y ^ 2 * bvar K x y else 0) / 2 : ℝ) : ℂ))))) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ x y, x ≤ y →
        |m n x y - bmain K n x y| ≤ (|C| * 16 / K ^ 3 + ε) * n := by
  classical
  have hK0 : 0 < K := by omega
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
  choose c hc hcb using fun (J : Finset (Fin K)) (hJ : 1000 * J.card < K) => stepA hC hTV hK0 J hJ
  have hpair : ∀ x y : Fin K, 1000 * ({x, y} : Finset (Fin K)).card < K := fun x y => by
    have := card_le_two (a := x) (b := y); omega
  let m : ℕ → Fin K → Fin K → ℝ := fun n x y => c {x, y} (hpair x y) n x y
  -- one pair
  have hone : ∀ (J : Finset (Fin K)) (hJ : 1000 * J.card < K) (x y : Fin K), x ∈ J → y ∈ J → x ≤ y → ∀ t : ℝ,
      Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * (t * (((blockS K F x y : ℝ) - c J hJ n x y) /
        n) : ℝ))) atTop (𝓝 (Complex.exp (-((t ^ 2 * bvar K x y / 2 : ℝ) : ℂ)))) := by
    intro J hJ x y hx hy hxy t
    have h1 := hc J hJ fun x' y' => if x' = x ∧ y' = y then t else 0
    have e : ∀ G : Fin K → Fin K → ℝ, ∀ φ : ℝ → ℝ, φ 0 = 0 →
        (∑ x' ∈ J, ∑ y' ∈ J, if x' ≤ y' then φ (if x' = x ∧ y' = y then t else 0) * G x' y' else 0) = φ t * G x y := by
      intro G φ hφ
      rw [sum_eq_single_of_mem x hx fun x' _ hx' => sum_eq_zero fun y' _ => by simp [hx', hφ],
        sum_eq_single_of_mem y hy fun y' _ hy' => by simp [hy', hφ]]
      simp [hxy]
    have e1 : ∀ n (F : Fin n → Perm (Fin n)), _ = _ := fun n F =>
      e (fun x' y' => ((blockS K F x' y' : ℝ) - c J hJ n x' y') / n) id rfl
    have e2 := e (bvar K) (fun s => s ^ 2) (by norm_num)
    simp only [id] at e1
    simp only [e1, e2] at h1
    exact h1
  -- two centrings of the same pair differ by `o(N)`
  have hdiff : ∀ (J : Finset (Fin K)) (hJ : 1000 * J.card < K) (x y : Fin K), x ∈ J → y ∈ J → x ≤ y →
      Tendsto (fun n => (c J hJ n x y - m n x y) / n) atTop (𝓝 0) := by
    intro J hJ x y hx hy hxy
    refine tendsto_zero_of_exp fun t => ?_
    have h1 := hone J hJ x y hx hy hxy t
    have h2 := hone {x, y} (hpair x y) x y (by simp) (by simp) hxy t
    have h3 := h2.div h1 (Complex.exp_ne_zero _)
    rw [div_self (Complex.exp_ne_zero _)] at h3
    refine h3.congr' ?_
    filter_upwards [h1.eventually_ne (Complex.exp_ne_zero _)] with n hn
    rw [Pi.div_apply, div_eq_iff hn, ← EU_mul]
    congr 1
    funext F
    rw [← Complex.exp_add]
    congr 1
    simp only [m]
    push_cast; ring
  refine ⟨m, fun J hJ lam => ?_, fun ε hε => ?_⟩
  · have h1 := hc J hJ lam
    have h2 : Tendsto (fun n => ∑ x ∈ J, ∑ y ∈ J, if x ≤ y then
        lam x y * ((c J hJ n x y - m n x y) / n) else 0) atTop (𝓝 0) := by
      have h5 : Tendsto (fun n => ∑ x ∈ J, ∑ y ∈ J, if x ≤ y then
          lam x y * ((c J hJ n x y - m n x y) / n) else 0) atTop (𝓝 (∑ _x ∈ J, ∑ _y ∈ J, (0 : ℝ))) := by
        refine tendsto_finsetSum _ fun x hx => tendsto_finsetSum _ fun y hy => ?_
        by_cases hxy : x ≤ y
        · simp only [if_pos hxy]
          have h6 := (hdiff J hJ x y hx hy hxy).const_mul (lam x y)
          rwa [mul_zero] at h6
        · simp only [if_neg hxy]
          exact tendsto_const_nhds
      simpa only [sum_const_zero] using h5
    have h3 : Tendsto (fun n => Complex.exp (Complex.I * ((∑ x ∈ J, ∑ y ∈ J, if x ≤ y then
        lam x y * ((c J hJ n x y - m n x y) / n) else 0 : ℝ) : ℂ))) atTop (𝓝 1) := by
      have hcont : Continuous fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)) := by fun_prop
      have h4 := (hcont.tendsto 0).comp h2
      rw [show Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 by simp] at h4
      exact h4
    have h4 := h3.mul h1
    rw [one_mul] at h4
    refine h4.congr fun n => ?_
    rw [← EU_mul]
    congr 1
    funext F
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← sum_add_distrib]
    congr 3
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs
    · ring
    · ring
  · have h1 : ∀ᶠ n : ℕ in atTop, ∀ p : Fin K × Fin K, p.1 ≤ p.2 →
        |m n p.1 p.2 - bmain K n p.1 p.2| ≤ (|C| * 16 / K ^ 3 + ε) * n := by
      rw [eventually_all]
      intro p
      filter_upwards [hcb {p.1, p.2} (hpair _ _) ε hε] with n hn hp
      refine (hn p.1 (by simp) p.2 (by simp) hp).trans ?_
      have h2 : (({p.1, p.2} : Finset (Fin K)).card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
      have h3 : |C| * (({p.1, p.2} : Finset (Fin K)).card : ℝ) * 8 / K ^ 3 ≤ |C| * 16 / K ^ 3 := by
        calc _ ≤ |C| * 2 * 8 / K ^ 3 := by gcongr
          _ = _ := by ring
      gcongr
    filter_upwards [h1] with n hn x y hxy
    exact hn (x, y) hxy

/-! ## Sums over all pairs of blocks -/

theorem sum_quad' {K : ℕ} (s : Fin K → ℝ) :
    ∑ x, ∑ y, (if x ≤ y then (if x = y then s x ^ 2 / 4 else s x * s y / 2) else 0) = (∑ x, s x) ^ 2 / 4 := by
  have h := sum_quad s
  have e : ∑ x, ∑ y, (if x ≤ y then (if x = y then s x ^ 2 / 4 else s x * s y / 2) else 0) =
      2 * ∑ x, ∑ y, (if x ≤ y then (if x = y then s x ^ 2 / 8 else s x * s y / 4) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [e, h]; ring

theorem sum_bvar {K : ℕ} (hK : 0 < K) : ∑ x : Fin K, ∑ y, (if x ≤ y then bvar K x y else 0) = 1 / 4 := by
  have h := sum_quad' (K := K) fun _ => 1 / (K : ℝ)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp only [bvar, blockVar]
  rw [h]; simp [hK']

/-- The main terms of the centrings add up to `n (n - 1) / 4`, exactly. -/
theorem sum_bmain {K n : ℕ} (hK : 0 < K) :
    ∑ x : Fin K, ∑ y, (if x ≤ y then bmain K n x y else 0) = (n : ℝ) * ((n : ℝ) - 1) / 4 := by
  have hs : ∑ x : Fin K, (sz K n x : ℝ) = n := by exact_mod_cast sum_sz hK n
  have h1 := sum_quad' (K := K) fun x => (sz K n x : ℝ)
  have h2 : ∑ x : Fin K, ∑ y, (if x ≤ y then (if x = y then (sz K n x : ℝ) / 4 else 0) else 0) = (n : ℝ) / 4 := by
    rw [← hs, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp
  have h3 : ∑ x : Fin K, ∑ y, (if x ≤ y then bmain K n x y else 0) = (n : ℝ) ^ 2 / 4 - (n : ℝ) / 4 := by
    rw [← hs, ← h1, hs, ← h2, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [bmain, blockMain]
    split_ifs <;> ring
  rw [h3]; ring

/-! ## The theorem -/

/-- The normalised number of intercalates. -/
noncomputable def normX (n : ℕ) (F : Fin n → Perm (Fin n)) : ℝ :=
  ((numIntercalates F : ℝ) - (n : ℝ) * ((n : ℝ) - 1) / 4) / n

set_option maxHeartbeats 1600000 in
/-- Convergence of the characteristic functions. -/
theorem tendsto_charFun_normX (h : Proposition12) (hTV : LatinSeq.TheoremTVLinear) (u : ℝ) :
    Tendsto (fun n => ∫ F, Complex.exp (Complex.I * (u * normX n F : ℝ)) ∂(lawU n)) atTop
      (𝓝 (Complex.exp (-((u ^ 2 * (1 / 4) / 2 : ℝ) : ℂ)))) := by
  classical
  obtain ⟨C, hC⟩ := prop12_iff.1 h
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the order of the moments
  obtain ⟨k, hk, hk0, hkε⟩ : ∃ k : ℕ, Even k ∧ 0 < k ∧ 4 * (1 / 2) ^ k * Real.exp (2 * u ^ 2 * (1 / 4)) < ε / 4 := by
    have h1 : Tendsto (fun k : ℕ => 4 * (1 / 2 : ℝ) ^ k * Real.exp (2 * u ^ 2 * (1 / 4))) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 4).mul_const
        (Real.exp (2 * u ^ 2 * (1 / 4)))
      simpa using this
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (h1.eventually_lt_const (by positivity : 0 < ε / 4))
    exact ⟨2 * (k₀ + 1), even_two_mul _, by omega, hk₀ _ (by omega)⟩
  -- the number of blocks
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (4 * |u| * (16 * |C| + 1) / ε)
  set K := max K₁ (2000 * k + 2001) with hKdef
  have hK : 2000 < K := by omega
  have hKk : 2000 * k < K := by omega
  have hK0 : 0 < K := by omega
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
  have hKε : |u| * ((16 * |C| + 1) / K) < ε / 4 := by
    have h1 : 4 * |u| * (16 * |C| + 1) / ε < K := hK₁.trans_le (by exact_mod_cast le_max_left _ _)
    rw [div_lt_iff₀ hε] at h1
    rw [mul_div_assoc', div_lt_iff₀ hKR]; linarith
  obtain ⟨m, hm1, hm2⟩ := stepB hC hTV hK
  -- the variables of the limit theorem
  let Y : ∀ n, Fin K × Fin K → (Fin n → Perm (Fin n)) → ℝ := fun n p F =>
    if p.1 ≤ p.2 then ((blockS K F p.1 p.2 : ℝ) - m n p.1 p.2) / n else 0
  have hbv : ∀ x y : Fin K, 0 ≤ bvar K x y := fun x y => by unfold bvar blockVar; split_ifs <;> positivity
  let v : Fin K × Fin K → ℝ≥0 := fun p => if p.1 ≤ p.2 then (bvar K p.1 p.2).toNNReal else 0
  have hvR : ∀ p, (v p : ℝ) = if p.1 ≤ p.2 then bvar K p.1 p.2 else 0 := fun p => by
    by_cases hp : p.1 ≤ p.2
    · simp only [v, if_pos hp]; exact Real.coe_toNNReal _ (hbv _ _)
    · simp only [v, if_neg hp]; rfl
  have hV : ∑ p, (v p : ℝ) = 1 / 4 := by
    simp only [hvR]; rw [Fintype.sum_prod_type]; exact sum_bvar hK0
  have hsub : ∀ (s : Finset (Fin K × Fin K)) (lam : Fin K × Fin K → ℝ), s.card ≤ k → (∀ p ∉ s, lam p = 0) →
      Tendsto (fun n => ∫ F, Complex.exp (Complex.I * (∑ p, lam p * Y n p F : ℝ)) ∂(lawU n)) atTop
        (𝓝 (Complex.exp (-(((∑ p, lam p ^ 2 * v p) / 2 : ℝ) : ℂ)))) := by
    intro s lam hs hlam
    let J : Finset (Fin K) := s.image Prod.fst ∪ s.image Prod.snd
    have hJ : 1000 * J.card < K := by
      have h1 : J.card ≤ s.card + s.card :=
        (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
      omega
    have hout : ∀ x y, (x ∉ J ∨ y ∉ J) → lam (x, y) = 0 := by
      intro x y hxy
      refine hlam _ fun hmem => ?_
      rcases hxy with h1 | h1
      · exact h1 (mem_union_left _ (mem_image.2 ⟨_, hmem, rfl⟩))
      · exact h1 (mem_union_right _ (mem_image.2 ⟨_, hmem, rfl⟩))
    have e : ∀ G : Fin K → Fin K → ℝ, (∀ x y, (x ∉ J ∨ y ∉ J) → G x y = 0) →
        ∑ p : Fin K × Fin K, G p.1 p.2 = ∑ x ∈ J, ∑ y ∈ J, G x y := by
      intro G hG
      rw [Fintype.sum_prod_type]
      rw [← sum_subset (subset_univ J) fun x _ hx => sum_eq_zero fun y _ => hG x y (Or.inl hx)]
      exact sum_congr rfl fun x _ => (sum_subset (subset_univ J) fun y _ hy => hG x y (Or.inr hy)).symm
    have h1 := hm1 J hJ fun x y => lam (x, y)
    have e1 : ∑ p, lam p ^ 2 * (v p : ℝ) = ∑ x ∈ J, ∑ y ∈ J, if x ≤ y then lam (x, y) ^ 2 * bvar K x y else 0 := by
      rw [← e _ fun x y hxy => by simp [hout x y hxy]]
      refine sum_congr rfl fun p _ => ?_
      rw [hvR]; split_ifs <;> simp
    have e2 : ∀ n F, ∑ p, lam p * Y n p F = ∑ x ∈ J, ∑ y ∈ J, if x ≤ y then
        lam (x, y) * (((blockS K F x y : ℝ) - m n x y) / n) else 0 := by
      intro n F
      rw [← e _ fun x y hxy => by simp [hout x y hxy]]
      refine sum_congr rfl fun p _ => ?_
      simp only [Y]; split_ifs <;> simp
    rw [e1]
    refine h1.congr' ?_
    refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [integral_lawU]
    simp only [e2]
  have hlim := Schedules.Limit.eventually_norm_charFun_sub_le (fun n => lawU n) Y (fun n p => fun _ _ => trivial) v hk hk0
    hsub u (by positivity : 0 < ε / 4)
  rw [hV] at hlim
  -- the centring
  filter_upwards [hlim, hm2 (1 / K ^ 3) (by positivity), eventually_ge_atTop (max K 1)] with n h1 h2 hnK
  have hn1 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  set r : ℝ := (∑ x : Fin K, ∑ y, (if x ≤ y then m n x y else 0) - (n : ℝ) * ((n : ℝ) - 1) / 4) / n with hr
  have hX : ∀ F, normX n F = ∑ p, Y n p F + r := by
    intro F
    have e1 : ∑ p, Y n p F = ((numIntercalates F : ℝ) - ∑ x : Fin K, ∑ y, (if x ≤ y then m n x y else 0)) / n := by
      rw [sum_blockS hK0 F, Fintype.sum_prod_type]
      push_cast
      rw [← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun y _ => ?_
      simp only [Y]; split_ifs <;> simp
    rw [e1, hr, ← add_div, normX]
    congr 1; ring
  have hrb : |r| ≤ (16 * |C| + 1) / K := by
    have h3 : |∑ x : Fin K, ∑ y, (if x ≤ y then m n x y else 0) - ∑ x : Fin K, ∑ y, (if x ≤ y then bmain K n x y else 0)| ≤
        K * (K * ((|C| * 16 / K ^ 3 + 1 / K ^ 3) * n)) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _x : Fin K, (K : ℝ) * ((|C| * 16 / K ^ 3 + 1 / K ^ 3) * n) := by
            refine sum_le_sum fun x _ => ?_
            rw [← sum_sub_distrib]
            refine (abs_sum_le_sum_abs _ _).trans ?_
            calc _ ≤ ∑ _y : Fin K, (|C| * 16 / (K : ℝ) ^ 3 + 1 / K ^ 3) * n := by
                  refine sum_le_sum fun y _ => ?_
                  split_ifs with hxy
                  · exact h2 x y hxy
                  · rw [sub_zero, abs_zero]; positivity
              _ = _ := by simp
        _ = _ := by simp
    have h5 : K * (K * ((|C| * 16 / (K : ℝ) ^ 3 + 1 / K ^ 3) * n)) = (16 * |C| + 1) / K * n := by
      field_simp
    rw [h5, sum_bmain hK0] at h3
    rw [hr, abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
    exact h3
  have h3 : ‖(∫ F, Complex.exp (Complex.I * (u * normX n F : ℝ)) ∂(lawU n)) -
      ∫ F, Complex.exp (Complex.I * (u * ∑ p, Y n p F : ℝ)) ∂(lawU n)‖ ≤ |u| * |r| := by
    have hmeas : ∀ f : (Fin n → Perm (Fin n)) → ℝ, Measurable f := fun f _ _ => trivial
    rw [← integral_sub (Schedules.Limit.integrable_exp_I (hmeas _)) (Schedules.Limit.integrable_exp_I (hmeas _))]
    refine (norm_integral_le_of_norm_le_const (C := |u| * |r|) (Eventually.of_forall fun F => ?_)).trans (by simp)
    refine (Schedules.Limit.norm_exp_sub_exp_le _ _).trans ((min_le_right _ _).trans (le_of_eq ?_))
    rw [hX, ← abs_mul]; congr 1; ring
  rw [dist_eq_norm]
  have h4 := norm_sub_le_norm_sub_add_norm_sub (∫ F, Complex.exp (Complex.I * (u * normX n F : ℝ)) ∂(lawU n))
    (∫ F, Complex.exp (Complex.I * (u * ∑ p, Y n p F : ℝ)) ∂(lawU n)) (Complex.exp (-((u ^ 2 * (1 / 4) / 2 : ℝ) : ℂ)))
  have h5 : |u| * |r| ≤ |u| * ((16 * |C| + 1) / K) := mul_le_mul_of_nonneg_left hrb (abs_nonneg u)
  linarith

/-- Proof of `StepAssembly`. -/
theorem stepAssembly : StepAssembly := by
  intro h hTV x
  have hmeas : ∀ n, Measurable (normX n) := fun n _ _ => trivial
  have h14 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by push_cast; rfl
  have hd : TendstoInDistribution (fun n => normX n) atTop (id : ℝ → ℝ) (fun n => lawU n) (gaussianReal 0 (1 / 4)) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun n => (hmeas n).aemeasurable) aemeasurable_id fun t => ?_
    have h1 := tendsto_charFun_normX h hTV t
    have h2 := Schedules.Limit.integral_exp_gaussian (1 / 4) t
    rw [h14] at h2
    rw [← h2] at h1
    have e1 : ∀ n, charFun ((lawU n).map (normX n)) t = ∫ F, Complex.exp (Complex.I * (t * normX n F : ℝ)) ∂(lawU n) := by
      intro n
      rw [charFun_apply_real, integral_map (hmeas n).aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; congr 1; push_cast; ring
    have e2 : charFun ((gaussianReal 0 (1 / 4)).map id) t =
        ∫ x, Complex.exp (Complex.I * (t * x : ℝ)) ∂(gaussianReal 0 (1 / 4)) := by
      rw [Measure.map_id, charFun_apply_real]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; congr 1; push_cast; ring
    simp only [e1, e2]
    exact h1
  have hna := noAtoms_gaussianReal (μ := 0) (v := 1 / 4) (by norm_num)
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hd.tendsto (E := Set.Iic x) (by
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id, frontier_Iic]
    exact measure_singleton x)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 (1 / 4)) (Set.Iic x))).comp h1
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply, Measure.map_apply (hmeas n) measurableSet_Iic]
  exact lawU_real fun F => normX n F ≤ x

end Intercalates.Assembly
