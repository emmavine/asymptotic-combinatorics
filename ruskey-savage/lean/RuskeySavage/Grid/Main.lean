module

public import RuskeySavage.Grid.Doubling
public import RuskeySavage.Grid.FirstRounding

@[expose] public section

/-!
# The grid theorem

The initial mesh is `h₀ = 2^{-N}` with `N = ⌈(3B + A + 6) log₂ n⌉`, and `q = 2^{-k}` with `k ≤ N`. After
`N - k` applications of `grid_step` the mesh is `q`. The number of steps is `O(log n)`, so the product of
the factors `1 + κ` tends to one, and the product of the factors `1/3` costs `n^{1.6 (3B + A + 6)}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage Filter Topology

/-- `N = ⌈(3B + A + 6) log₂ n⌉`. -/
noncomputable def gridN (A B : ℝ) (n : ℕ) : ℕ := ⌈(3 * B + A + 6) * Real.logb 2 n⌉₊

/-- `κ = K₁ n^{-a/8}`: relative error of one step. -/
noncomputable def gridK (a K₁ : ℝ) (n : ℕ) : ℝ := K₁ * (n : ℝ) ^ (-(a / 2 / 4))

/-- `1 + η_n`: product of all the errors. -/
noncomputable def gridF (a A B K₁ : ℝ) (n : ℕ) : ℝ :=
  (1 + gridK a K₁ n) ^ gridN A B n * (1 + 8 * (n : ℝ) ^ (-(2 : ℝ)))

lemma tendsto_gridF {a A B K₁ : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 < K₁) :
    Tendsto (gridF a A B K₁) atTop (𝓝 1) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 1 + 8 * (n : ℝ) ^ (-(2 : ℝ))) atTop (𝓝 1) := by
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp hcast).const_mul 8
    simpa using this.const_add 1
  -- `κ N → 0`
  set L : ℝ := (3 * B + A + 6) / Real.log 2 with hL
  have hL0 : 0 < L := by have := Real.log_pos one_lt_two; positivity
  have hlogdiv : Tendsto (fun n : ℕ => Real.log n * (n : ℝ) ^ (-(a / 2 / 4))) atTop (𝓝 0) := by
    have h3 := (isLittleO_log_rpow_atTop (show 0 < a / 2 / 4 by positivity)).tendsto_div_nhds_zero
    refine (h3.comp hcast).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    simp only [Function.comp_apply]
    rw [Real.rpow_neg hn0, div_eq_mul_inv]
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(a / 2 / 4))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < a / 2 / 4 by positivity)).comp hcast
  have hub : Tendsto (fun n : ℕ => K₁ * (L * (Real.log n * (n : ℝ) ^ (-(a / 2 / 4))) +
      (n : ℝ) ^ (-(a / 2 / 4)))) atTop (𝓝 0) := by
    have := ((hlogdiv.const_mul L).add hpow).const_mul K₁
    simpa using this
  have hexp : Tendsto (fun n : ℕ => (1 + gridK a K₁ n) ^ gridN A B n) atTop (𝓝 1) := by
    have hE := (Real.continuous_exp.tendsto 0).comp hub
    rw [Real.exp_zero] at hE
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE ?_ ?_
    · filter_upwards with n
      refine one_le_pow₀ ?_
      have : 0 ≤ gridK a K₁ n := by unfold gridK; positivity
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hκ0 : 0 ≤ gridK a K₁ n := by unfold gridK; positivity
      have hlogb : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn1
      have hN : (gridN A B n : ℝ) ≤ L * Real.log n + 1 := by
        have h3 := (Nat.ceil_lt_add_one (show 0 ≤ (3 * B + A + 6) * Real.logb 2 n by positivity)).le
        have h4 : (3 * B + A + 6) * Real.logb 2 n = L * Real.log n := by
          rw [hL, Real.logb]; ring
        rw [h4] at h3
        unfold gridN; rw [h4]; exact h3
      simp only [Function.comp_apply]
      calc (1 + gridK a K₁ n) ^ gridN A B n ≤ Real.exp (gridK a K₁ n) ^ gridN A B n :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (gridK a K₁ n)]) _
        _ = Real.exp (gridN A B n * gridK a K₁ n) := by rw [← Real.exp_nat_mul]
        _ ≤ _ := by
            refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hN hκ0).trans_eq ?_)
            unfold gridK; ring
  have := hexp.mul h2
  rw [mul_one] at this
  exact this

/-- `3^N ≤ 3 n^{1.6 (3B+A+6)}`. -/
lemma three_pow_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) ^ gridN A B n ≤ 3 * (n : ℝ) ^ (8 / 5 * (3 * B + A + 6)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogb : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn1
  set E := (3 * B + A + 6) * Real.logb 2 n with hE
  have hE0 : 0 ≤ E := by positivity
  have h1 : (gridN A B n : ℝ) ≤ E + 1 := (Nat.ceil_lt_add_one hE0).le
  -- `3 ≤ 2^{8/5}` because `3^5 = 243 ≤ 256 = 2^8`
  have h2 : (3 : ℝ) ≤ (2 : ℝ) ^ (8 / 5 : ℝ) := by
    have h3 : ((2 : ℝ) ^ (8 / 5 : ℝ)) ^ (5 : ℕ) = 256 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hc
    have h4 : ((2 : ℝ) ^ (8 / 5 : ℝ)) ^ (5 : ℕ) < 3 ^ (5 : ℕ) :=
      pow_lt_pow_left₀ (not_le.1 hc) (by positivity) (by norm_num)
    rw [h3] at h4; norm_num at h4
  calc (3 : ℝ) ^ gridN A B n = (3 : ℝ) ^ (gridN A B n : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (3 : ℝ) ^ (E + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = 3 * (3 : ℝ) ^ E := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    _ ≤ 3 * ((2 : ℝ) ^ (8 / 5 : ℝ)) ^ E :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) h2 hE0) (by norm_num)
    _ = 3 * (n : ℝ) ^ (8 / 5 * (3 * B + A + 6)) := by
        congr 1
        have h5 : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 n := (Real.rpow_logb two_pos (by norm_num) hn0).symm
        conv_rhs => rw [h5]
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), hE]
        congr 1; ring

/-- The floor of the weights: every weight met in the steps is at least `n^{-(6B+4A+11)}`. -/
lemma floor_numeric {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {n : ℕ} (hn : 604 ≤ n)
    (hε : (n : ℝ) ^ (-A) ≤ ε) {j : ℕ} (hj : j ≤ gridN A B n) :
    (n : ℝ) ^ (-(6 * B + 4 * A + 11)) ≤ 1 / 2 * (1 / 3) ^ j * (n : ℝ) ^ (-B) * ε ^ 2 / 8 := by
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set T := (n : ℝ) ^ (8 / 5 * (3 * B + A + 6)) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hn0 _
  have h1 : 1 / (3 * T) ≤ (1 / 3 : ℝ) ^ j := by
    have h2 : (3 : ℝ) ^ j ≤ 3 * T :=
      (pow_le_pow_right₀ (by norm_num) hj).trans (three_pow_le hA hB (by omega))
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) h2
  have h3 : ((n : ℝ) ^ (-A)) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hε 2
  have h4 : 1 / 2 * (1 / (3 * T)) * (n : ℝ) ^ (-B) * ((n : ℝ) ^ (-A)) ^ 2 / 8 ≤
      1 / 2 * (1 / 3) ^ j * (n : ℝ) ^ (-B) * ε ^ 2 / 8 := by gcongr
  refine le_trans ?_ h4
  have h5 : 1 / 2 * (1 / (3 * T)) * (n : ℝ) ^ (-B) * ((n : ℝ) ^ (-A)) ^ 2 / 8 =
      (n : ℝ) ^ (-(8 / 5 * (3 * B + A + 6)) + -B + -A * 2) / 48 := by
    rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_neg hn0.le (8 / 5 * (3 * B + A + 6)), ← hT,
      Real.rpow_mul hn0.le (-A)]
    have : ((n : ℝ) ^ (-A)) ^ (2 : ℝ) = ((n : ℝ) ^ (-A)) ^ 2 := by
      exact_mod_cast Real.rpow_natCast ((n : ℝ) ^ (-A)) 2
    rw [this]; field_simp; norm_num
  rw [h5, le_div_iff₀ (by norm_num)]
  calc (n : ℝ) ^ (-(6 * B + 4 * A + 11)) * 48 ≤ (n : ℝ) ^ (-(6 * B + 4 * A + 11)) * (n : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (n : ℝ) ^ (-(6 * B + 4 * A + 11) + 1) := by rw [← Real.rpow_add hn0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- Conditions on `n`. -/
structure GridNum (a A B K₁ : ℝ) (n : ℕ) : Prop where
  large : 604 ≤ n
  half : 2 * (n : ℝ) ^ (-a) ≤ 1 / 2
  quot : 2 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2))
  mass : 8 * 2 ^ n ≤ Real.exp n * (n : ℝ) ^ (-A)
  kappa : gridK a K₁ n ≤ 1 / 3
  total : gridF a A B K₁ n ≤ 2

lemma eventually_gridNum {a A B K₁ : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 < K₁) :
    ∀ᶠ n : ℕ in atTop, GridNum a A B K₁ n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp hcast
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(a / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp hcast
  have h3 : Tendsto (gridK a K₁) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show 0 < a / 2 / 4 by positivity)).comp hcast).const_mul K₁
    rw [mul_zero] at this
    exact this
  have hb : 0 < 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  have h4 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A (1 - Real.log 2) hb).comp hcast
  filter_upwards [eventually_ge_atTop 604, h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    h2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h3.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    h4.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    (tendsto_gridF ha hA hB hK).eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with n g1 g2 g3 g4 g5 g6
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨g1, by linarith, ?_, ?_, g4, g6⟩
  · have : (n : ℝ) ^ (-a) = (n : ℝ) ^ (-(a / 2)) * (n : ℝ) ^ (-(a / 2)) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [this]
    have h5 : 0 < (n : ℝ) ^ (-(a / 2)) := Real.rpow_pos_of_pos hn0 _
    nlinarith
  · simp only [Function.comp_apply] at g5
    have e1 : Real.exp (-(1 - Real.log 2) * n) = 2 ^ n * Real.exp (-n) := by
      have : (2 : ℝ) ^ n = Real.exp (Real.log 2 * n) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
      rw [this, ← Real.exp_add]; congr 1; ring
    rw [e1] at g5
    have e2 : Real.exp (n : ℝ) * Real.exp (-n) = 1 := by rw [← Real.exp_add]; simp
    have e3 : (n : ℝ) ^ (-A) * (n : ℝ) ^ A = 1 := by
      rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero]
    have hpos : 0 ≤ Real.exp n * (n : ℝ) ^ (-A) := by positivity
    calc (8 : ℝ) * 2 ^ n = (Real.exp n * Real.exp (-n)) * ((n : ℝ) ^ (-A) * (n : ℝ) ^ A) *
          (8 * 2 ^ n) := by rw [e2, e3]; ring
      _ = Real.exp n * (n : ℝ) ^ (-A) * (8 * ((n : ℝ) ^ A * (2 ^ n * Real.exp (-n)))) := by ring
      _ ≤ Real.exp n * (n : ℝ) ^ (-A) * 1 := mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = _ := mul_one _

end Combined.Proofs

namespace Combined

open Finset SimpleGraph RuskeySavage Filter Topology Proofs

/-- **The grid theorem**: the hypothesis `StepGrid` of the main proof. -/
theorem stepGrid : StepGrid := by
  intro a A B ha _ hA hB
  set B' : ℝ := 6 * B + 4 * A + 11 with hB'
  obtain ⟨K₁, n₁, hK₁, hch⟩ := exists_choiceAt (a := a / 2) (A := A) (B := B' + 1) (C := B')
    (by positivity) hA (by positivity) (by linarith)
  refine ⟨fun n => gridF a A B K₁ n - 1, ?_, ?_⟩
  · have := (tendsto_gridF (A := A) (B := B) ha hA.le hB.le hK₁).sub_const 1
    simpa using this
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (eventually_gridNum (A := A) (B := B) ha hA.le hB.le hK₁)
  refine ⟨max n₁ n₂, ?_⟩
  intro n hn ε K hε hε1 hεlow hKpow hK4 hKle M o f Y S hM hc hf hY hac htot hlow hfloor hquot hholes hS
  obtain ⟨k, rfl⟩ := hKpow
  have hN := hn₂ n ((le_max_right _ _).trans hn)
  have hchn := hch n ((le_max_left _ _).trans hn)
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast hN.large
  have hn0 : (0 : ℝ) < n := by linarith
  set q : ℝ := 1 / ((2 ^ k : ℕ) : ℝ) with hq
  have hqval : q = 1 / 2 ^ k := by rw [hq]; push_cast; rfl
  have hq0 : 0 < q := by rw [hqval]; positivity
  have hq4 : q ≤ 1 / 4 := by
    rw [hq]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK4)
  have hD : GridData a A B ε q M o f Y S :=
    ⟨hM.1.2, hc, hf, hY, hac, htot, hlow, hfloor, hquot, hholes, hS, hε, hε1, hεlow, hq0, hq4⟩
  -- the initial mesh
  set N := gridN A B n with hNdef
  have hlogb : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by linarith)
  have hkN : k ≤ N := by
    have h1 : (k : ℝ) ≤ A * Real.logb 2 n := by
      have h2 : (2 : ℝ) ^ k ≤ (n : ℝ) ^ A := by exact_mod_cast hKle
      have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_rpow_eq_mul_logb_of_pos hn0] at h3
    have h4 : (k : ℝ) ≤ N := by
      refine h1.trans (le_trans ?_ (Nat.le_ceil _))
      exact mul_le_mul_of_nonneg_right (by linarith) hlogb
    exact_mod_cast h4
  set h₀ : ℝ := 1 / 2 ^ N with hh₀
  have hh0 : 0 < h₀ := by positivity
  have hh₀le : h₀ ≤ (n : ℝ) ^ (-(3 * B + A + 6)) := by
    have h1 : (n : ℝ) ^ (3 * B + A + 6) ≤ 2 ^ N := by
      calc (n : ℝ) ^ (3 * B + A + 6) = (2 : ℝ) ^ ((3 * B + A + 6) * Real.logb 2 n) := by
            conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) hn0]
            rw [← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (2 : ℝ) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = 2 ^ N := Real.rpow_natCast _ _
    rw [hh₀, Real.rpow_neg hn0.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  -- the caps are multiples of every mesh up to `q`
  have hcaps : ∀ j ≤ N - k, ∀ v, ∃ m : ℕ, gcap M S q v = m * (2 ^ j * h₀) := by
    intro j hj v
    have h1 : q = (2 ^ (N - k - j) : ℕ) * (2 ^ j * h₀) := by
      have h2 : N = k + (j + (N - k - j)) := by omega
      have h3 : (2 : ℝ) ^ N = 2 ^ k * (2 ^ j * 2 ^ (N - k - j)) := by
        rw [← pow_add, ← pow_add, ← h2]
      rw [hqval, hh₀, h3]; push_cast; field_simp
    have h4 : (1 : ℝ) = (2 ^ k : ℕ) * q := by rw [hqval]; push_cast; field_simp
    unfold gcap
    split_ifs
    · exact ⟨_, h1⟩
    · refine ⟨(2 ^ k + 1) * 2 ^ (N - k - j), ?_⟩
      calc 1 + q = ((2 ^ k : ℕ) + 1) * q := by rw [add_mul, one_mul, ← h4]
        _ = ((2 ^ k : ℕ) + 1) * ((2 ^ (N - k - j) : ℕ) * (2 ^ j * h₀)) := by rw [← h1]
        _ = _ := by push_cast; ring
    · refine ⟨2 ^ k * 2 ^ (N - k - j), ?_⟩
      calc (1 : ℝ) = (2 ^ k : ℕ) * q := h4
        _ = (2 ^ k : ℕ) * ((2 ^ (N - k - j) : ℕ) * (2 ^ j * h₀)) := by rw [← h1]
        _ = _ := by push_cast; ring
  set κ := gridK a K₁ n with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; unfold gridK; positivity
  set F₀ : ℝ := 1 + 8 * (n : ℝ) ^ (-(2 : ℝ)) with hF₀
  have hF₀1 : 0 < F₀ := by positivity
  have hprod : ∀ j ≤ N, (1 + κ) ^ j * F₀ ≤ gridF a A B K₁ n := fun j hj =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj) hF₀1.le
  -- the steps
  have hiter : ∀ j ≤ N - k, ∃ x W : Sym2 (V n) → ℝ, GridState ε q M f Y S (2 ^ j * h₀)
      (1 / 2 * (1 / 3) ^ j) ((1 + κ) ^ j * F₀) x W := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨x, W, st⟩ := grid_start hD hN.large hA.le hB.le hN.half hN.mass hh0 hh₀le fun v => by
        obtain ⟨m, hm⟩ := hcaps 0 (Nat.zero_le _) v
        exact ⟨m, by rw [hm]; ring⟩
      refine ⟨x, W, ?_⟩
      rw [pow_zero, pow_zero, pow_zero, one_mul, mul_one, one_mul]
      exact st
    | succ j ih =>
      intro hj
      obtain ⟨x, W, st⟩ := ih (by omega)
      have hjN : j ≤ N := by omega
      obtain ⟨x', W', st'⟩ := grid_step (B' := B') hD hN.large (by linarith) le_rfl hchn hK₁ hN.kappa
        hN.quot (by positivity) (by positivity) ((hprod j hjN).trans hN.total)
        (floor_numeric hA.le hB.le hN.large hεlow hjN) (fun v => by
          obtain ⟨m, hm⟩ := hcaps (j + 1) hj v
          exact ⟨m, by rw [hm, pow_succ]; ring⟩) st
      refine ⟨x', W', ?_⟩
      convert st' using 1
      · rw [pow_succ]; ring
      · rw [pow_succ]; ring
      · rw [pow_succ, hκ]; unfold gridK; ring
  obtain ⟨x, W, st⟩ := hiter (N - k) le_rfl
  have hmesh : (2 : ℝ) ^ (N - k) * h₀ = q := by
    have h3 : (2 : ℝ) ^ N = 2 ^ k * 2 ^ (N - k) := by rw [← pow_add]; congr 1; omega
    rw [hqval, hh₀, h3]; field_simp
  rw [hmesh] at st
  have hY0 := hY.nonneg
  have hr0 : ∀ v, 0 < wdeg Y v := fun v => by linarith [hlow v]
  have hdb : ∀ v, ε ≤ wdeg W v ∧ wdeg W v ≤ 2 := fun v => by
    rw [st.W_deg]; exact demand_bounds hD st.x_weight st.x_cap v
  refine ⟨x, W, st.x_weight, fun e he => ?_, st.x_grid, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    st.W_weight, st.W_deg, fun v => (hdb v).1, fun e he => ?_, fun u v => ?_⟩
  · exact mem_wsupp.2 fun h0 => mem_wsupp.1 he (st.x_supp e h0)
  · have := st.x_cap v; unfold gcap at this; rwa [if_pos hv] at this
  · have h1 := st.x_cap v
    unfold gcap at h1
    rwa [if_neg fun h => (hS v h).1 hv, if_pos hv] at h1
  · have h1 := st.x_cap v
    unfold gcap at h1
    rw [if_neg hv] at h1
    split_ifs at h1 <;> linarith
  · induction e using Sym2.ind with
    | h u v =>
      have h1 := st.lower u v
      have h2 := hfloor _ he
      have h3 : ε * ε ≤ wdeg W u * wdeg W v :=
        mul_le_mul (hdb u).1 (hdb v).1 hε.le (hε.le.trans (hdb u).1)
      have h4 : wdeg Y u * wdeg Y v ≤ 2 * 2 :=
        mul_le_mul (Ydeg_le hD u) (Ydeg_le hD v) (hr0 v).le (by norm_num)
      have hlo : (0 : ℝ) < 1 / 2 * (1 / 3) ^ (N - k) := by positivity
      have h5 : 1 / 2 * (1 / 3) ^ (N - k) * (n : ℝ) ^ (-B) * (ε * ε) ≤
          1 / 2 * (1 / 3) ^ (N - k) * Y s(u, v) * (wdeg W u * wdeg W v) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hlo.le) h3 (by positivity)
          (mul_nonneg hlo.le (hY0 _))
      have h6 := mul_le_mul_of_nonneg_left h4 (st.W_weight.nonneg s(u, v))
      have h7 := floor_numeric hA.le hB.le hN.large hεlow (show N - k ≤ gridN A B n from Nat.sub_le _ _)
      have h8 : 1 / 2 * (1 / 3) ^ (N - k) * (n : ℝ) ^ (-B) * ε ^ 2 =
          1 / 2 * (1 / 3) ^ (N - k) * (n : ℝ) ^ (-B) * (ε * ε) := by ring
      rw [h8] at h7
      have h9 : 0 < 1 / 2 * (1 / 3) ^ (N - k) * (n : ℝ) ^ (-B) * (ε * ε) := by positivity
      linarith
  · refine (st.upper u v).trans ?_
    have h1 := hprod (N - k) (Nat.sub_le _ _)
    have h2 : (1 : ℝ) + (gridF a A B K₁ n - 1) = gridF a A B K₁ n := by ring
    rw [h2]
    have h3 : 0 ≤ wdeg W u * wdeg W v :=
      mul_nonneg (st.W_weight.wdeg_nonneg u) (st.W_weight.wdeg_nonneg v)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (hY0 _)) h3

end Combined
