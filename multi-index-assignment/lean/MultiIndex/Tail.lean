module

public import MultiIndex.Exponent
public import MultiIndex.Step

/-!
# The last stages

From `r = ρ n` cells the size of the partial assignments is halved until it is at most
`R = ⌊n^{1/4}⌋`; a last stage finishes. The number of stages grows with `n`.
-/

@[expose] public section

open Filter Topology Finset

namespace MultiIndex

variable {k n r : ℕ}

lemma fact_ratio {j : ℕ} (hj : j ≤ n) :
    ((n - j).factorial : ℝ) / n.factorial = 1 / (n.descFactorial j : ℝ) := by
  have h := Nat.factorial_mul_descFactorial hj
  have h' : (n.factorial : ℝ) = (n - j).factorial * n.descFactorial j := by exact_mod_cast h.symm
  have h1 : ((n - j).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (n.descFactorial j : ℝ) ≠ 0 := by
    have : 0 < n.descFactorial j := Nat.descFactorial_pos.2 hj
    positivity
  rw [h']; field_simp

/-- Crude bound of the spread. -/
lemma spread_le {ρ : ℝ} {j : ℕ} (hk : 3 ≤ k) (hρ : 0 < ρ) (hkρ : (k - 1) * ρ ≤ 1 / 2) (hn : 1 ≤ n)
    (hj : (j:ℝ) ≤ ρ * n) :
    (((n - j).factorial : ℝ) / n.factorial) ^ (k - 1) ≤ (2 / (n:ℝ) ^ (k - 1)) ^ j := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hρ1 : ρ ≤ 1 / 4 := by nlinarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hjn : j ≤ n := by
    have : (j:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have h1 : ((1 - ρ) * n) ^ j ≤ (n.descFactorial j : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial n j
    have h' : ((n + 1 - j : ℕ) : ℝ) ^ j ≤ (n.descFactorial j : ℝ) := by exact_mod_cast h
    refine le_trans (pow_le_pow_left₀ (mul_nonneg (by linarith) hn0.le) ?_ j) h'
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have h2 : 1 / 2 ≤ (1 - ρ) ^ (k - 1) := by
    have h := one_add_mul_le_pow (a := -ρ) (by linarith) (k - 1)
    rw [Nat.cast_sub (by omega)] at h
    rw [show 1 + -ρ = 1 - ρ by ring] at h
    push_cast at h
    linarith
  have hpos : 0 < ((1 - ρ) * n) ^ j := pow_pos (mul_pos (by linarith) hn0) j
  rw [fact_ratio hjn]
  calc (1 / (n.descFactorial j : ℝ)) ^ (k - 1) ≤ (1 / ((1 - ρ) * n) ^ j) ^ (k - 1) :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hpos h1) _
    _ = (1 / ((1 - ρ) ^ (k - 1) * (n:ℝ) ^ (k - 1))) ^ j := by
        rw [← mul_pow, one_div_pow, one_div_pow, ← pow_mul, ← pow_mul, mul_comm j]
    _ ≤ (2 / (n:ℝ) ^ (k - 1)) ^ j := by
        have hp : 0 < (n:ℝ) ^ (k - 1) := by positivity
        have h3 : 0 < (1 - ρ) ^ (k - 1) := by linarith
        refine pow_le_pow_left₀ (by positivity) ?_ j
        rw [div_le_div_iff₀ (by positivity) hp]
        nlinarith

/-- Crude bound of the ratio of volumes. -/
lemma volume_le {j : ℕ} (hj : j ≤ r) :
    (r.factorial : ℝ) ^ 2 * (2 * r - 2 * j).factorial /
      (((r - j).factorial : ℝ) ^ 2 * (2 * r - j).factorial) ≤ (r:ℝ) ^ j := by
  have h1 := Nat.factorial_mul_descFactorial hj
  have h2 := Nat.factorial_mul_descFactorial (show j ≤ 2 * r - j by omega)
  rw [show 2 * r - j - j = 2 * r - 2 * j by omega] at h2
  have h3 : r.descFactorial j ≤ (2 * r - j).descFactorial j :=
    Nat.descFactorial_le j (by omega)
  have h4 := Nat.descFactorial_le_pow r j
  have p1 : (r.factorial : ℝ) = (r - j).factorial * r.descFactorial j := by exact_mod_cast h1.symm
  have p2 : ((2 * r - j).factorial : ℝ) = (2 * r - 2 * j).factorial * (2 * r - j).descFactorial j := by
    exact_mod_cast h2.symm
  have p3 : (r.descFactorial j : ℝ) ≤ (2 * r - j).descFactorial j := by exact_mod_cast h3
  have p4 : (r.descFactorial j : ℝ) ≤ (r:ℝ) ^ j := by exact_mod_cast h4
  have p5 : (0:ℝ) < (r.descFactorial j : ℝ) := by exact_mod_cast Nat.descFactorial_pos.2 hj
  have p6 : (0:ℝ) < ((2 * r - j).descFactorial j : ℝ) := p5.trans_le p3
  rw [div_le_iff₀ (by positivity), p1, p2]
  have f1 : (0:ℝ) < ((r - j).factorial : ℝ) := by positivity
  have f2 : (0:ℝ) < ((2 * r - 2 * j).factorial : ℝ) := by positivity
  have key : (r.descFactorial j : ℝ) * r.descFactorial j
      ≤ (r:ℝ) ^ j * (2 * r - j).descFactorial j := mul_le_mul p4 p3 p5.le (by positivity)
  calc (((r - j).factorial : ℝ) * r.descFactorial j) ^ 2 * (2 * r - 2 * j).factorial
      = (((r - j).factorial : ℝ) ^ 2 * (2 * r - 2 * j).factorial) *
        ((r.descFactorial j : ℝ) * r.descFactorial j) := by ring
    _ ≤ (((r - j).factorial : ℝ) ^ 2 * (2 * r - 2 * j).factorial) *
        ((r:ℝ) ^ j * (2 * r - j).descFactorial j) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- Crude bound of a term, with `b = β / n^{k-1}`. -/
lemma term_crude {ρ β : ℝ} {j : ℕ} (hk : 3 ≤ k) (hρ : 0 < ρ) (hkρ : (k - 1) * ρ ≤ 1 / 2)
    (hn : 1 ≤ n) (hr : (r:ℝ) ≤ ρ * n) (hj : j ≤ r) (hβ : 0 < β) :
    term k n r (β / (n:ℝ) ^ (k - 1)) j ≤ (r.choose j : ℝ) * (2 * r / β) ^ j := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hjr : (j:ℝ) ≤ r := by exact_mod_cast hj
  have h1 := spread_le hk hρ hkρ hn (hjr.trans hr)
  have h2 := volume_le hj
  unfold term
  calc (r.choose j : ℝ) * (((n - j).factorial : ℝ) / n.factorial) ^ (k - 1) *
        ((β / (n:ℝ) ^ (k - 1)) ^ j)⁻¹ * _
      ≤ (r.choose j : ℝ) * (2 / (n:ℝ) ^ (k - 1)) ^ j *
        ((β / (n:ℝ) ^ (k - 1)) ^ j)⁻¹ * (r:ℝ) ^ j := by gcongr
    _ = (r.choose j : ℝ) * (2 * r / β) ^ j := by
        rw [mul_assoc, mul_assoc, ← inv_pow, ← mul_pow, ← mul_pow]
        congr 2
        field_simp

lemma sum_half (m r : ℕ) : ∑ j ∈ Ioc m r, (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ m := by
  rcases le_total r m with h | h
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  · have : ∑ j ∈ Ioc m r, (1 / 2 : ℝ) ^ j = (1 / 2) ^ m - (1 / 2) ^ r := by
      induction r, h using Nat.le_induction with
      | base => simp
      | succ r hr ih => rw [sum_Ioc_succ_top hr, ih]; ring
    rw [this]
    have : (0:ℝ) < (1 / 2) ^ r := by positivity
    linarith

/-- Halving stage. -/
lemma S_half {ρ : ℝ} (hk : 3 ≤ k) (hρ : 0 < ρ) (hkρ : (k - 1) * ρ ≤ 1 / 2)
    (hn : 1 ≤ n) (hr : (r:ℝ) ≤ ρ * n) (hr1 : 1 ≤ r) :
    Sfrag k n r (r / 2) (16 * r / (n:ℝ) ^ (k - 1)) ≤ (1 / 2) ^ (r / 2) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr1
  refine (sum_le_sum fun j hj => ?_).trans (sum_half (r / 2) r)
  rw [mem_Ioc] at hj
  refine (term_crude hk hρ hkρ hn hr hj.2 (by positivity)).trans ?_
  have h1 : (r.choose j : ℝ) ≤ 4 ^ j := by
    have h2 : r.choose j ≤ 2 ^ r := Nat.choose_le_two_pow r j
    have h3 : 2 ^ r ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_mul] at h3
    exact_mod_cast h2.trans h3
  have h2 : 2 * (r:ℝ) / (16 * r) = 1 / 8 := by field_simp; norm_num
  rw [h2]
  calc (r.choose j : ℝ) * (1 / 8) ^ j ≤ 4 ^ j * (1 / 8) ^ j := by gcongr
    _ = (1 / 2) ^ j := by rw [← mul_pow]; norm_num

/-- Last stage. -/
lemma S_last {ρ : ℝ} (hk : 3 ≤ k) (hρ : 0 < ρ) (hkρ : (k - 1) * ρ ≤ 1 / 2)
    (hn : 1 ≤ n) (hr : (r:ℝ) ≤ ρ * n) (hr2 : 2 ≤ r) :
    Sfrag k n r 0 (2 * r ^ 3 / (n:ℝ) ^ (k - 1)) ≤ 2 / r := by
  have hr0 : (2:ℝ) ≤ r := by exact_mod_cast hr2
  have hr1 : (0:ℝ) < r := by linarith
  have h : ∀ j ∈ Ioc 0 r, term k n r (2 * r ^ 3 / (n:ℝ) ^ (k - 1)) j ≤ 2 / r * (1 / 2) ^ j := by
    intro j hj
    rw [mem_Ioc] at hj
    refine (term_crude hk hρ hkρ hn hr hj.2 (by positivity)).trans ?_
    have h1 : (r.choose j : ℝ) ≤ (r:ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow r j
    have h2 : 2 * (r:ℝ) / (2 * r ^ 3) = 1 / r ^ 2 := by field_simp
    rw [h2]
    calc (r.choose j : ℝ) * (1 / (r:ℝ) ^ 2) ^ j ≤ (r:ℝ) ^ j * (1 / (r:ℝ) ^ 2) ^ j := by gcongr
      _ = (1 / (r:ℝ)) ^ j := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ 2 / r * (1 / 2) ^ j := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ', pow_succ' (1 / 2 : ℝ)]
        have : (1 / (r:ℝ)) ^ i ≤ (1 / 2) ^ i :=
          pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le two_pos hr0) i
        calc 1 / (r:ℝ) * (1 / r) ^ i ≤ 1 / r * (1 / 2) ^ i := by gcongr
          _ = 2 / r * (1 / 2 * (1 / 2) ^ i) := by ring
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  have := sum_half 0 r
  rw [pow_zero] at this
  exact mul_le_of_le_one_right (by positivity) this

/-- Empty partial assignments cost nothing. -/
lemma Good.zero {γ v : ℝ} (hγ : 0 < γ) : Good k n 0 γ v 0 := by
  intro G T hT hr hG
  have hG0 : (0:ℝ) < #G := lt_of_lt_of_le (by positivity) hG
  obtain ⟨σ, hσ⟩ := card_pos.1 (show 0 < #G by exact_mod_cast hG0)
  have : {w : Cell k n → ℝ | ∀ σ ∈ G, v ^ 2 < ∑ e ∈ T σ, w e} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨σ, hσ, ?_⟩
    rw [card_eq_zero.1 (Nat.le_zero.1 (hr σ hσ)), sum_empty, not_lt]
    positivity
  rw [this]; simp

lemma Good.size {r' : ℕ} {γ v δ : ℝ} (h : Good k n r γ v δ) (hr : r' ≤ r) : Good k n r' γ v δ :=
  fun G T h1 h2 h3 => h G T h1 (fun σ hσ => (h2 σ hσ).trans hr) h3

/-- `⌊n^{1/4}⌋`. -/
def rt (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n)

lemma rt_pow_le (n : ℕ) : rt n ^ 4 ≤ n := by
  have h1 := Nat.sqrt_le' (Nat.sqrt n)
  have h2 := Nat.sqrt_le' n
  calc rt n ^ 4 = (rt n ^ 2) ^ 2 := by ring
    _ ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ n := h2

lemma lt_rt_pow (n : ℕ) : n + 1 ≤ (rt n + 1) ^ 4 := by
  have h1 : Nat.sqrt n + 1 ≤ (rt n + 1) ^ 2 := Nat.lt_succ_sqrt' (Nat.sqrt n)
  have h2 : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  calc n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := h2
    _ ≤ ((rt n + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = (rt n + 1) ^ 4 := by ring

lemma tendsto_rt : Tendsto rt atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop ((m ^ 2) ^ 2)] with n hn
  exact Nat.le_sqrt'.2 (Nat.le_sqrt'.2 hn)

/-- The halving stages, by induction on their number. -/
lemma halving {ρ γ₁ η δ₀ v₀ : ℝ} {R : ℕ} (hk : 3 ≤ k) (hρ : 0 < ρ) (hkρ : (k - 1) * ρ ≤ 1 / 2)
    (hn : 1 ≤ n) (hR : 1 ≤ R) (hγ₁ : 0 < γ₁) (hη : 0 < η) (hη1 : η < 1) (hv₀ : 0 < v₀)
    (hbase : Good k n R γ₁ v₀ δ₀)
    (hS : Real.exp 32 / γ₁ * (1 / 2) ^ (R / 2) ≤ η ^ 4 / 4) :
    ∀ (s r : ℕ) (γ : ℝ), (r:ℝ) ≤ ρ * n → r ≤ 2 ^ s * R → γ₁ ≤ γ * (1 - η) ^ s →
      Good k n r γ (v₀ + 14 * √r * √(1 / (n:ℝ) ^ (k - 1))) (δ₀ + s * η) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hρ1 : ρ ≤ 1 / 4 := by nlinarith
  set t : ℝ := √(1 / (n:ℝ) ^ (k - 1)) with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have small : ∀ (s r : ℕ) (γ : ℝ), r ≤ R → γ₁ ≤ γ * (1 - η) ^ s →
      Good k n r γ (v₀ + 14 * √r * t) (δ₀ + s * η) := by
    intro s r γ hr hγ
    have h1 : (1 - η) ^ s ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h0 : 0 < (1 - η) ^ s := pow_pos (by linarith) s
    have hγ0 : 0 < γ := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) h0.le
      linarith
    exact (hbase.size hr).mono (hγ.trans (mul_le_of_le_one_right hγ0.le h1)) hv₀.le
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  intro s
  induction s with
  | zero => intro r γ _ hr hγ; exact small 0 r γ (by simpa using hr) hγ
  | succ s ih =>
    intro r γ hrn hr hγ
    by_cases hrR : r ≤ R
    · exact small (s + 1) r γ hrR hγ
    rw [not_le] at hrR
    have hr1 : 1 ≤ r := by omega
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr1
    have hrn' : r ≤ n := by
      have : (r:ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have h0 : 0 < (1 - η) ^ (s + 1) := pow_pos (by linarith) _
    have h1 : (1 - η) ^ (s + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hγ0 : 0 < γ := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) h0.le
      linarith
    have hγ1 : γ₁ ≤ γ := hγ.trans (mul_le_of_le_one_right hγ0.le h1)
    have hhalf : ((r / 2 : ℕ) : ℝ) ≤ r / 2 := Nat.cast_div_le
    have hprev := ih (r / 2) (γ * (1 - η)) (by linarith) (by
      rw [pow_succ, mul_assoc, mul_left_comm] at hr; omega) (by rw [mul_assoc, ← pow_succ']; exact hγ)
    have hb : 0 < 16 * (r:ℝ) / (n:ℝ) ^ (k - 1) := by positivity
    have hb16 : 16 * (r:ℝ) / (n:ℝ) ^ (k - 1) ≤ 16 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : (n:ℝ) ≤ (n:ℝ) ^ (k - 1) :=
        le_self_pow₀ (by exact_mod_cast hn) (by omega)
      have h3 : (r:ℝ) ≤ n := by exact_mod_cast hrn'
      linarith
    have key := fragStep k n r (r / 2) (16 * r / (n:ℝ) ^ (k - 1)) γ η
      (v₀ + 14 * √((r / 2 : ℕ) : ℝ) * t) (δ₀ + s * η) (by omega) hrn' hb hγ0 hη hη1 (by positivity)
      ?_ hprev
    · refine key.mono le_rfl (by positivity) ?_ (le_of_eq (by push_cast; ring))
      have e1 : √(16 * (r:ℝ) / (n:ℝ) ^ (k - 1)) = 4 * √r * t := by
        rw [ht, ← mul_one_div, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have e2 : √((r / 2 : ℕ) : ℝ) ≤ 5 / 7 * √r := by
        rw [← Real.sqrt_sq (show (0:ℝ) ≤ 5 / 7 by norm_num), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [e1]
      have h2 := mul_le_mul_of_nonneg_right e2 ht0.le
      have h3 : 14 * √((r / 2 : ℕ) : ℝ) * t ≤ 10 * √r * t := by linarith
      linarith
    · have h2 := S_half hk hρ hkρ hn hrn hr1
      have h3 : ((1:ℝ) / 2) ^ (r / 2) ≤ (1 / 2) ^ (R / 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right hrR.le)
      refine le_trans (mul_le_mul ?_ (h2.trans h3) (Sfrag_nonneg hb.le) (by positivity)) hS
      refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) hγ₁ hγ1

theorem tailStep : TailStep := by
  intro k ρ hk hρ hkρ γ hγ ε₀ hε₀ v hv
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hρ1 : ρ ≤ 1 / 4 := by nlinarith
  set ε : ℝ := min ε₀ 1 with hε
  have hε0 : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ
  set γ₁ : ℝ := γ / 2 with hγ₁
  have hγ₁0 : 0 < γ₁ := by rw [hγ₁]; linarith
  -- limits along `R = rt n`
  have L1 : Tendsto (fun R : ℕ => Real.exp 4 / γ₁ * (2 / (R:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).const_mul (Real.exp 4 / γ₁)
  have L2 : Tendsto (fun R : ℕ => 3 * √(1 / (R:ℝ)) + 14 * √ρ) atTop (𝓝 (3 * √0 + 14 * √ρ)) :=
    (((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))).const_mul 3).add_const _
  have L3 := tendsto_poly_exp 16 (Real.log 2 / 2) (a := Real.log 2 / 2)
    (by have := Real.log_pos one_lt_two; linarith)
  have E1 := tendsto_rt.eventually (L1.eventually_le_const (show 0 < (ε / 2) ^ 4 / 4 by positivity))
  have E2 := tendsto_rt.eventually (L2.eventually_lt_const (show 3 * √0 + 14 * √ρ < v by
    rw [Real.sqrt_zero]; linarith))
  have E3 := tendsto_rt.eventually (L3.eventually_le_const
    (show 0 < ε ^ 4 / 64 / (Real.exp 32 / γ₁) by positivity))
  have E4 := tendsto_rt.eventually (eventually_ge_atTop 2)
  have E5 := tendsto_rt.eventually (eventually_ge_atTop ⌈1 / ρ⌉₊)
  filter_upwards [E1, E2, E3, E4, E5, eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 hn
  set R := rt n with hR
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hR2 : (2:ℝ) ≤ R := by exact_mod_cast h4
  have hR0 : (0:ℝ) < R := by linarith
  have hR4 : (R:ℝ) ^ 4 ≤ n := by exact_mod_cast rt_pow_le n
  have hRρ : 1 ≤ ρ * R := by
    have : 1 / ρ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast h5)
    rw [div_le_iff₀ hρ] at this; linarith
  have hRn : (R:ℝ) ≤ ρ * n := by
    calc (R:ℝ) = R * 1 := (mul_one _).symm
      _ ≤ R * (ρ * R) := mul_le_mul_of_nonneg_left hRρ hR0.le
      _ = ρ * R ^ 2 := by ring
      _ ≤ ρ * R ^ 4 := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (by norm_num)) hρ.le
      _ ≤ ρ * n := mul_le_mul_of_nonneg_left hR4 hρ.le
  have hRn' : R ≤ n := by
    have : (R:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hp : 0 < (n:ℝ) ^ (k - 1) := by positivity
  have hnp : (n:ℝ) ≤ (n:ℝ) ^ (k - 1) := le_self_pow₀ (by exact_mod_cast hn) (by omega)
  set t : ℝ := √(1 / (n:ℝ) ^ (k - 1)) with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  -- the last stage
  have hb0 : 0 < 2 * (R:ℝ) ^ 3 / (n:ℝ) ^ (k - 1) := by positivity
  have hb2 : 2 * (R:ℝ) ^ 3 / (n:ℝ) ^ (k - 1) ≤ 2 := by
    rw [div_le_iff₀ hp]
    have : (R:ℝ) ^ 3 ≤ (R:ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hbase : Good k n R γ₁ (√(2 * (R:ℝ) ^ 3 / (n:ℝ) ^ (k - 1)) + t) (0 + ε / 2) := by
    refine fragStep k n R 0 _ γ₁ (ε / 2) t 0 (by omega) hRn' hb0 hγ₁0 (by linarith) (by linarith)
      ht0 ?_ (Good.zero (mul_pos hγ₁0 (by linarith)))
    refine le_trans (mul_le_mul ?_ (S_last hk hρ hkρ hn hRn h4) (Sfrag_nonneg hb0.le)
      (by positivity)) h1
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hγ₁0.le
  -- the halving stages
  set η : ℝ := ε / (2 * (n + 1)) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hnη : n * η ≤ ε / 2 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hη1 : η ≤ 1 / 2 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hS : Real.exp 32 / γ₁ * (1 / 2) ^ (R / 2) ≤ η ^ 4 / 4 := by
    have hE0 : 0 < Real.exp 32 / γ₁ := by positivity
    have a1 : ((1:ℝ) / 2) ^ (R / 2) ≤ Real.exp (Real.log 2 / 2 - Real.log 2 / 2 * R) := by
      rw [← Real.exp_log (show (0:ℝ) < (1 / 2) ^ (R / 2) by positivity), Real.log_pow, one_div,
        Real.log_inv]
      refine Real.exp_le_exp.2 ?_
      have : (R:ℝ) ≤ 2 * (R / 2 : ℕ) + 1 := by exact_mod_cast (show R ≤ 2 * (R / 2) + 1 by omega)
      have := mul_le_mul_of_nonneg_left this (Real.log_pos one_lt_two).le
      linarith
    have a2 : ((n:ℝ) + 1) ^ 4 ≤ Real.exp (16 * Real.log (R + 1)) := by
      have : (n:ℝ) + 1 ≤ ((R:ℝ) + 1) ^ 4 := by exact_mod_cast lt_rt_pow n
      calc ((n:ℝ) + 1) ^ 4 ≤ (((R:ℝ) + 1) ^ 4) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = Real.exp (16 * Real.log (R + 1)) := by
          rw [show (16:ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
            Real.exp_log (by positivity)]; ring
    have a3 : ((1:ℝ) / 2) ^ (R / 2) * ((n:ℝ) + 1) ^ 4 ≤ ε ^ 4 / 64 / (Real.exp 32 / γ₁) := by
      refine (mul_le_mul a1 a2 (by positivity) (Real.exp_pos _).le).trans (le_trans (le_of_eq ?_) h3)
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [le_div_iff₀ hE0] at a3
    have e : η ^ 4 / 4 = ε ^ 4 / 64 / ((n:ℝ) + 1) ^ 4 := by rw [hη]; field_simp; norm_num
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hfl : ((⌊ρ * n⌋₊ : ℕ) : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
  have hfn : ⌊ρ * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hfin := halving hk hρ hkρ hn (by omega) hγ₁0 hη0 (by linarith) (by positivity) hbase hS
    n ⌊ρ * n⌋₊ γ hfl (hfn.trans ((Nat.lt_two_pow_self).le.trans
      (Nat.le_mul_of_pos_right _ (by omega)))) (by
      have h6 := one_add_mul_le_pow (a := -η) (by linarith) n
      rw [show 1 + -η = 1 - η by ring] at h6
      rw [hγ₁, div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      linarith)
  -- the total
  refine hfin.mono le_rfl (by positivity) ?_ (by linarith [min_le_left ε₀ 1])
  have hsc : 1 / (n:ℝ) ^ (k - 1) = 1 / n * (1 / (n:ℝ) ^ (k - 2)) := by
    rw [show k - 1 = k - 2 + 1 by omega, pow_succ]; field_simp
  have hts : t = √(1 / (n:ℝ)) * scale k n := by
    rw [ht, hsc, Real.sqrt_mul (by positivity)]; rfl
  have hsc0 : 0 < scale k n := scale_pos hn
  have c1 : √(2 * (R:ℝ) ^ 3 / (n:ℝ) ^ (k - 1)) ≤ 2 * √(1 / (R:ℝ)) * scale k n := by
    have : 2 * (R:ℝ) ^ 3 / (n:ℝ) ^ (k - 1) ≤ 2 ^ 2 * (1 / (R:ℝ)) * (1 / (n:ℝ) ^ (k - 2)) := by
      rw [← mul_one_div, hsc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ hn0 hR0]
      nlinarith
    refine (Real.sqrt_le_sqrt this).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    rfl
  have c2 : t ≤ √(1 / (R:ℝ)) * scale k n := by
    rw [hts]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hsc0.le
    exact one_div_le_one_div_of_le hR0 (by exact_mod_cast hRn')
  have c3 : √((⌊ρ * n⌋₊ : ℕ) : ℝ) * t ≤ √ρ * scale k n := by
    rw [hts, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hsc0.le
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_one_div, div_le_iff₀ hn0]; exact hfl
  have c4 := mul_le_mul_of_nonneg_right h2.le hsc0.le
  linarith

end MultiIndex
