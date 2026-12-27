module

public import CircularSchedules.Degrees.Transfer

/-!
# Theorem A(i), all rounds have `(1 + o(1)) c √N` compatible rounds
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CircularSchedules.Degrees
open Finset Equiv Sequential Schedules Kernel Filter Real
open scoped Classical Topology

noncomputable section

variable {n : ℕ}

lemma prob_mono_and {N : ℕ} {P Q : (Fin (N - 1) → Perm (Fin N)) → Prop} (h : ∀ F, P F → Q F) : prob N P ≤ prob N Q := by
  unfold prob
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun F hF => ?_)) (Nat.cast_nonneg _)
  rw [mem_filter] at hF ⊢
  exact ⟨hF.1, h F hF.2⟩

/-- Number of blocks. -/
def LL (n : ℕ) : ℕ := ⌈2 * log ((2 * n : ℕ) : ℝ) ^ 2⌉₊

/-- Size of a block. -/
def ww (n : ℕ) : ℕ := (2 * n - 1) / LL n

/-- Round number `k` (any round if `k` is out of range). -/
def rd (F : Fin (2 * n - 1) → Perm (Fin (2 * n))) (k : ℕ) : Perm (Fin (2 * n)) := if h : k < 2 * n - 1 then F ⟨k, h⟩ else 1

/-- `1` if the rounds `a` and `b` form one cycle. -/
def ind (F : Fin (2 * n - 1) → Perm (Fin (2 * n))) (a b : ℕ) : ℕ := if con (rd F a) (rd F b) then 1 else 0

lemma c_bounds : 1 ≤ c ∧ 0 < c := by
  have h1 : (1:ℝ) ≤ √(π / 2) := by
    rw [one_le_sqrt]; linarith [two_le_pi]
  have h2 : (1:ℝ) ≤ exp (1 / 2) := one_le_exp (by norm_num)
  have : 1 ≤ c := by
    unfold c
    nlinarith
  exact ⟨this, by linarith⟩

lemma tN : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)

/-- `C (log N)^6 ≤ δ √N` for large `n`. -/
lemma log_small (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * log ((2 * n : ℕ) : ℝ) ^ 6 ≤ δ * √((2 * n : ℕ) : ℝ) := by
  have h : ∀ᶠ x : ℝ in atTop, C * log x ^ 6 ≤ δ * √x := by
    have := (isLittleO_pow_log_id_atTop (n := 12)).bound (show (0:ℝ) < (δ / (C + 1)) ^ 2 by positivity)
    filter_upwards [this, eventually_ge_atTop 0] with x hx x0
    rw [norm_of_nonneg (show 0 ≤ log x ^ 12 by positivity), id, norm_of_nonneg x0] at hx
    have h1 : (log x ^ 6) ^ 2 ≤ (δ / (C + 1) * √x) ^ 2 := by
      rw [mul_pow, sq_sqrt x0, ← pow_mul]; exact hx
    have h2 := (sq_le_sq₀ (by positivity) (by positivity)).1 h1
    have h3 : (C + 1) * log x ^ 6 ≤ δ * √x := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C + 1 by linarith)
      refine this.trans (le_of_eq ?_)
      have : C + 1 ≠ 0 := by positivity
      field_simp
    have : 0 ≤ log x ^ 6 := by positivity
    linarith
  exact tN.eventually h

/-- The events: a group of at most `w` rounds against a disjoint block. -/
def Bad1 (ε : ℝ) (n gs gl js : ℕ) (F : Fin (2 * n - 1) → Perm (Fin (2 * n))) : Prop :=
  ∃ g < gl, ε * (ww n * p0 n) < |((∑ k ∈ range (ww n), ind F (gs + g) (js + k) : ℕ) : ℝ) - ww n * p0 n|

/-- The events inside one block, after (`rev = false`) or before (`rev = true`). -/
def Bad2 (n j : ℕ) (rev : Bool) (F : Fin (2 * n - 1) → Perm (Fin (2 * n))) : Prop :=
  ∃ g < ww n, 3 * (ww n * p0 n) ≤ ((∑ k ∈ range (ww n), if g < k then
    ind F (j * ww n + if rev then ww n - 1 - g else g) (j * ww n + if rev then ww n - 1 - k else k) else 0 : ℕ) : ℝ)

/-- Sizes, for `n` large. -/
structure Big (ε : ℝ) (n : ℕ) : Prop where
  n1 : 500000 ≤ n
  logN : 4 ≤ log ((2 * n : ℕ) : ℝ)
  L2 : 2 * log ((2 * n : ℕ) : ℝ) ^ 2 ≤ LL n
  L3 : (LL n : ℝ) ≤ 3 * log ((2 * n : ℕ) : ℝ) ^ 2
  Lw : LL n ≤ ww n
  wlo : ((2 * n : ℕ) : ℝ) ≤ 6 * log ((2 * n : ℕ) : ℝ) ^ 2 * ww n
  wT : 2 * ww n + blockSize (2 * n) ≤ 2 * n - 1
  p1 : 2 * p0 n ≤ 1
  muw : log (2 * ww n) ≤ ε ^ 2 * (ww n * p0 n) / 32

lemma p0_pos (hn : 1 ≤ n) : 0 < p0 n := by
  unfold p0
  have : (0:ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  exact div_pos c_bounds.2 (sqrt_pos.2 this)

lemma p0_ge (hn : 1 ≤ n) : 1 / √((2 * n : ℕ) : ℝ) ≤ p0 n := by
  unfold p0
  exact div_le_div_of_nonneg_right c_bounds.1 (sqrt_nonneg _)

lemma eventually_big (ε : ℝ) (ε0 : 0 < ε) : ∀ᶠ n : ℕ in atTop, Big ε n := by
  have tL : Tendsto (fun n : ℕ => log ((2 * n : ℕ) : ℝ)) atTop atTop := tendsto_log_atTop.comp tN
  have tp : Tendsto p0 atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tN)
  filter_upwards [eventually_ge_atTop 500000, tL.eventually_ge_atTop 4, log_small 36 1 (by norm_num) one_pos,
    log_small (6 * 32) (ε ^ 2) (by norm_num) (by positivity), tp.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))]
    with n hn hL h36 hmu hp
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  set l := log N with hl
  have N0 : 0 < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n)
  have N6 : (1000000:ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1000000 ≤ 2 * n)
  have l2 : 16 ≤ l ^ 2 := by nlinarith
  have L2 : 2 * l ^ 2 ≤ LL n := by unfold LL; rw [← hN, ← hl]; exact Nat.le_ceil _
  have L3 : (LL n : ℝ) ≤ 3 * l ^ 2 := by
    have : (LL n : ℝ) < 2 * l ^ 2 + 1 := by
      unfold LL; rw [← hN, ← hl]; exact Nat.ceil_lt_add_one (by positivity)
    linarith
  have L0 : 0 < LL n := by
    have : (0:ℝ) < LL n := lt_of_lt_of_le (by linarith) L2
    exact_mod_cast this
  have s1 : 1 ≤ √N := by rw [one_le_sqrt]; linarith
  have sN : √N * √N = N := mul_self_sqrt N0.le
  have l6 : 36 * l ^ 4 ≤ N := by
    have h1 : l ^ 4 ≤ l ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : √N ≤ N := by nlinarith
    linarith
  -- size of a block
  have dm : LL n * ww n + (2 * n - 1) % LL n = 2 * n - 1 := Nat.div_add_mod _ _
  have rL : (2 * n - 1) % LL n < LL n := Nat.mod_lt _ L0
  have DN : ((2 * n - 1 : ℕ) : ℝ) = N - 1 := by rw [hN, Nat.cast_sub (by omega), Nat.cast_one]
  have wle : (LL n : ℝ) * ww n ≤ N - 1 := by
    rw [← DN]; exact_mod_cast (le_trans (Nat.le_add_right _ _) dm.le)
  have wge : N - 1 ≤ (LL n : ℝ) * ww n + LL n := by
    rw [← DN]; exact_mod_cast (by omega : 2 * n - 1 ≤ LL n * ww n + LL n)
  have wlo : N ≤ 6 * l ^ 2 * ww n := by
    have h1 : (LL n : ℝ) * ww n ≤ 3 * l ^ 2 * ww n := mul_le_mul_of_nonneg_right L3 (Nat.cast_nonneg _)
    have h2 : 6 * l ^ 2 ≤ N := by
      have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    nlinarith
  have Lw : LL n ≤ ww n := by
    have : (LL n : ℝ) ≤ ww n := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 6 * l ^ 2 by positivity)
      calc 6 * l ^ 2 * (LL n : ℝ) ≤ 6 * l ^ 2 * (3 * l ^ 2) := mul_le_mul_of_nonneg_left L3 (by positivity)
        _ = 18 * l ^ 4 := by ring
        _ ≤ N := by have : (0:ℝ) ≤ l ^ 4 := by positivity
                    linarith
        _ ≤ _ := wlo
    exact_mod_cast this
  have w4 : 4 * ww n ≤ 2 * n - 1 := by
    have h1 : 4 ≤ LL n := by
      have : (4:ℝ) ≤ LL n := le_trans (by linarith) L2
      exact_mod_cast this
    exact (Nat.mul_le_mul_right _ h1).trans (le_trans (Nat.le_add_right _ _) dm.le)
  have bs : blockSize (2 * n) ≤ ww n * 2 := by
    have h1 : (blockSize (2 * n) : ℝ) ≤ N ^ ((1:ℝ) / 200) := by
      unfold blockSize; rw [← hN]; exact Nat.floor_le (rpow_nonneg N0.le _)
    have h2 : N ^ ((1:ℝ) / 200) ≤ √N := by
      rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : √N ≤ ww n := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 6 * l ^ 2 by positivity)
      refine le_trans ?_ wlo
      have h4 : 6 * l ^ 2 ≤ √N := by
        have h5 : (6 * l ^ 2) ^ 2 ≤ √N ^ 2 := by
          rw [sq_sqrt N0.le]; nlinarith [l6]
        exact (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).1 h5
      calc 6 * l ^ 2 * √N ≤ √N * √N := mul_le_mul_of_nonneg_right h4 (sqrt_nonneg _)
        _ = N := sN
    have : (blockSize (2 * n) : ℝ) ≤ ((ww n * 2 : ℕ) : ℝ) := by
      push_cast
      have : (0:ℝ) ≤ ww n := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have muw : log (2 * ww n) ≤ ε ^ 2 * (ww n * p0 n) / 32 := by
    have w0 : (0:ℝ) < ww n := by exact_mod_cast lt_of_lt_of_le L0 Lw
    have h1 : log (2 * (ww n : ℝ)) ≤ l := by
      refine log_le_log (by positivity) ?_
      have : ((2 * ww n : ℕ) : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 2 * ww n ≤ 2 * n)
      simpa using this
    refine h1.trans ?_
    have h2 : √N ≤ 6 * l ^ 2 * (ww n * p0 n) := by
      have h3 := mul_le_mul wlo (p0_ge (by omega : 1 ≤ n)) (by positivity) (by positivity)
      rw [← hN] at h3
      have e : N * (1 / √N) = √N := by rw [mul_one_div, div_sqrt]
      rw [e] at h3
      linarith
    have h4 : l * (6 * 32 * l ^ 2) ≤ 6 * 32 * l ^ 6 := by
      have : l ^ 3 ≤ l ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
    have key : l * (32 * (6 * l ^ 2)) ≤ ε ^ 2 * (ww n * p0 n) * (6 * l ^ 2) := by
      nlinarith
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32)]
    refine le_of_mul_le_mul_right ?_ (show 0 < 6 * l ^ 2 by positivity)
    linarith
  exact ⟨hn, hL, L2, L3, Lw, wlo, by omega, by linarith, muw⟩

/-- The compatibility estimate of Lemma 6 up to time `2 w`. -/
def Good6 (e : ℝ) (n : ℕ) : Prop :=
  ∀ m < 2 * ww n, ∀ ρ : Fin m → Perm (Fin (2 * n)), IsSchedule ρ → ∀ i : Fin m,
    |(((Seq.nxt ρ).filter fun a => con (ρ i) a).card : ℝ) - p0 n * (Seq.nxt ρ).card| ≤ e * (p0 n * (Seq.nxt ρ).card)

lemma eventually_good6 (e : ℝ) (e0 : 0 < e) (ε : ℝ) (ε0 : 0 < ε) : ∀ᶠ n : ℕ in atTop, Big ε n ∧ Good6 e n := by
  obtain ⟨n₀, h⟩ := lemma6 e e0
  filter_upwards [eventually_ge_atTop n₀, eventually_big ε ε0] with n hn b
  refine ⟨b, fun m hm ρ hρ i => h n hn m ρ hρ ?_ i⟩
  have dm : LL n * ww n + (2 * n - 1) % LL n = 2 * n - 1 := Nat.div_add_mod _ _
  have h1 : (LL n : ℝ) * ww n ≤ ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast (le_trans (Nat.le_add_right _ _) dm.le).trans (by omega)
  have h2 : (m:ℝ) ≤ 2 * ww n := by exact_mod_cast hm.le
  have e2 : (2 * (n:ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [e2]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (log ((2 * n : ℕ) : ℝ)))
  have h4 := mul_le_mul_of_nonneg_right b.L2 (Nat.cast_nonneg (α := ℝ) (ww n))
  linarith

lemma exp_le_quad {s : ℝ} (hs : |s| ≤ 1) : exp s - 1 ≤ s + s ^ 2 := by
  have := (abs_le.1 (abs_exp_sub_one_sub_id_le hs)).2
  linarith

/-- Chernoff for one round against a later block. -/
lemma tail1 {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (b : Big ε n) (h6 : Good6 (ε / 4) n) {g gl : ℕ} (hg : g < gl)
    (hgl : gl ≤ ww n) :
    ∑ σ : Fin (gl + ww n) → Perm (Fin (2 * n)), seqLaw (2 * n) (gl + ww n) σ *
        (if ε * (ww n * p0 n) < |(cnt g gl σ : ℝ) - ww n * p0 n| then 1 else 0) ≤
      2 * exp (-(ε ^ 2 * (ww n * p0 n) / 16)) := by
  set p := p0 n with hp
  set w := ww n with hw
  have p00 : 0 < p := p0_pos (by have := b.n1; omega)
  have p1 : 2 * p ≤ 1 := b.p1
  set E1 : (Fin (gl + w) → Perm (Fin (2 * n))) → Prop := fun σ => (1 + ε) * (w * p) ≤ (cnt g gl σ : ℝ) with hE1
  set E2 : (Fin (gl + w) → Perm (Fin (2 * n))) → Prop := fun σ => (cnt g gl σ : ℝ) ≤ (1 - ε) * (w * p) with hE2
  have split : ∀ σ : Fin (gl + w) → Perm (Fin (2 * n)),
      (if ε * (w * p) < |(cnt g gl σ : ℝ) - w * p| then (1:ℝ) else 0) ≤
        (if E1 σ then 1 else 0) + (if E2 σ then 1 else 0) := fun σ => by
    by_cases h : ε * (w * p) < |(cnt g gl σ : ℝ) - w * p|
    · rw [if_pos h]
      rcases lt_abs.1 h with q | q
      · have : E1 σ := by simp only [hE1]; linarith
        rw [if_pos this]
        split_ifs <;> norm_num
      · have : E2 σ := by simp only [hE2]; linarith
        rw [if_pos this]
        split_ifs <;> norm_num
    · rw [if_neg h]
      split_ifs <;> norm_num
  refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (split σ) (seqLaw_nonneg σ)).trans ?_
  simp only [mul_add, sum_add_distrib, two_mul (exp _)]
  have wp : (0:ℝ) ≤ w * p := mul_nonneg (Nat.cast_nonneg _) p00.le
  have step : ∀ (s q : ℝ), 0 ≤ 1 + q * (exp s - 1) →
      (1 + q * (exp s - 1)) ^ (gl + w - gl) ≤ exp (w * (q * (exp s - 1))) := fun s q h => by
    rw [show gl + w - gl = w by omega, exp_nat_mul]
    exact pow_le_pow_left₀ h (by linarith [add_one_le_exp (q * (exp s - 1))]) _
  have hyp : ∀ (s q : ℝ), (∀ x y : ℝ, |x - p * y| ≤ ε / 4 * (p * y) → x * (exp s - 1) ≤ q * y * (exp s - 1)) →
      ∀ m < gl + w, ∀ ρ : Fin m → Perm (Fin (2 * n)), IsSchedule ρ → ∀ i : Fin m,
        (((Seq.nxt ρ).filter fun a => con (ρ i) a).card : ℝ) * (exp s - 1) ≤ q * (Seq.nxt ρ).card * (exp s - 1) :=
    fun s q h m hm ρ hρ i => h _ _ (h6 m (by omega) ρ hρ i)
  refine add_le_add ?_ ?_
  · set s := ε / 4 with hs
    have s0 : 0 < s := by positivity
    have es : 0 ≤ exp s - 1 := by linarith [one_le_exp s0.le]
    set q := (1 + ε / 4) * p with hq
    have q0 : 0 ≤ q := by positivity
    have pos : 0 ≤ 1 + q * (exp s - 1) := by positivity
    have := tail (N := 2 * n) (M := gl + w) hg s q ((1 + ε) * (w * p)) pos (hyp s q fun x y h => by
      refine mul_le_mul_of_nonneg_right ?_ es
      have := (abs_le.1 h).2
      rw [hq, ← hs]; linarith) E1 fun σ h => mul_le_mul_of_nonneg_left h s0.le
    refine this.trans ((mul_le_mul_of_nonneg_right (step s q pos) (exp_pos _).le).trans ?_)
    rw [← exp_add, exp_le_exp]
    have h1 : exp s - 1 ≤ s + s ^ 2 := exp_le_quad (by rw [abs_of_pos s0]; linarith)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 q0) (Nat.cast_nonneg (α := ℝ) w)
    have h3 : (1 + ε / 4) * (s + s ^ 2) - s * (1 + ε) ≤ -(ε ^ 2 / 16) := by
      rw [hs]
      nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.2 ε1)]
    have h4 := mul_le_mul_of_nonneg_left h3 wp
    rw [hq] at h2 ⊢
    nlinarith
  · set s := -(ε / 4) with hs
    have s0 : s < 0 := by rw [hs]; linarith
    have es : exp s - 1 ≤ 0 := by
      have := exp_le_one_iff.2 s0.le; linarith
    set q := (1 - ε / 4) * p with hq
    have q0 : 0 ≤ q := mul_nonneg (by linarith) p00.le
    have q1 : q ≤ 1 := by rw [hq]; nlinarith
    have pos : 0 ≤ 1 + q * (exp s - 1) := by
      have h1 := mul_le_mul_of_nonneg_left (show (-1:ℝ) ≤ exp s - 1 by linarith [exp_pos s]) q0
      linarith
    have := tail (N := 2 * n) (M := gl + w) hg s q ((1 - ε) * (w * p)) pos (hyp s q fun x y h => by
      refine mul_le_mul_of_nonpos_right ?_ es
      have := (abs_le.1 h).1
      rw [hq]
      have e4 : s = -(ε / 4) := hs
      linarith) E2 fun σ h => mul_le_mul_of_nonpos_left h s0.le
    refine this.trans ((mul_le_mul_of_nonneg_right (step s q pos) (exp_pos _).le).trans ?_)
    rw [← exp_add, exp_le_exp]
    have h1 : exp s - 1 ≤ s + s ^ 2 := exp_le_quad (by rw [abs_of_neg s0, hs]; linarith)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 q0) (Nat.cast_nonneg (α := ℝ) w)
    have h3 : (1 - ε / 4) * (s + s ^ 2) - s * (1 - ε) ≤ -(ε ^ 2 / 16) := by
      rw [hs]
      have : 0 ≤ ε ^ 3 := by positivity
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 wp
    rw [hq] at h2 ⊢
    nlinarith

/-- Chernoff inside a block. -/
lemma tail2 {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (b : Big ε n) (h6 : Good6 (ε / 4) n) {g : ℕ} :
    ∑ σ : Fin (ww n) → Perm (Fin (2 * n)), seqLaw (2 * n) (ww n) σ *
        (if 3 * (ww n * p0 n) ≤ (cnt g (g + 1) σ : ℝ) then 1 else 0) ≤ exp (-((ww n * p0 n) / 8)) := by
  set p := p0 n with hp
  set w := ww n with hw
  have p00 : 0 < p := p0_pos (by have := b.n1; omega)
  have es : 0 ≤ exp (1 / 4 : ℝ) - 1 := by linarith [one_le_exp (show (0:ℝ) ≤ 1 / 4 by norm_num)]
  have pos : 0 ≤ 1 + 2 * p * (exp (1 / 4) - 1) := by positivity
  have := tail (N := 2 * n) (M := w) (Nat.lt_succ_self g) (1 / 4) (2 * p) (3 * (w * p)) pos (fun m hm ρ hρ i => by
      refine mul_le_mul_of_nonneg_right ?_ es
      have h := (abs_le.1 (h6 m (by omega) ρ hρ i)).2
      have y0 : 0 ≤ p * (Seq.nxt ρ).card := mul_nonneg p00.le (Nat.cast_nonneg _)
      have := mul_le_mul_of_nonneg_right ε1 y0
      rw [← hp] at h
      linarith)
    (fun σ => 3 * (w * p) ≤ (cnt g (g + 1) σ : ℝ)) fun σ h => mul_le_mul_of_nonneg_left h (by norm_num)
  refine this.trans ?_
  have h1 : (1 + 2 * p * (exp (1 / 4) - 1)) ^ (w - (g + 1)) ≤ exp (w * (2 * p * (exp (1 / 4) - 1))) := by
    rw [exp_nat_mul]
    refine le_trans (pow_le_pow_right₀ ?_ (Nat.sub_le _ _)) (pow_le_pow_left₀ pos ?_ _)
    · have : 0 ≤ 2 * p * (exp (1 / 4) - 1) := by positivity
      linarith
    · linarith [add_one_le_exp (2 * p * (exp (1 / 4) - 1))]
  refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have h2 : exp (1 / 4 : ℝ) - 1 ≤ 5 / 16 := by
    have := exp_le_quad (s := 1 / 4) (by norm_num [abs_of_pos])
    norm_num at this ⊢
    linarith
  have wp : (0:ℝ) ≤ w * p := mul_nonneg (Nat.cast_nonneg _) p00.le
  have h3 := mul_le_mul_of_nonneg_left h2 wp
  nlinarith

/-- The number of compatible rounds of a block, read on the rounds `κ`. -/
lemma cnt_eq {m g b w : ℕ} (F : Fin (2 * n - 1) → Perm (Fin (2 * n))) (σ : Fin m → Perm (Fin (2 * n))) (hm : m = b + w)
    (a : ℕ) (f : ℕ → ℕ) (hg : g < m) (hσg : σ ⟨g, hg⟩ = rd F a) (hσ : ∀ k (hk : k < w), σ ⟨b + k, by omega⟩ = rd F (f k)) :
    cnt g b σ = ∑ k ∈ range w, ind F a (f k) := by
  subst hm
  unfold cnt
  rw [card_filter, Fin.sum_univ_add, sum_eq_zero (s := (univ : Finset (Fin b))), zero_add,
    ← Fin.sum_univ_eq_sum_range]
  · refine sum_congr rfl fun k _ => ?_
    unfold ind
    refine if_congr ?_ rfl rfl
    have e : σ (Fin.natAdd b k) = rd F (f k) := hσ k.1 k.2
    rw [Fin.val_natAdd, e]
    exact ⟨fun ⟨_, _, c⟩ => hσg ▸ c, fun c => ⟨Nat.le_add_right _ _, hg, hσg ▸ c⟩⟩
  · intro k _
    rw [if_neg]
    rintro ⟨h, -⟩
    rw [Fin.val_castAdd] at h
    exact absurd h (not_le.2 k.2)

/-- Probability of one event of the first type. -/
lemma prob_bad1 {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (b : Big ε n) (h6 : Good6 (ε / 4) n)
    (hne : (factorizations (2 * n)).Nonempty) {gs gl js : ℕ} (hgl : gl ≤ ww n) (h1 : gs + gl ≤ 2 * n - 1)
    (h2 : js + ww n ≤ 2 * n - 1) (dis : gs + gl ≤ js ∨ js + ww n ≤ gs) :
    prob (2 * n) (Bad1 ε n gs gl js) ≤
      (relEnt (2 * n) (2 * n - 1 - blockSize (2 * n)) + log 2) / (ε ^ 2 * (ww n * p0 n) / 32) := by
  set w := ww n with hw
  set p := p0 n with hp
  have p00 : 0 < p := p0_pos (by have := b.n1; omega)
  have wT := b.wT
  have w0 : 0 < w := by
    have h : (0:ℝ) < w := by
      have h1 := b.wlo
      have : (0:ℝ) < ((2 * n : ℕ) : ℝ) := by have := b.n1; exact_mod_cast (by omega : 0 < 2 * n)
      have h2 := this.trans_le h1
      exact pos_of_mul_pos_right h2 (by positivity)
    exact_mod_cast h
  set s := ε ^ 2 * (w * p) / 32 with hs
  have s0 : 0 < s := by
    have : (0:ℝ) < w := by exact_mod_cast w0
    positivity
  set κ : Fin (gl + w) → Fin (2 * n - 1) := fun i =>
    if h : (i:ℕ) < gl then ⟨gs + i, by omega⟩ else ⟨js + (i - gl), by omega⟩ with hκ
  have κv : ∀ i, (κ i : ℕ) = if (i:ℕ) < gl then gs + i else js + (i - gl) := fun i => by
    simp only [hκ]; split_ifs <;> rfl
  have inj : Function.Injective κ := fun i j e => by
    have e := congrArg Fin.val e
    rw [κv, κv] at e
    have := i.2; have := j.2
    refine Fin.ext ?_
    split_ifs at e <;> omega
  set E : (Fin (gl + w) → Perm (Fin (2 * n))) → Prop := fun σ => ∃ g < gl, ε * (w * p) < |(cnt g gl σ : ℝ) - w * p|
    with hE
  have ev : (fun F => E fun i => F (κ i)) = Bad1 ε n gs gl js := by
    funext F
    refine propext (exists_congr fun g => and_congr_right fun hg => ?_)
    have rdκ : ∀ i, F (κ i) = rd F (κ i) := fun i => by unfold rd; rw [dif_pos (κ i).2]
    have : cnt g gl (fun i => F (κ i)) = ∑ k ∈ range w, ind F (gs + g) (js + k) := by
      refine cnt_eq F _ rfl (gs + g) (fun k => js + k) (by omega) ?_ fun k hk => ?_
      · rw [rdκ, κv, if_pos hg]
      · rw [rdκ, κv, if_neg (show ¬ gl + k < gl by omega), Nat.add_sub_cancel_left]
    rw [this]
  have Q : ∑ σ, seqLaw (2 * n) (gl + w) σ * (if E σ then 1 else 0) ≤ exp (-s) := by
    have u : ∀ σ : Fin (gl + w) → Perm (Fin (2 * n)), (if E σ then (1:ℝ) else 0) ≤
        ∑ g ∈ range gl, if ε * (w * p) < |(cnt g gl σ : ℝ) - w * p| then 1 else 0 := fun σ => by
      split_ifs with h
      · obtain ⟨g, hg, q⟩ := h
        refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> norm_num) (mem_range.2 hg))
        rw [if_pos q]
      · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (u σ) (seqLaw_nonneg σ)).trans ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum fun g hg => tail1 ε0 ε1 b h6 (mem_range.1 hg) hgl).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have e : ε ^ 2 * (w * p) / 16 = s + s := by rw [hs]; ring
    rw [← hw, ← hp, e, neg_add, exp_add]
    have h1 : (gl:ℝ) * 2 ≤ exp s := by
      have h2 : (0:ℝ) < 2 * w := by
        have : (0:ℝ) < w := by exact_mod_cast w0
        positivity
      have h3 := exp_le_exp.2 b.muw
      rw [← hw, ← hp, ← hs, exp_log h2] at h3
      have : (gl:ℝ) ≤ w := by exact_mod_cast hgl
      linarith
    have h4 := mul_le_mul_of_nonneg_right h1 (mul_pos (exp_pos (-s)) (exp_pos (-s))).le
    have e2 : exp s * (exp (-s) * exp (-s)) = exp (-s) := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    rw [e2] at h4
    linarith
  have hT : gl + w + (2 * n - 1 - blockSize (2 * n) - (gl + w)) = 2 * n - 1 - blockSize (2 * n) := by omega
  have := transfer (N := 2 * n) (ℓ := gl + w) (d := 2 * n - 1 - blockSize (2 * n) - (gl + w)) hne (by omega) κ inj E s0 (by convert Q)
  rw [ev, hT] at this
  exact this

/-- Probability of one event of the second type. -/
lemma prob_bad2 {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (b : Big ε n) (h6 : Good6 (ε / 4) n)
    (hne : (factorizations (2 * n)).Nonempty) {j : ℕ} (hj : j * ww n + ww n ≤ 2 * n - 1) (rev : Bool) :
    prob (2 * n) (Bad2 n j rev) ≤
      (relEnt (2 * n) (2 * n - 1 - blockSize (2 * n)) + log 2) / (ε ^ 2 * (ww n * p0 n) / 32) := by
  set w := ww n with hw
  set p := p0 n with hp
  have p00 : 0 < p := p0_pos (by have := b.n1; omega)
  have wT := b.wT
  have w0 : 0 < w := by
    have h : (0:ℝ) < w := by
      have h1 := b.wlo
      have : (0:ℝ) < ((2 * n : ℕ) : ℝ) := by have := b.n1; exact_mod_cast (by omega : 0 < 2 * n)
      have h2 := this.trans_le h1
      exact pos_of_mul_pos_right h2 (by positivity)
    exact_mod_cast h
  have wp : (0:ℝ) < w * p := mul_pos (by exact_mod_cast w0) p00
  set s := ε ^ 2 * (w * p) / 32 with hs
  have s0 : 0 < s := by positivity
  set f : ℕ → ℕ := fun k => j * w + if rev then w - 1 - k else k with hf
  have flt : ∀ k < w, f k < 2 * n - 1 := fun k hk => by
    simp only [hf]; split_ifs <;> omega
  set κ : Fin w → Fin (2 * n - 1) := fun k => ⟨f k, flt k k.2⟩ with hκ
  have inj : Function.Injective κ := fun i i' e => by
    have e := congrArg Fin.val e
    simp only [hκ, hf] at e
    have := i.2; have := i'.2
    refine Fin.ext ?_
    split_ifs at e <;> omega
  set E : (Fin w → Perm (Fin (2 * n))) → Prop := fun σ => ∃ g < w, 3 * (w * p) ≤ (cnt g (g + 1) σ : ℝ) with hE
  have ev : (fun F => E fun i => F (κ i)) = Bad2 n j rev := by
    funext F
    refine propext (exists_congr fun g => and_congr_right fun hg => ?_)
    have rdκ : ∀ i, F (κ i) = rd F (f i) := fun i => by
      unfold rd; rw [dif_pos (flt _ i.2)]
    have : cnt g (g + 1) (fun i => F (κ i)) = ∑ k ∈ range w, if g < k then ind F (f g) (f k) else 0 := by
      unfold cnt ind
      rw [card_filter, ← Fin.sum_univ_eq_sum_range (fun k => if g < k then (if con (rd F (f g)) (rd F (f k)) then 1 else 0) else 0)]
      refine sum_congr rfl fun k _ => ?_
      rw [← ite_and]
      refine if_congr (and_congr_right fun _ => ?_) rfl rfl
      have e1 : F (κ k) = rd F (f k) := rdκ k
      have e2 : F (κ ⟨g, by omega⟩) = rd F (f g) := rdκ _
      simp only [e1, e2]
      exact ⟨fun ⟨_, c⟩ => c, fun c => ⟨hg, c⟩⟩
    rw [this]
  have Q : ∑ σ, seqLaw (2 * n) w σ * (if E σ then 1 else 0) ≤ exp (-s) := by
    have u : ∀ σ : Fin w → Perm (Fin (2 * n)), (if E σ then (1:ℝ) else 0) ≤
        ∑ g ∈ range w, if 3 * (w * p) ≤ (cnt g (g + 1) σ : ℝ) then 1 else 0 := fun σ => by
      split_ifs with h
      · obtain ⟨g, hg, q⟩ := h
        refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> norm_num) (mem_range.2 hg))
        rw [if_pos q]
      · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (u σ) (seqLaw_nonneg σ)).trans ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum fun g _ => tail2 ε0 ε1 b h6 (g := g)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, ← hw, ← hp]
    have h1 : (w:ℝ) ≤ exp s := by
      have h2 : (0:ℝ) < 2 * w := by
        have : (0:ℝ) < w := by exact_mod_cast w0
        positivity
      have h3 := exp_le_exp.2 b.muw
      rw [← hw, ← hp, ← hs, exp_log h2] at h3
      have : (0:ℝ) ≤ w := Nat.cast_nonneg _
      linarith
    refine (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    have : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le ε1
    have := mul_le_mul_of_nonneg_right this wp.le
    rw [hs]; linarith
  have hT : w + (2 * n - 1 - blockSize (2 * n) - w) = 2 * n - 1 - blockSize (2 * n) := by omega
  have := transfer (N := 2 * n) (ℓ := w) (d := 2 * n - 1 - blockSize (2 * n) - w) hne (by omega) κ inj E s0 (by convert Q)
  rw [ev, hT] at this
  exact this

lemma sum_blocks (f : ℕ → ℕ) (w : ℕ) : ∀ L, ∑ k ∈ range (L * w), f k = ∑ j ∈ range L, ∑ k ∈ range w, f (j * w + k) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- Without bad events, every round has about `c √N` compatible rounds. -/
lemma degree_bounds {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (b : Big ε n) (F : Fin (2 * n - 1) → Perm (Fin (2 * n)))
    (hF : IsOneFactorization F)
    (h1 : ∀ j < LL n, ∀ j' < LL n, j ≠ j' → ¬ Bad1 ε n (j * ww n) (ww n) (j' * ww n) F)
    (h2 : ∀ j' < LL n, ¬ Bad1 ε n (LL n * ww n) ((2 * n - 1) % LL n) (j' * ww n) F)
    (h3 : ∀ j < LL n, ∀ rev, ¬ Bad2 n j rev F) (i : Fin (2 * n - 1)) :
    |(((compat F).degree i : ℕ) : ℝ) - c * √((2 * n : ℕ) : ℝ)| ≤
      c * √((2 * n : ℕ) : ℝ) * (ε + 6 / LL n) + LL n + (LL n + 1) * c / √((2 * n : ℕ) : ℝ) := by
  set w := ww n with hw
  set L := LL n with hL
  set p := p0 n with hp
  set r := (2 * n - 1) % L with hr
  have n1 := b.n1
  have L0 : 0 < L := by
    have : (0:ℝ) < L := by
      have h4 := b.L2
      have h5 := b.logN
      refine lt_of_lt_of_le ?_ h4
      have : 0 < log ((2 * n : ℕ) : ℝ) := by linarith
      positivity
    exact_mod_cast this
  have dm : L * w + r = 2 * n - 1 := Nat.div_add_mod _ _
  have rL : r < L := Nat.mod_lt _ L0
  have rw' : r ≤ w := by
    have := b.Lw
    rw [← hL, ← hw] at this
    omega
  -- the degree
  set f : ℕ → ℕ := fun k => if k ≠ (i:ℕ) then ind F i k else 0 with hf
  have deg : (compat F).degree i = ∑ k ∈ range (2 * n - 1), f k := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      card_filter, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    have rdF : ∀ k : Fin (2 * n - 1), rd F k = F k := fun k => by unfold rd; rw [dif_pos k.2]
    have adj : (compat F).Adj i k ↔ (k:ℕ) ≠ i ∧ con (F i) (F k) := by
      rw [compat, SimpleGraph.fromRel_adj]
      have e : ∀ a a', (twoRounds (F a) (F a')).IsHamiltonian ↔ con (F a) (F a') := fun a a' =>
        (con_iff_hamiltonian (by omega) (hF.1 a) (hF.1 a')).symm
      rw [e, e, con_comm (σ := F k), or_self, ne_comm, Ne, Ne, Fin.ext_iff]
    simp only [hf, ind, rdF]
    rw [← ite_and]
    exact if_congr adj rfl rfl
  set X : ℕ → ℕ := fun j => ∑ k ∈ range w, f (j * w + k) with hX
  set R := ∑ k ∈ range r, f (L * w + k) with hR
  have split : (compat F).degree i = (∑ j ∈ range L, X j) + R := by
    rw [deg, ← dm, sum_range_add, sum_blocks]
  have f1 : ∀ k, f k ≤ 1 := fun k => by simp only [hf, ind]; split_ifs <;> omega
  have Rr : R ≤ r := by
    refine (sum_le_sum fun k _ => f1 _).trans ?_
    simp
  -- a block not containing `i`
  have far : ∀ (gs gl g j : ℕ), g < gl → gs + g = i → ¬ Bad1 ε n gs gl (j * w) F → (∀ k < w, j * w + k ≠ i) →
      |(X j : ℝ) - w * p| ≤ ε * (w * p) := by
    intro gs gl g j hg hi nb hne
    have e : X j = ∑ k ∈ range w, ind F (gs + g) (j * w + k) := by
      refine sum_congr rfl fun k hk => ?_
      simp only [hf]
      rw [if_pos (hne k (mem_range.1 hk)), hi]
    rw [e]
    by_contra h
    exact nb ⟨g, hg, not_le.1 h⟩
  have p00 : 0 < p := p0_pos (by omega)
  have wp : (0:ℝ) ≤ w * p := mul_nonneg (Nat.cast_nonneg _) p00.le
  have bounds : ((L:ℝ) - 1) * ((1 - ε) * (w * p)) ≤ ((∑ j ∈ range L, X j : ℕ) : ℝ) ∧
      ((∑ j ∈ range L, X j : ℕ) : ℝ) ≤ L * ((1 + ε) * (w * p)) + 6 * (w * p) := by
    have εw : ε * (w * p) ≤ w * p := mul_le_of_le_one_left wp ε1
    have lo0 : 0 ≤ (1 - ε) * (w * p) := mul_nonneg (by linarith) wp
    rcases lt_or_ge (i:ℕ) (L * w) with c1 | c1
    · have w0 : 0 < w := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at c1; omega
      set j0 := (i:ℕ) / w with hj0
      set g := (i:ℕ) % w with hg
      have gw : g < w := Nat.mod_lt _ w0
      have ig : j0 * w + g = i := Nat.div_add_mod' _ _
      have j0L : j0 < L := (Nat.div_lt_iff_lt_mul w0).2 c1
      have other : ∀ j ∈ (range L).erase j0, |(X j : ℝ) - w * p| ≤ ε * (w * p) := fun j hj => by
        obtain ⟨jj, jL⟩ := mem_erase.1 hj
        refine far (j0 * w) w g j gw ig (h1 j0 j0L j (mem_range.1 jL) jj.symm) fun k hk e => jj ?_
        have : (j * w + k) / w = j := by
          rw [add_comm, Nat.add_mul_div_right _ _ w0, Nat.div_eq_of_lt hk, zero_add]
        rw [← this, e]
      have own : (X j0 : ℝ) ≤ 6 * (w * p) := by
        set g' := w - 1 - g with hg'
        have a : ¬ Bad2 n j0 false F := h3 j0 j0L false
        have a' : ¬ Bad2 n j0 true F := h3 j0 j0L true
        have A : ((∑ k ∈ range w, if g < k then ind F (j0 * w + g) (j0 * w + k) else 0 : ℕ) : ℝ) < 3 * (w * p) := by
          by_contra h
          exact a ⟨g, gw, not_lt.1 h⟩
        have B : ((∑ k ∈ range w, if g' < k then ind F (j0 * w + (w - 1 - g')) (j0 * w + (w - 1 - k)) else 0 : ℕ) : ℝ)
            < 3 * (w * p) := by
          by_contra h
          exact a' ⟨g', by omega, not_lt.1 h⟩
        have refl : (∑ k ∈ range w, if g' < k then ind F (j0 * w + (w - 1 - g')) (j0 * w + (w - 1 - k)) else 0) =
            ∑ k ∈ range w, if k < g then ind F (j0 * w + g) (j0 * w + k) else 0 := by
          rw [← sum_range_reflect (fun k => if k < g then ind F (j0 * w + g) (j0 * w + k) else 0) w]
          refine sum_congr rfl fun k hk => ?_
          have hk := mem_range.1 hk
          rw [show w - 1 - g' = g by omega]
          exact if_congr (by omega) rfl rfl
        have tot : X j0 ≤ (∑ k ∈ range w, if g < k then ind F (j0 * w + g) (j0 * w + k) else 0) +
            ∑ k ∈ range w, if k < g then ind F (j0 * w + g) (j0 * w + k) else 0 := by
          rw [← sum_add_distrib]
          refine sum_le_sum fun k _ => ?_
          simp only [hf]
          rcases lt_trichotomy g k with q | q | q
          · rw [if_pos q, if_neg (show ¬ k < g by omega), add_zero, if_pos (show j0 * w + k ≠ (i:ℕ) by omega), ig]
          · rw [if_neg (show ¬ j0 * w + k ≠ (i:ℕ) by omega)]
            exact Nat.zero_le _
          · rw [if_neg (show ¬ g < k by omega), if_pos q, zero_add, if_pos (show j0 * w + k ≠ (i:ℕ) by omega), ig]
        rw [← refl] at tot
        have := (Nat.cast_le (α := ℝ)).2 tot
        rw [Nat.cast_add] at this
        linarith
      have own0 : (0:ℝ) ≤ X j0 := Nat.cast_nonneg _
      have j0m : j0 ∈ range L := mem_range.2 j0L
      have cardE : (((range L).erase j0).card : ℝ) = L - 1 := by
        rw [card_erase_of_mem j0m, card_range, Nat.cast_sub (by omega), Nat.cast_one]
      have lo := card_nsmul_le_sum ((range L).erase j0) (fun j => (X j : ℝ)) ((1 - ε) * (w * p)) fun j hj => by
        have := (abs_le.1 (other j hj)).1; linarith
      have hi := sum_le_card_nsmul ((range L).erase j0) (fun j => (X j : ℝ)) ((1 + ε) * (w * p)) fun j hj => by
        have := (abs_le.1 (other j hj)).2; linarith
      rw [nsmul_eq_mul, cardE] at lo hi
      rw [Nat.cast_sum, ← add_sum_erase _ _ j0m]
      have : 0 ≤ (1 + ε) * (w * p) := mul_nonneg (by linarith) wp
      constructor <;> linarith
    · set g := (i:ℕ) - L * w with hg
      have gr : g < r := by have := i.2; omega
      have all : ∀ j ∈ range L, |(X j : ℝ) - w * p| ≤ ε * (w * p) := fun j hj => by
        have jL := mem_range.1 hj
        refine far (L * w) r g j gr (by omega) (h2 j jL) fun k hk e => ?_
        have : j * w + k < L * w := by
          have := Nat.mul_le_mul_right w (show j + 1 ≤ L from jL)
          rw [Nat.add_mul, one_mul] at this
          omega
        omega
      have lo := card_nsmul_le_sum (range L) (fun j => (X j : ℝ)) ((1 - ε) * (w * p)) fun j hj => by
        have := (abs_le.1 (all j hj)).1; linarith
      have hi := sum_le_card_nsmul (range L) (fun j => (X j : ℝ)) ((1 + ε) * (w * p)) fun j hj => by
        have := (abs_le.1 (all j hj)).2; linarith
      rw [nsmul_eq_mul, card_range] at lo hi
      rw [Nat.cast_sum]
      constructor <;> linarith
  -- numbers
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast (by omega : 0 < 2 * n)
  set S := √N with hS
  have S0 : 0 < S := sqrt_pos.2 N0
  have SS : S * S = N := mul_self_sqrt N0.le
  have c0 := c_bounds.2
  have pS : p * S = c := by rw [hp]; unfold p0; rw [← hN, ← hS]; field_simp
  have DN : (L:ℝ) * w + r = N - 1 := by
    have : ((L * w + r : ℕ) : ℝ) = ((2 * n - 1 : ℕ) : ℝ) := by rw [dm]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega)] at this
    rw [hN]; push_cast; linarith
  have pN : p * N = c * S := by rw [← SS, ← mul_assoc, pS]
  have rR : (r:ℝ) ≤ L := by exact_mod_cast rL.le
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have L0' : (0:ℝ) < L := by exact_mod_cast L0
  have up : (L:ℝ) * (w * p) ≤ c * S := by
    have h : ((L:ℝ) * w) * p ≤ N * p := mul_le_mul_of_nonneg_right (by linarith) p00.le
    linarith
  have dn : c * S - (L + 1) * p ≤ (L:ℝ) * (w * p) := by
    have h : (N - (L + 1)) * p ≤ ((L:ℝ) * w) * p := mul_le_mul_of_nonneg_right (by linarith) p00.le
    linarith
  have wpL : (w:ℝ) * p ≤ c * S / L := by
    rw [le_div_iff₀ L0']; linarith
  have pc : p = c / S := by rw [eq_div_iff S0.ne']; exact pS
  have e1 : (L + 1 : ℝ) * c / S = (L + 1) * p := by rw [pc, mul_div_assoc]
  have e2 : c * S * (ε + 6 / L) = ε * (c * S) + 6 * (c * S / L) := by ring
  rw [split, Nat.cast_add, e1, e2, abs_le]
  have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have Rr' : (R:ℝ) ≤ L := le_trans (by exact_mod_cast Rr) rR
  obtain ⟨lo, hi⟩ := bounds
  have pL : 0 ≤ (L + 1 : ℝ) * p := mul_nonneg (by positivity) p00.le
  have εup := mul_le_mul_of_nonneg_left up ε0.le
  have εdn := mul_le_mul_of_nonneg_left dn (show 0 ≤ 1 - ε by linarith)
  have εpL : (1 - ε) * ((L + 1) * p) ≤ (L + 1) * p := mul_le_of_le_one_left pL (by linarith)
  have εw : (1 - ε) * (w * p) ≤ w * p := mul_le_of_le_one_left wp (by linarith)
  have cSL : 0 ≤ c * S / L := div_nonneg (mul_nonneg c0.le S0.le) L0'.le
  constructor
  · linarith
  · linarith

lemma c_le : c ≤ 36 := by
  unfold c
  have s1 : √(π / 2) ≤ 2 := by
    rw [sqrt_le_left (by norm_num)]; linarith [pi_le_four]
  have s2 : exp (1 / 2) ≤ 3 := by
    have h1 := exp_le_exp.2 (show (1:ℝ) / 2 ≤ 1 by norm_num)
    have h2 := exp_one_lt_three
    linarith
  have := mul_le_mul s1 s2 (exp_pos _).le (by norm_num)
  linarith

lemma small_term (ε' L S : ℝ) (e0 : 0 < ε') (L1 : 1 ≤ L) (S1 : 1000 ≤ S) (h : L ≤ ε' / 8 * S) :
    (L + 1) * c / S ≤ ε' / 8 * S := by
  have c0 := c_bounds.2
  have c3 := c_le
  rw [div_le_iff₀ (by linarith)]
  have h1 : (L + 1) * c ≤ L * S := by
    have : (L + 1) * c ≤ (2 * L) * 36 := mul_le_mul (by linarith) c3 c0.le (by linarith)
    have : L * 72 ≤ L * S := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h (by linarith))

lemma deg_num (ε' ε l L S : ℝ) (e0 : 0 < ε') (εc : c * ε ≤ ε' / 2) (l4 : 4 ≤ l) (L2 : 2 * l ^ 2 ≤ L) (L3' : L ≤ 3 * l ^ 2)
    (hl : 24 * c / ε' ≤ l) (h3 : 3 * l ^ 6 ≤ ε' / 8 * S) (S0 : 0 ≤ S) (S1 : 1000 ≤ S) :
    c * S * (ε + 6 / L) + L + (L + 1) * c / S ≤ ε' * S := by
  have c0 := c_bounds.2
  have l2 : 2 * l ≤ 2 * l ^ 2 := by nlinarith only [l4]
  have L0 : 0 < L := by linarith
  have l6 : l ^ 2 ≤ l ^ 6 := pow_le_pow_right₀ (by linarith only [l4]) (by norm_num)
  have l6' : 0 ≤ l ^ 6 := by positivity
  have a1 : c * S * ε ≤ ε' / 2 * S := by
    have := mul_le_mul_of_nonneg_right εc S0
    linarith only [this]
  have a2 : c * S * (6 / L) ≤ ε' / 8 * S := by
    have h1 : 48 * c ≤ ε' * L := by
      have h2 := hl
      rw [div_le_iff₀ e0] at h2
      have h4 : 2 * l ≤ L := l2.trans L2
      have := mul_le_mul_of_nonneg_right h4 e0.le
      linarith only [this, h2]
    have h4 : c * (6 / L) ≤ ε' / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ L0]
      linarith only [h1]
    have := mul_le_mul_of_nonneg_right h4 S0
    linarith only [this]
  have L3 : L ≤ ε' / 8 * S := by linarith only [L3', l6, h3]
  have a4 : (L + 1) * c / S ≤ ε' / 8 * S := small_term ε' L S e0 (by nlinarith only [l4, L2]) S1 L3
  rw [mul_add]
  have : 0 ≤ ε' * S := mul_nonneg e0.le S0
  linarith only [a1, a2, L3, a4, this]

lemma tendsto_bnd (ε : ℝ) (ε0 : 0 < ε) : Tendsto (fun n : ℕ => 4 * (LL n : ℝ) ^ 2 *
    ((relEnt (2 * n) (2 * n - 1 - blockSize (2 * n)) + log 2) / (ε ^ 2 * (ww n * p0 n) / 32))) atTop (𝓝 0) := by
  set H : ℕ → ℝ := fun n => relEnt (2 * n) (2 * n - 1 - blockSize (2 * n)) with hH
  have tH : Tendsto H atTop (𝓝 0) := Sequential.theoremEntropy
  set bnd : ℕ → ℝ := fun n => 4 * (LL n : ℝ) ^ 2 * ((H n + log 2) / (ε ^ 2 * (ww n * p0 n) / 32)) with hbnd
  change Tendsto bnd atTop (𝓝 0)
  have l2 : 0 < log 2 := log_pos one_lt_two
  set K : ℝ := 4 * 9 * 32 * 6 / ε ^ 2 with hK
  have K0 : 0 ≤ K := by positivity
  have t0 : Tendsto (fun n : ℕ => K * log ((2 * n : ℕ) : ℝ) ^ 6 / √((2 * n : ℕ) : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ δ0
    filter_upwards [log_small K (δ / 2) K0 (by positivity), eventually_ge_atTop 1] with n h hn
    have S0 : 0 < √((2 * n : ℕ) : ℝ) := sqrt_pos.2 (by exact_mod_cast (by omega : 0 < 2 * n))
    have v0 : 0 ≤ K * log ((2 * n : ℕ) : ℝ) ^ 6 / √((2 * n : ℕ) : ℝ) := by
      refine div_nonneg (mul_nonneg K0 ?_) S0.le
      positivity
    rw [dist_zero_right, norm_of_nonneg v0, div_lt_iff₀ S0]
    have := mul_lt_mul_of_pos_right (half_lt_self δ0) S0
    linarith
  have t1 : Tendsto (fun n => (H n + log 2) * (K * log ((2 * n : ℕ) : ℝ) ^ 6 / √((2 * n : ℕ) : ℝ))) atTop (𝓝 0) := by
    have := (tH.add_const (log 2)).mul t0
    rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ t1
  filter_upwards [eventually_big ε ε0, tH.eventually (le_mem_nhds (show -(log 2) < 0 by linarith))] with n b hHn
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hNd
  set l := log N with hld
  have n1 := b.n1
  have N0 : 0 < N := by rw [hNd]; exact_mod_cast (by omega : 0 < 2 * n)
  set S := √N with hS
  have S0 : 0 < S := sqrt_pos.2 N0
  have SS : S * S = N := mul_self_sqrt N0.le
  have l4 : 4 ≤ l := b.logN
  have wlo : N ≤ 6 * l ^ 2 * ww n := b.wlo
  have p00 := p0_pos (n := n) (by omega)
  have wp : S ≤ 6 * l ^ 2 * (ww n * p0 n) := by
    have h3 := mul_le_mul wlo (p0_ge (by omega : 1 ≤ n)) (by positivity) (by positivity)
    rw [← hNd, ← hS] at h3
    have e : N * (1 / S) = S := by rw [mul_one_div, hS, div_sqrt]
    rw [e] at h3
    linarith
  have wp0 : 0 < (ww n : ℝ) * p0 n := by
    have : 0 < 6 * l ^ 2 := by positivity
    exact pos_of_mul_pos_right (S0.trans_le wp) this.le
  have num : 0 ≤ H n + log 2 := by linarith
  have v0 : 0 ≤ bnd n := by
    simp only [hbnd]
    exact mul_nonneg (by positivity) (div_nonneg num (by positivity))
  rw [norm_of_nonneg v0]
  have L3 : (LL n : ℝ) ≤ 3 * l ^ 2 := b.L3
  have h1 : 4 * (LL n : ℝ) ^ 2 ≤ 4 * (3 * l ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) L3 2) (by norm_num)
  have h2 : (H n + log 2) / (ε ^ 2 * (ww n * p0 n) / 32) ≤ (H n + log 2) * (32 * (6 * l ^ 2) / (ε ^ 2 * S)) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ num
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left wp (sq_nonneg ε)
    nlinarith
  simp only [hbnd]
  refine (mul_le_mul h1 h2 (div_nonneg num (by positivity)) (by positivity)).trans (le_of_eq ?_)
  rw [hK]
  have := S0.ne'
  have := ε0.ne'
  field_simp
  ring

lemma prob_le_one' (N : ℕ) (P : (Fin (N - 1) → Perm (Fin N)) → Prop) : prob N P ≤ 1 := by
  unfold prob
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

/-- Union bound for three families of events. -/
lemma union3 {α ι κ μ : Type} (A : Finset α) (G : α → Prop) (I : Finset ι) (J : Finset κ) (K : Finset μ)
    (P1 : ι → α → Prop) (P2 : κ → α → Prop) (P3 : μ → α → Prop) (B : ℝ)
    (good : ∀ F ∈ A, (∀ z ∈ I, ¬ P1 z F) → (∀ z ∈ J, ¬ P2 z F) → (∀ z ∈ K, ¬ P3 z F) → G F)
    (h1 : ∀ z ∈ I, ((A.filter (P1 z)).card : ℝ) ≤ B * A.card)
    (h2 : ∀ z ∈ J, ((A.filter (P2 z)).card : ℝ) ≤ B * A.card)
    (h3 : ∀ z ∈ K, ((A.filter (P3 z)).card : ℝ) ≤ B * A.card) :
    (A.card : ℝ) ≤ (A.filter G).card + ((I.card : ℝ) + J.card + K.card) * (B * A.card) := by
  have cover : A ⊆ A.filter G ∪ ((I.biUnion fun z => A.filter (P1 z)) ∪ (J.biUnion fun z => A.filter (P2 z)) ∪
      (K.biUnion fun z => A.filter (P3 z))) := by
    intro F hF
    by_cases g1 : ∃ z ∈ I, P1 z F
    · obtain ⟨z, hz, h⟩ := g1
      exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨hF, h⟩⟩)))
    by_cases g2 : ∃ z ∈ J, P2 z F
    · obtain ⟨z, hz, h⟩ := g2
      exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨hF, h⟩⟩)))
    by_cases g3 : ∃ z ∈ K, P3 z F
    · obtain ⟨z, hz, h⟩ := g3
      exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨hF, h⟩⟩))
    exact mem_union_left _ (mem_filter.2 ⟨hF, good F hF (fun z hz h => g1 ⟨z, hz, h⟩) (fun z hz h => g2 ⟨z, hz, h⟩)
      (fun z hz h => g3 ⟨z, hz, h⟩)⟩)
  have cnt_le : ∀ {ν : Type} (s : Finset ν) (P : ν → α → Prop),
      (∀ z ∈ s, ((A.filter (P z)).card : ℝ) ≤ B * A.card) →
      (((s.biUnion fun z => A.filter (P z)).card : ℕ) : ℝ) ≤ s.card * (B * A.card) := by
    intro ν s P h
    refine le_trans (Nat.cast_le.2 card_biUnion_le) ?_
    rw [Nat.cast_sum]
    exact (sum_le_card_nsmul _ _ _ h).trans (le_of_eq (nsmul_eq_mul _ _))
  have tot := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have totR := (Nat.cast_le (α := ℝ)).2 tot
  simp only [Nat.cast_add] at totR
  have c1 := cnt_le I P1 h1
  have c2 := cnt_le J P2 h2
  have c3 := cnt_le K P3 h3
  rw [add_mul, add_mul]
  linarith only [totR, c1, c2, c3]

/-- Without bad events the degrees are right. -/
lemma degrees_good (ε' ε : ℝ) (ε'0 : 0 < ε') (ε0 : 0 < ε) (ε1 : ε ≤ 1) (εc : c * ε ≤ ε' / 2) (b : Big ε n)
    (hl : max 4 (24 * c / ε') ≤ log ((2 * n : ℕ) : ℝ))
    (h3 : 3 * log ((2 * n : ℕ) : ℝ) ^ 6 ≤ ε' / 8 * √((2 * n : ℕ) : ℝ))
    (F : Fin (2 * n - 1) → Perm (Fin (2 * n))) (hF : IsOneFactorization F)
    (g1 : ∀ j < LL n, ∀ j' < LL n, j ≠ j' → ¬ Bad1 ε n (j * ww n) (ww n) (j' * ww n) F)
    (g2 : ∀ j' < LL n, ¬ Bad1 ε n (LL n * ww n) ((2 * n - 1) % LL n) (j' * ww n) F)
    (g3 : ∀ j < LL n, ∀ rev, ¬ Bad2 n j rev F) (i : Fin (2 * n - 1)) :
    |(((compat F).degree i : ℕ) : ℝ) - c * √((2 * n : ℕ) : ℝ)| ≤ ε' * √((2 * n : ℕ) : ℝ) := by
  have S1000 : (1000:ℝ) ≤ √((2 * n : ℕ) : ℝ) := by
    refine le_sqrt_of_sq_le ?_
    have : ((1000000 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_le.2 (by have := b.n1; omega)
    refine le_trans (le_of_eq ?_) this
    norm_num
  refine (degree_bounds ε0 ε1 b F hF g1 g2 g3 i).trans ?_
  exact deg_num ε' ε _ _ _ ε'0 εc ((le_max_left _ _).trans hl) b.L2 b.L3 ((le_max_right _ _).trans hl) h3
    (sqrt_nonneg _) S1000

/-- The probability that all degrees are right. -/
lemma degrees_prob (ε' ε : ℝ) (ε'0 : 0 < ε') (ε0 : 0 < ε) (ε1 : ε ≤ 1) (εc : c * ε ≤ ε' / 2) (b : Big ε n)
    (h6 : Good6 (ε / 4) n) (hne : (factorizations (2 * n)).Nonempty)
    (hl : max 4 (24 * c / ε') ≤ log ((2 * n : ℕ) : ℝ))
    (h3 : 3 * log ((2 * n : ℕ) : ℝ) ^ 6 ≤ ε' / 8 * √((2 * n : ℕ) : ℝ)) (B : ℝ)
    (hB : B = (relEnt (2 * n) (2 * n - 1 - blockSize (2 * n)) + log 2) / (ε ^ 2 * (ww n * p0 n) / 32)) :
    1 - 4 * (LL n : ℝ) ^ 2 * B ≤ prob (2 * n) fun F =>
      ∀ i, |(((compat F).degree i : ℕ) : ℝ) - c * √((2 * n : ℕ) : ℝ)| ≤ ε' * √((2 * n : ℕ) : ℝ) := by
  have n1 := b.n1
  have l4 : (4:ℝ) ≤ log ((2 * n : ℕ) : ℝ) := (le_max_left _ _).trans hl
  have L1 : 1 ≤ LL n := by
    have : (1:ℝ) ≤ LL n := le_trans (by nlinarith only [l4]) b.L2
    exact_mod_cast this
  have dm : LL n * ww n + (2 * n - 1) % LL n = 2 * n - 1 := Nat.div_add_mod _ _
  have rw' : (2 * n - 1) % LL n ≤ ww n := le_trans (Nat.mod_lt _ L1).le b.Lw
  have blk : ∀ j < LL n, j * ww n + ww n ≤ 2 * n - 1 ∧ j * ww n + ww n ≤ LL n * ww n := fun j hj => by
    have h := Nat.mul_le_mul_right (ww n) (show j + 1 ≤ LL n from hj)
    rw [Nat.add_mul, one_mul] at h
    exact ⟨h.trans ((Nat.le_add_right _ _).trans dm.le), h⟩
  have B0 : 0 ≤ B := by
    have E : 0 ≤ relEnt (2 * n) (2 * n - 1 - blockSize (2 * n)) := relEnt_nonneg hne (Nat.sub_le _ _)
    have := p0_pos (n := n) (by omega)
    have : 0 < log 2 := log_pos one_lt_two
    rw [hB]
    exact div_nonneg (by linarith) (by positivity)
  have A0 : (0:ℝ) < (factorizations (2 * n)).card := Nat.cast_pos.2 (card_pos.2 hne)
  have toCard : ∀ P : (Fin (2 * n - 1) → Perm (Fin (2 * n))) → Prop, prob (2 * n) P ≤ B →
      (((factorizations (2 * n)).filter P).card : ℝ) ≤ B * (factorizations (2 * n)).card := fun P h => by
    unfold prob at h
    rwa [div_le_iff₀ A0] at h
  have U := union3 (factorizations (2 * n))
    (fun F => ∀ i, |(((compat F).degree i : ℕ) : ℝ) - c * √((2 * n : ℕ) : ℝ)| ≤ ε' * √((2 * n : ℕ) : ℝ))
    ((range (LL n) ×ˢ range (LL n)).filter fun z => z.1 ≠ z.2) (range (LL n)) (range (LL n) ×ˢ (univ : Finset Bool))
    (fun z F => Bad1 ε n (z.1 * ww n) (ww n) (z.2 * ww n) F)
    (fun j F => Bad1 ε n (LL n * ww n) ((2 * n - 1) % LL n) (j * ww n) F)
    (fun z F => Bad2 n z.1 z.2 F) B
    (fun F hF g1 g2 g3 i => degrees_good ε' ε ε'0 ε0 ε1 εc b hl h3 F (mem_factorizations.1 hF)
      (fun j hj j' hj' q h => g1 (j, j') (mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hj, mem_range.2 hj'⟩, q⟩) h)
      (fun j hj h => g2 j (mem_range.2 hj) h)
      (fun j hj rev h => g3 (j, rev) (mem_product.2 ⟨mem_range.2 hj, mem_univ _⟩) h) i)
    (fun z hz => by
      obtain ⟨hz, q⟩ := mem_filter.1 hz
      obtain ⟨hj, hj'⟩ := mem_product.1 hz
      have hj := mem_range.1 hj
      have hj' := mem_range.1 hj'
      refine toCard _ (hB ▸ prob_bad1 ε0 ε1 b h6 hne le_rfl (blk _ hj).1 (blk _ hj').1 ?_)
      rcases lt_or_gt_of_ne q with q | q
      · left
        have := Nat.mul_le_mul_right (ww n) (show z.1 + 1 ≤ z.2 from q)
        rwa [Nat.add_mul, one_mul] at this
      · right
        have := Nat.mul_le_mul_right (ww n) (show z.2 + 1 ≤ z.1 from q)
        rwa [Nat.add_mul, one_mul] at this)
    (fun j hj => by
      have hj := mem_range.1 hj
      refine toCard _ (hB ▸ prob_bad1 ε0 ε1 b h6 hne rw' dm.le (blk _ hj).1 (Or.inr (blk _ hj).2)))
    (fun z hz => by
      have hj := mem_range.1 (mem_product.1 hz).1
      exact toCard _ (hB ▸ prob_bad2 ε0 ε1 b h6 hne (blk _ hj).1 z.2))
  unfold prob
  rw [le_div_iff₀ A0]
  have card1 : (((range (LL n) ×ˢ range (LL n)).filter fun z => z.1 ≠ z.2).card : ℝ) ≤ (LL n : ℝ) ^ 2 := by
    have := card_filter_le (range (LL n) ×ˢ range (LL n)) fun z => z.1 ≠ z.2
    rw [card_product, card_range] at this
    rw [sq]; exact_mod_cast this
  have L1R : (1:ℝ) ≤ LL n := Nat.one_le_cast.2 L1
  have LL2 : (LL n : ℝ) ≤ (LL n : ℝ) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) L1R
  have eJ : (((range (LL n)).card : ℕ) : ℝ) = LL n := by rw [card_range]
  have eK : (((range (LL n) ×ˢ (univ : Finset Bool)).card : ℕ) : ℝ) = LL n * 2 := by
    rw [card_product, card_range, card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_two]
  rw [eJ, eK] at U
  have tot : (((range (LL n) ×ˢ range (LL n)).filter fun z => z.1 ≠ z.2).card : ℝ) + LL n + LL n * 2 ≤
      4 * (LL n : ℝ) ^ 2 := by linarith only [card1, LL2]
  have := mul_le_mul_of_nonneg_right tot (mul_nonneg B0 A0.le)
  have e : (1 - 4 * (LL n : ℝ) ^ 2 * B) * (factorizations (2 * n)).card =
      (factorizations (2 * n)).card - 4 * (LL n : ℝ) ^ 2 * (B * (factorizations (2 * n)).card) := by ring
  rw [e, sub_le_iff_le_add]
  refine U.trans (add_le_add ?_ this)
  refine le_of_eq ?_
  congr!

/-- **Theorem A(i)**. -/
theorem theoremDegrees : TheoremDegrees := by
  intro ε' ε'0
  have c0 := c_bounds.2
  obtain ⟨ε, ε0, ε1, εc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ c * ε ≤ ε' / 2 := by
    refine ⟨min (ε' / (2 * c)) 1, lt_min (by positivity) one_pos, min_le_right _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_left (ε' / (2 * c)) 1) c0.le).trans (le_of_eq ?_)
    field_simp
  have low : ∀ᶠ n : ℕ in atTop, 1 - 4 * (LL n : ℝ) ^ 2 *
      ((relEnt (2 * n) (2 * n - 1 - blockSize (2 * n)) + log 2) / (ε ^ 2 * (ww n * p0 n) / 32)) ≤
      prob (2 * n) fun F => ∀ i, |(((compat F).degree i : ℕ) : ℝ) - c * √((2 * n : ℕ) : ℝ)| ≤ ε' * √((2 * n : ℕ) : ℝ) := by
    have tL : Tendsto (fun n : ℕ => log ((2 * n : ℕ) : ℝ)) atTop atTop := tendsto_log_atTop.comp tN
    filter_upwards [eventually_good6 (ε / 4) (by positivity) ε ε0, Schedules.eventually_nonempty,
      tL.eventually_ge_atTop (max 4 (24 * c / ε')), log_small 3 (ε' / 8) (by norm_num) (by positivity)]
      with n ⟨b, h6⟩ hne hl h3
    exact degrees_prob ε' ε ε'0 ε0 ε1 εc b h6 hne hl h3 _ rfl
  have l1 : Tendsto (fun n : ℕ => 1 - 4 * (LL n : ℝ) ^ 2 *
      ((relEnt (2 * n) (2 * n - 1 - blockSize (2 * n)) + log 2) / (ε ^ 2 * (ww n * p0 n) / 32))) atTop (𝓝 1) := by
    have := (tendsto_bnd ε ε0).const_sub 1
    rwa [sub_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 tendsto_const_nhds low
    (Eventually.of_forall fun n => prob_le_one' _ _)

end
end CircularSchedules.Degrees
