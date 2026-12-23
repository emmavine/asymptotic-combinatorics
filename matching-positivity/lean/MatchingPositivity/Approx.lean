module

public import MatchingPositivity.Classes

/-! # Quadratic approximation by the cycle series -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

variable {d : ℕ}

/-- `λ_ℓ`, for cycles with `ℓ + 1` vertices on each side -/
noncomputable def la (d ℓ : ℕ) : ℝ := ((d : ℝ) - 1) ^ (2 * (ℓ + 1)) / (2 * ((ℓ : ℝ) + 1))

/-- `i / (N - i)` -/
noncomputable def vv (n d i : ℕ) : ℝ := (i : ℝ) / ((n : ℝ) * d - i)

noncomputable def dl (n d i ℓ : ℕ) : ℝ := vv n d i ^ (2 * (ℓ + 1))

lemma la_pos (hd : 3 ≤ d) (ℓ : ℕ) : 0 < la d ℓ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 < (d : ℝ) - 1 := by linarith
  unfold la; positivity

lemma vv_bounds (hd : 3 ≤ d) {n i : ℕ} (hi : i ≤ n) : 0 ≤ vv n d i ∧ vv n d i ≤ 1 := by
  have h := three_le (n := n) hd
  have h1 : ((i : ℝ) + i) ≤ n * d := by exact_mod_cast (by omega : i + i ≤ n * d)
  have h0 : (0 : ℝ) ≤ i := by positivity
  exact ⟨div_nonneg h0 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

lemma dl_bounds (hd : 3 ≤ d) {n i : ℕ} (hi : i ≤ n) (ℓ : ℕ) : 0 ≤ dl n d i ℓ ∧ dl n d i ℓ ≤ 1 :=
  ⟨pow_nonneg (vv_bounds hd hi).1 _, pow_le_one₀ (vv_bounds hd hi).1 (vv_bounds hd hi).2⟩

lemma tendsto_dl (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ℓ : ℕ) :
    Tendsto (fun n => dl n d (pt p n) ℓ) atTop (𝓝 (up d p ^ (2 * (ℓ + 1)))) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine Tendsto.pow ?_ _
  have h := (tendsto_pt hp0.le).div ((tendsto_const_nhds (x := (d : ℝ))).sub (tendsto_pt hp0.le))
    (by linarith)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply, vv]
  rw [show (d : ℝ) - (pt p n : ℝ) / n = ((n : ℝ) * d - pt p n) / n by field_simp,
    div_div_div_cancel_right₀ this]

/-! ### Averages of the truncated series -/

lemma avg_Ts {w : ℕ → ℕ → ℝ} {w₀ : ℕ → ℝ} (b s : ℕ) (a : ℕ → ℝ)
    (X : (n : ℕ) → Equiv.Perm (Pt n d) → ℝ)
    (hw : ∀ ℓ, Tendsto (fun n => w n ℓ) atTop (𝓝 (w₀ ℓ)))
    (hX : ∀ t : Fin s → Fin b, Tendsto (fun n => avg (n := n) (d := d)
      (fun π => X n π * SS (cyc fun i => (t i : ℕ)) π)) atTop (𝓝 (∏ i, a (t i)))) :
    Tendsto (fun n => avg (n := n) (d := d) (fun π => X n π * Ts b s (w n) π)) atTop
      (𝓝 ((∑ ℓ : Fin b, w₀ ℓ / (2 * ((ℓ : ℕ) + 1)) * a ℓ) ^ s)) := by
  have h1 : ∀ n, avg (n := n) (d := d) (fun π => X n π * Ts b s (w n) π) =
      ∑ t : Fin s → Fin b, (∏ i, (w n (t i) / (2 * ((t i : ℕ) + 1)))) *
        avg (n := n) (d := d) (fun π => X n π * SS (cyc fun i => (t i : ℕ)) π) := by
    intro n
    have : ∀ π : Equiv.Perm (Pt n d), X n π * Ts b s (w n) π = ∑ t : Fin s → Fin b,
        (∏ i, (w n (t i) / (2 * ((t i : ℕ) + 1)))) * (X n π * SS (cyc fun i => (t i : ℕ)) π) := by
      intro π; rw [Ts_eq, mul_sum]; exact sum_congr rfl fun t _ => by ring
    simp only [this]
    rw [avg_sum]
    exact sum_congr rfl fun t _ => avg_smul _ _
  simp only [h1]
  have h2 : (∑ ℓ : Fin b, w₀ ℓ / (2 * ((ℓ : ℕ) + 1)) * a ℓ) ^ s =
      ∑ t : Fin s → Fin b, (∏ i, (w₀ (t i) / (2 * ((t i : ℕ) + 1)))) * ∏ i, a (t i) := by
    have := prod_univ_sum (fun _ : Fin s => (univ : Finset (Fin b)))
      (fun _ ℓ => w₀ ℓ / (2 * ((ℓ : ℕ) + 1)) * a ℓ)
    rw [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ] at this
    rw [this]; exact sum_congr rfl fun t _ => prod_mul_distrib
  rw [h2]
  refine tendsto_finsetSum _ fun t _ => Tendsto.mul (tendsto_finsetProd _ fun i _ => ?_) (hX t)
  exact (hw _).div_const _

lemma avg_Ts_null (hd : 3 ≤ d) {w : ℕ → ℕ → ℝ} {w₀ : ℕ → ℝ} (b s : ℕ)
    (hw : ∀ ℓ, Tendsto (fun n => w n ℓ) atTop (𝓝 (w₀ ℓ))) :
    Tendsto (fun n => avg (n := n) (d := d) (fun π => Ts b s (w n) π)) atTop
      (𝓝 ((∑ ℓ : Fin b, la d ℓ * w₀ ℓ) ^ s)) := by
  have h := avg_Ts (d := d) b s (fun ℓ => ((d : ℝ) - 1) ^ (2 * (ℓ + 1))) (fun _ _ => 1) hw
    (fun t => by
      simp only [one_mul]
      have h1 := null_limit hd (cyc fun i => (t i : ℕ))
      have h2 : ((d : ℝ) - 1) ^ (2 * Fintype.card ((i : Fin s) × Fin ((t i : ℕ) + 1))) =
          ∏ i, ((d : ℝ) - 1) ^ (2 * ((t i : ℕ) + 1)) := by
        rw [prod_pow_eq_pow_sum, Fintype.card_sigma, mul_sum]; simp
      rwa [h2] at h1)
  simp only [one_mul] at h
  convert h using 3
  refine sum_congr rfl fun ℓ _ => ?_
  rw [la]; ring

lemma avg_Ts_planted (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {w : ℕ → ℕ → ℝ} {w₀ : ℕ → ℝ}
    (b s : ℕ) (hw : ∀ ℓ, Tendsto (fun n => w n ℓ) atTop (𝓝 (w₀ ℓ))) :
    Tendsto (fun n => avg (n := n) (d := d) (fun π => W π (pt p n) * Ts b s (w n) π)) atTop
      (𝓝 ((∑ ℓ : Fin b, la d ℓ * (1 + up d p ^ (2 * ((ℓ : ℕ) + 1))) * w₀ ℓ) ^ s)) := by
  have h := avg_Ts (d := d) b s
    (fun ℓ => ((d : ℝ) - 1) ^ (2 * (ℓ + 1)) * (1 + up d p ^ (2 * (ℓ + 1))))
    (fun n π => W π (pt p n)) hw (fun t => by
      rw [← LAM_cyc hd hp0 hp1]; exact planted_limit hd hp0 hp1 _)
  convert h using 3
  refine sum_congr rfl fun ℓ _ => ?_
  rw [la]; ring

/-- truncated exponential -/
noncomputable def ex (m : ℕ) (x : ℝ) : ℝ := ∑ s ∈ range m, x ^ s / s.factorial

lemma ex_le {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : ex m x ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx m

lemma tendsto_ex (x : ℝ) : Tendsto (fun m => ex m x) atTop (𝓝 (Real.exp x)) := by
  have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x).tendsto_sum_nat
  rwa [← Real.exp_eq_exp_ℝ] at this

lemma avg_psi {b m : ℕ} {w : ℕ → ℕ → ℝ} (X : (n : ℕ) → Equiv.Perm (Pt n d) → ℝ) {x : ℝ}
    (h : ∀ s, Tendsto (fun n => avg (n := n) (d := d) (fun π => X n π * Ts b s (w n) π)) atTop
      (𝓝 (x ^ s))) :
    Tendsto (fun n => avg (n := n) (d := d) (fun π => X n π * psi b m (w n) π)) atTop
      (𝓝 (ex m x)) := by
  have h1 : ∀ n, avg (n := n) (d := d) (fun π => X n π * psi b m (w n) π) =
      ∑ s ∈ range m, avg (n := n) (d := d) (fun π => X n π * Ts b s (w n) π) / s.factorial := by
    intro n
    have : ∀ π : Equiv.Perm (Pt n d), X n π * psi b m (w n) π =
        ∑ s ∈ range m, (s.factorial : ℝ)⁻¹ * (X n π * Ts b s (w n) π) := by
      intro π; rw [psi, mul_sum]; exact sum_congr rfl fun s _ => by ring
    simp only [this]
    rw [avg_sum]
    exact sum_congr rfl fun s _ => by rw [avg_smul]; ring
  simp only [h1]
  exact tendsto_finsetSum _ fun s _ => (h s).div_const _

/-! ### The bad configurations are negligible -/

lemma bad_cases {n b : ℕ} (π : Equiv.Perm (Pt n d)) : bad b π = 0 ∧ Good b π ∨ bad b π = 1 := by
  unfold bad; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr rfl

lemma YY_moment (hd : 3 ≤ d) (b a : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    avg (n := n) (d := d) (fun π => (1 + B * YY b π) ^ a) ≤ C := by
  choose C hC h using fun k => moment_bound (b := b) hd k 1 le_rfl
  refine ⟨∑ k ∈ range (a + 1), a.choose k * B ^ k * C k + 1, ?_, ?_⟩
  · have : 0 ≤ ∑ k ∈ range (a + 1), a.choose k * B ^ k * C k :=
      sum_nonneg fun k _ => by have := (hC k).le; positivity
    linarith
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ k ∈ range (a + 1),
      avg (n := n) (d := d) (fun π => YY b π ^ k) ≤ C k := by
    rw [Filter.eventually_all_finset]
    intro k _
    filter_upwards [h k] with n hn
    have := hn ∅ (by simp)
    simpa [ind, Pre] using this
  filter_upwards [h1] with n hn
  have e : ∀ π : Equiv.Perm (Pt n d), (1 + B * YY b π) ^ a =
      ∑ k ∈ range (a + 1), (a.choose k * B ^ k) * YY b π ^ k := by
    intro π; rw [add_comm, add_pow]; exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
  simp only [e]
  rw [avg_sum]
  refine (sum_le_sum fun k hk => ?_).trans (le_add_of_nonneg_right zero_le_one)
  rw [avg_smul]; exact mul_le_mul_of_nonneg_left (hn k hk) (by positivity)

/-- a polynomially bounded function is negligible on the bad configurations -/
lemma bad_negligible (hd : 3 ≤ d) (b a : ℕ) {A B : ℝ} (hB : 0 ≤ B)
    {F : (n : ℕ) → Equiv.Perm (Pt n d) → ℝ}
    (hF : ∀ᶠ n in atTop, ∀ π, |F n π| ≤ A * (1 + B * YY b π) ^ a) :
    Tendsto (fun n => avg (n := n) (d := d) (fun π => bad b π * F n π ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, h1⟩ := bad_small (d := d) hd b
  obtain ⟨C₂, hC₂, h2⟩ := YY_moment (d := d) hd b (a * 4) hB
  have hlim : Tendsto (fun n : ℕ => √(C₁ / n * (A ^ 4 * C₂))) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat C₁).mul_const (A ^ 4 * C₂)).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => avg_nonneg fun π => ?_) ?_ hlim
  · rcases bad_cases (b := b) π with h | h
    · rw [h.1, zero_mul]
    · rw [h, one_mul]; exact sq_nonneg _
  filter_upwards [h1, h2, hF] with n h1 h2 hF
  refine Real.le_sqrt_of_sq_le ((avg_mul_sq_le _ _).trans ?_)
  have hb : avg (n := n) (d := d) (fun π => bad b π ^ 2) ≤ C₁ / n := by
    refine le_trans (avg_mono fun π => ?_) h1
    rcases bad_cases (b := b) π with h | h
    · rw [h.1]; simp
    · rw [h]; simp
  have hF4 : avg (n := n) (d := d) (fun π => (F n π ^ 2) ^ 2) ≤ A ^ 4 * C₂ := by
    calc _ ≤ avg (n := n) (d := d) (fun π => A ^ 4 * (1 + B * YY b π) ^ (a * 4)) := by
          refine avg_mono fun π => ?_
          calc (F n π ^ 2) ^ 2 = |F n π| ^ 4 := by rw [← sq_abs (F n π)]; ring
            _ ≤ (A * (1 + B * YY b π) ^ a) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hF π) 4
            _ = _ := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := by
          rw [avg_smul]
          have : 0 ≤ A ^ 4 := by positivity
          exact mul_le_mul_of_nonneg_left h2 this
  exact mul_le_mul hb hF4 (avg_nonneg fun _ => sq_nonneg _) (by positivity)

lemma psi_poly {n b m : ℕ} {w : ℕ → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ℓ < b, w ℓ ≤ B) (π : Equiv.Perm (Pt n d)) :
    |psi b m w π| ≤ m * (1 + B * YY b π) ^ m := by
  rw [abs_of_nonneg (psi_nonneg m hw π)]
  refine (psi_le m hw hB π).trans ?_
  have h0 : 0 ≤ B * YY b π := mul_nonneg hB0 (YY_nonneg π)
  calc _ ≤ ∑ _s ∈ range m, (1 + B * YY b π) ^ m := by
        refine sum_le_sum fun s hs => ?_
        exact (pow_le_pow_left₀ h0 (by linarith) s).trans
          (pow_le_pow_right₀ (by linarith) (mem_range.1 hs).le)
    _ = _ := by simp

/-! ### The approximation -/

/-- the constant `∑_{ℓ < b} λ_ℓ δ_ℓ²` -/
noncomputable def Ab (d b : ℕ) (p : ℝ) : ℝ :=
  ∑ ℓ : Fin b, la d ℓ * (up d p ^ (2 * ((ℓ : ℕ) + 1))) ^ 2

lemma tendsto_Ab (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun b => Real.exp (Ab d b p)) atTop (𝓝 (lim2 d p)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨u0, u1⟩ := up_bounds hd hp0 hp1
  set x := ((d : ℝ) - 1) ^ 2 * up d p ^ 4 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    have a1 : up d p < 1 := by nlinarith
    have : x = (((d : ℝ) - 1) * up d p) ^ 2 * up d p ^ 2 := by rw [hx]; ring
    rw [this]
    have h0 : 0 ≤ ((d : ℝ) - 1) * up d p := mul_nonneg (by linarith) u0.le
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ h0 u1 (by norm_num))
      (pow_le_one₀ u0.le a1.le)
  have h1 := ((Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg hx0])).mul_left
    (1 / 2)).tendsto_sum_nat
  have h2 : ∀ b, Ab d b p = ∑ ℓ ∈ range b, 1 / 2 * (x ^ (ℓ + 1) / ((ℓ : ℝ) + 1)) := by
    intro b
    rw [Ab, Fin.sum_univ_eq_sum_range
      (fun ℓ => la d ℓ * (up d p ^ (2 * (ℓ + 1))) ^ 2) b]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [la, hx, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show 4 * (ℓ + 1) = 2 * (ℓ + 1) * 2 by ring]
    have : (ℓ : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  simp only [h2]
  have h3 := (Real.continuous_exp.tendsto _).comp h1
  have h4 : Real.exp (1 / 2 * -Real.log (1 - x)) = lim2 d p := by
    rw [lim2, ← hx, Real.rpow_def_of_pos (by linarith), one_div (Real.exp _), ← Real.exp_neg]
    congr 1; ring
  rw [h4] at h3; exact h3

set_option maxHeartbeats 1000000 in
theorem approx (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      avg (n := n) (d := d) (fun π => (1 - bad b π) *
        (W π (pt p n) - Real.exp (-∑ ℓ : Fin b, la d ℓ * dl n d (pt p n) ℓ) *
          psi b m (dl n d (pt p n)) π) ^ 2) ≤ ε := by
  obtain ⟨u0, u1⟩ := up_bounds hd hp0 hp1
  filter_upwards [(tendsto_Ab hd hp0 hp1).eventually_const_lt
    (show lim2 d p - ε / 4 < lim2 d p by linarith)] with b hb
  set δ : ℕ → ℝ := fun ℓ => up d p ^ (2 * (ℓ + 1)) with hδ
  have hδ0 : ∀ ℓ, 0 ≤ δ ℓ := fun ℓ => by positivity
  set S := ∑ ℓ : Fin b, la d ℓ * δ ℓ with hS
  set A := Ab d b p with hA
  set c := Real.exp (-S) with hc
  have hS0 : 0 ≤ S := sum_nonneg fun ℓ _ => mul_nonneg (la_pos hd _).le (hδ0 _)
  have hA0 : 0 ≤ A := sum_nonneg fun ℓ _ => mul_nonneg (la_pos hd _).le (sq_nonneg _)
  have key : c * Real.exp (S + A) = Real.exp A := by rw [hc, ← Real.exp_add]; congr 1; ring
  have key2 : c ^ 2 * Real.exp (2 * S + A) = Real.exp A := by
    rw [hc, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hm : ∀ᶠ m : ℕ in atTop, Real.exp A - ε / 8 < c * ex m (S + A) := by
    have := (tendsto_ex (S + A)).const_mul c
    rw [key] at this
    exact this.eventually_const_lt (by linarith)
  filter_upwards [hm] with m hm
  -- limits as `n → ∞`
  have hw := fun ℓ => tendsto_dl hd hp0 hp1 ℓ
  have l1 : Tendsto (fun n => avg (n := n) (d := d) (fun π => W π (pt p n) *
      psi b m (dl n d (pt p n)) π)) atTop (𝓝 (ex m (S + A))) := by
    have e : S + A = ∑ ℓ : Fin b, la d ℓ * (1 + up d p ^ (2 * ((ℓ : ℕ) + 1))) * δ ℓ := by
      rw [hS, hA, Ab, ← sum_add_distrib]; exact sum_congr rfl fun ℓ _ => by simp only [hδ]; ring
    rw [e]
    exact avg_psi (fun n π => W π (pt p n)) fun s => avg_Ts_planted hd hp0 hp1 b s hw
  have l2 : Tendsto (fun n => avg (n := n) (d := d) (fun π =>
      psi b (m + m) (fun ℓ => 2 * dl n d (pt p n) ℓ + dl n d (pt p n) ℓ ^ 2) π)) atTop
      (𝓝 (ex (m + m) (2 * S + A))) := by
    have e : 2 * S + A = ∑ ℓ : Fin b, la d ℓ * (2 * δ ℓ + δ ℓ ^ 2) := by
      rw [hS, hA, Ab, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun ℓ _ => by simp only [hδ]; ring
    rw [e]
    have := avg_psi (d := d) (b := b) (m := m + m) (fun _ _ => 1) (fun s => by
      simp only [one_mul]
      exact avg_Ts_null hd (w₀ := fun ℓ => 2 * δ ℓ + δ ℓ ^ 2) b s
        (w := fun n ℓ => 2 * dl n d (pt p n) ℓ + dl n d (pt p n) ℓ ^ 2)
        fun ℓ => ((hw ℓ).const_mul 2).add ((hw ℓ).pow 2))
    simpa only [one_mul] using this
  have l3 : Tendsto (fun n => Real.exp (-∑ ℓ : Fin b, la d ℓ * dl n d (pt p n) ℓ)) atTop (𝓝 c) :=
    (Real.continuous_exp.tendsto _).comp
      (tendsto_finsetSum univ fun (ℓ : Fin b) _ => (hw (ℓ : ℕ)).const_mul (la d ℓ)).neg
  obtain ⟨CW, hCW, hW2⟩ := second_moment_bdd hd
  have l4 : Tendsto (fun n => avg (n := n) (d := d) (fun π => bad b π *
      (W π (pt p n) * psi b m (dl n d (pt p n)) π))) atTop (𝓝 0) := by
    have h1 := bad_negligible hd b m (A := m) (B := 1) zero_le_one
      (F := fun n π => psi b m (dl n d (pt p n)) π) (Eventually.of_forall fun n π =>
        psi_poly (fun ℓ => (dl_bounds hd (pt_le hp1.le n) ℓ).1) zero_le_one
          (fun ℓ _ => (dl_bounds hd (pt_le hp1.le n) ℓ).2) π)
    have h2 : Tendsto (fun n => √(CW * avg (n := n) (d := d) (fun π => bad b π *
        psi b m (dl n d (pt p n)) π ^ 2))) atTop (𝓝 0) := by
      have := (h1.const_mul CW).sqrt; simpa using this
    refine squeeze_zero_norm (fun n => ?_) h2
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have e : (fun π : Equiv.Perm (Pt n d) => bad b π * (W π (pt p n) *
        psi b m (dl n d (pt p n)) π)) =
        fun π => W π (pt p n) * (bad b π * psi b m (dl n d (pt p n)) π) := by ext; ring
    rw [e]
    refine (avg_mul_sq_le _ _).trans ?_
    have e2 : (fun π : Equiv.Perm (Pt n d) => (bad b π * psi b m (dl n d (pt p n)) π) ^ 2) =
        fun π => bad b π * psi b m (dl n d (pt p n)) π ^ 2 := by
      ext π
      rcases bad_cases (b := b) π with h | h
      · rw [h.1]; simp
      · rw [h]; simp
    rw [e2]
    refine mul_le_mul_of_nonneg_right (hW2 n _ (pt_le hp1.le n)) (avg_nonneg fun π => ?_)
    rcases bad_cases (b := b) π with h | h
    · rw [h.1, zero_mul]
    · rw [h, one_mul]; exact sq_nonneg _
  -- combine
  have l5 := (((l1.sub l4).mul l3).const_mul (-2)).add ((l3.pow 2).mul l2)
  have hval : -2 * ((ex m (S + A) - 0) * c) + c ^ 2 * ex (m + m) (2 * S + A) <
      -Real.exp A + ε / 4 := by
    have := ex_le (m := m + m) (x := 2 * S + A) (by linarith)
    have h1 : c ^ 2 * ex (m + m) (2 * S + A) ≤ Real.exp A := by
      rw [← key2]; exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    rw [sub_zero, mul_comm (ex m (S + A))]; linarith
  filter_upwards [l5.eventually_lt_const hval, second_moment_limit hd hp0 hp1
    (show 0 < ε / 4 by linarith)] with n h1 h2
  set cn := Real.exp (-∑ ℓ : Fin b, la d ℓ * dl n d (pt p n) ℓ)
  have hpt : ∀ π : Equiv.Perm (Pt n d), (1 - bad b π) * (W π (pt p n) - cn *
      psi b m (dl n d (pt p n)) π) ^ 2 ≤ W π (pt p n) ^ 2 +
      ((-2 * cn) * (W π (pt p n) * psi b m (dl n d (pt p n)) π) +
        ((2 * cn) * (bad b π * (W π (pt p n) * psi b m (dl n d (pt p n)) π)) +
        cn ^ 2 * psi b (m + m) (fun ℓ => 2 * dl n d (pt p n) ℓ + dl n d (pt p n) ℓ ^ 2) π)) := by
    intro π
    have hw0 := fun ℓ => (dl_bounds hd (pt_le hp1.le n) ℓ).1
    have hψ : 0 ≤ psi b (m + m) (fun ℓ => 2 * dl n d (pt p n) ℓ + dl n d (pt p n) ℓ ^ 2) π :=
      psi_nonneg _ (fun ℓ => by have := hw0 ℓ; positivity) π
    rcases bad_cases (b := b) π with h | h
    · rw [h.1]
      have := mul_le_mul_of_nonneg_left (psi_sq_le h.2 m hw0) (sq_nonneg cn)
      nlinarith
    · rw [h]
      have := mul_nonneg (sq_nonneg cn) hψ
      nlinarith [sq_nonneg (W π (pt p n))]
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_add, avg_add, avg_smul, avg_smul, avg_smul]
  linarith

end MatchingPositivity
