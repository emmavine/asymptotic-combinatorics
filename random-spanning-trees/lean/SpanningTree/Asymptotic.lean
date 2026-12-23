module

public import SpanningTree.Mean

/-!
# Choice of the parameters, and their limits
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace SpanningTree

/-- The level `u` which separates small and large costs. -/
noncomputable def uu (p d : ℕ) : ℝ := 4 * p * Real.log d / d

/-- The level of the blocks. -/
noncomputable def KK (d : ℕ) : ℕ := ⌈Real.sqrt d⌉₊

/-- The size up to which components are explored. -/
noncomputable def JJ (d : ℕ) : ℕ := ⌈Real.log d ^ 2⌉₊ + 1

/-- Error of the exploration. -/
noncomputable def err1 (p d : ℕ) : ℝ :=
  d * uu p d * (1 / JJ d + JJ d * (Real.exp (2 * uu p d * JJ d) - 1))

lemma zeta3_nonneg' : 0 ≤ zeta3 := tsum_nonneg fun k => by positivity

lemma tendsto_natlog : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_pow_div (k : ℕ) : Tendsto (fun d : ℕ => Real.log d ^ k / d) atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

lemma tendsto_uu (p : ℕ) : Tendsto (uu p) atTop (𝓝 0) := by
  have := (tendsto_log_pow_div 1).const_mul (4 * p : ℝ)
  rw [mul_zero] at this
  refine this.congr fun d => ?_
  unfold uu; ring

lemma uu_nonneg (p d : ℕ) : 0 ≤ uu p d := by
  unfold uu; have := Real.log_natCast_nonneg d; positivity

lemma mul_uu (p : ℕ) {d : ℕ} (hd : 1 ≤ d) : (d : ℝ) * uu p d = 4 * p * Real.log d := by
  have : (d : ℝ) ≠ 0 := by positivity
  unfold uu; field_simp

lemma tendsto_mul_uu {p : ℕ} (hp : 1 ≤ p) : Tendsto (fun d : ℕ => (d : ℝ) * uu p d) atTop atTop := by
  have : (0 : ℝ) < 4 * p := by positivity
  refine (tendsto_natlog.const_mul_atTop this).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact (mul_uu p hd).symm

lemma tendsto_KK : Tendsto (fun d => (KK d : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun d => Nat.le_ceil _) ?_
  exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_KK_div : Tendsto (fun d => (KK d : ℝ) / d) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => 2 / Real.sqrt d) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 2
  refine squeeze_zero' (Eventually.of_forall fun d => by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 hd1
  have h3 : (KK d : ℝ) ≤ Real.sqrt d + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have h4 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (by linarith)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma JJ_pos (d : ℕ) : 1 ≤ JJ d := Nat.le_add_left _ _

lemma err1_nonneg (p d : ℕ) : 0 ≤ err1 p d := by
  have h := uu_nonneg p d
  have : 1 ≤ Real.exp (2 * uu p d * JJ d) := Real.one_le_exp (by positivity)
  have : 0 ≤ Real.exp (2 * uu p d * JJ d) - 1 := by linarith
  unfold err1; positivity

lemma tendsto_err1 (p : ℕ) : Tendsto (err1 p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => 4 * p / Real.log d + 576 * p ^ 2 * (Real.log d ^ 6 / d))
      atTop (𝓝 0) := by
    have a1 : Tendsto (fun d : ℕ => 4 * p / Real.log d) atTop (𝓝 0) :=
      tendsto_natlog.const_div_atTop _
    have a2 := (tendsto_log_pow_div 6).const_mul (576 * p ^ 2 : ℝ)
    simpa using a1.add a2
  have h2 : Tendsto (fun d : ℕ => 24 * p * (Real.log d ^ 3 / d)) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div 3).const_mul (24 * p : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun d => err1_nonneg p d) ?_ h1
  filter_upwards [eventually_ge_atTop 1, tendsto_natlog.eventually_ge_atTop 1,
    h2.eventually_le_const zero_lt_one] with d hd hl h3
  set l := Real.log d with hl'
  have hd0 : (0 : ℝ) < d := by positivity
  have hJ1 : l ^ 2 ≤ JJ d := by
    unfold JJ; push_cast; exact (Nat.le_ceil _).trans (by linarith)
  have hJ2 : (JJ d : ℝ) ≤ 3 * l ^ 2 := by
    have := (Nat.ceil_lt_add_one (sq_nonneg l)).le
    have : 1 ≤ l ^ 2 := one_le_pow₀ hl
    unfold JJ; push_cast; linarith
  have hJ0 : (0 : ℝ) < JJ d := by exact_mod_cast JJ_pos d
  have hu := uu_nonneg p d
  have hdu := mul_uu p hd
  have hu2 : uu p d = 4 * p * l / d := rfl
  have hx : 2 * uu p d * JJ d ≤ 24 * p * (l ^ 3 / d) := by
    calc 2 * uu p d * JJ d ≤ 2 * uu p d * (3 * l ^ 2) := by gcongr
      _ = _ := by rw [hu2]; ring
  have hx0 : 0 ≤ 2 * uu p d * JJ d := by positivity
  have he : Real.exp (2 * uu p d * JJ d) - 1 ≤ 2 * (2 * uu p d * JJ d) := by
    have := Real.abs_exp_sub_one_le (x := 2 * uu p d * JJ d) (by
      rw [abs_of_nonneg hx0]; exact hx.trans h3)
    rw [abs_of_nonneg hx0] at this
    exact (le_abs_self _).trans this
  unfold err1
  rw [mul_add, hdu]
  refine add_le_add ?_ ?_
  · rw [mul_one_div, div_le_div_iff₀ hJ0 (by linarith)]
    have : (0 : ℝ) ≤ 4 * p := by positivity
    nlinarith
  · calc 4 * p * l * (JJ d * (Real.exp (2 * uu p d * JJ d) - 1))
        ≤ 4 * p * l * (JJ d * (2 * (2 * uu p d * JJ d))) := by gcongr
      _ = 16 * p * l * uu p d * (JJ d : ℝ) ^ 2 := by ring
      _ ≤ 16 * p * l * uu p d * (3 * l ^ 2) ^ 2 := by gcongr
      _ = 576 * p ^ 2 * (l ^ 6 / d) := by rw [hu2]; ring

/-- Conditions on `d` under which the estimates hold. -/
def Good (p d : ℕ) : Prop := 1 ≤ d ∧ uu p d < 1 ∧ 4 * KK d ≤ d

lemma eventually_good (p : ℕ) : ∀ᶠ d in atTop, Good p d := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_uu p).eventually_lt_const zero_lt_one,
    tendsto_KK_div.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with d h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  have hd0 : (0 : ℝ) < d := by positivity
  rw [div_le_iff₀ hd0] at h3
  have : (4 : ℝ) * KK d ≤ d := by linarith
  exact_mod_cast this

lemma KK_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ KK d := by
  unfold KK; exact Nat.ceil_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hd))

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] {M : MGraph V E}

lemma card_gt [Nonempty V] {d : ℕ} (hd : 1 ≤ d) (h : M.SmallCut d) : d < Fintype.card V := by
  by_contra hle
  push Not at hle
  have := h Finset.univ Finset.univ_nonempty (by simpa using hle)
  have h2 : (Finset.univ.filter (M.Crosses Finset.univ)) = ∅ := by ext e; simp [Crosses]
  rw [h2] at this; simp at this; omega

/-- The blocks: number and edges between them. -/
structure BlockData (M : MGraph V E) (d : ℕ) (r : Setoid V) : Prop where
  tight : M.Tight (KK d) r
  few : ((M.inner r)ᶜ).card ≤ KK d * ncl r

lemma BlockData.count {p d : ℕ} (hg : Good p d) (hS : M.SmallCut d) {r : Setoid V}
    (hr : BlockData M d r) :
    ((d : ℝ) - 2 * KK d) * ncl r ≤ Fintype.card V ∧ (d : ℝ) * ncl r ≤ 2 * Fintype.card V ∧
      ((M.inner r)ᶜ).card * 2 ≤ Fintype.card V := by
  have h1 := ncl_of_smallCut hS r
  have h2 := hr.few
  have h3 : 4 * KK d * ncl r ≤ d * ncl r := Nat.mul_le_mul_right _ hg.2.2
  have h4 : 4 * (KK d * ncl r) ≤ d * ncl r := by rw [← mul_assoc]; exact h3
  refine ⟨?_, ?_, by omega⟩
  · have : d * ncl r ≤ Fintype.card V + 2 * (KK d * ncl r) := by omega
    have : (d : ℝ) * ncl r ≤ Fintype.card V + 2 * (KK d * ncl r) := by exact_mod_cast this
    linarith
  · have : d * ncl r ≤ 2 * Fintype.card V := by omega
    exact_mod_cast this

/-- Moments of the number of pieces at level `u`. -/
lemma pieces_moment [Nonempty V] {p d : ℕ} (hp : 1 ≤ p) (hg : Good p d) (hS : M.SmallCut d)
    {r : Setoid V} (hr : BlockData M d r) :
    Ex (uu p d) (fun S => (M.pieces r S : ℝ) ^ p) ≤ (20 * (Fintype.card V / d : ℝ)) ^ p := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hg.1
  have hn : (d : ℝ) ≤ Fintype.card V := by exact_mod_cast (card_gt hg.1 hS).le
  set n : ℝ := (Fintype.card V : ℝ) with hnV
  have hnd : 1 ≤ n / d := (one_le_div hd0).2 hn
  obtain ⟨-, -, h3⟩ := hr.count hg hS
  have hm : 2 * (Fintype.card V + 2 * ((M.inner r)ᶜ).card) ≤ d * ⌈4 * n / d⌉₊ := by
    have h4 : 4 * n ≤ d * ⌈4 * n / d⌉₊ := by
      have := Nat.le_ceil (4 * n / d)
      rw [div_le_iff₀ hd0] at this; linarith
    have h5 : 4 * Fintype.card V ≤ d * ⌈4 * n / d⌉₊ := by rw [hnV] at h4 ⊢; exact_mod_cast h4
    omega
  refine (pieces_bound hS r hm hp (uu_nonneg p d) hg.2.1.le).trans ?_
  have h6 : (⌈4 * n / d⌉₊ : ℝ) ≤ 5 * (n / d) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 4 * n / d by positivity)).le
    have e : 4 * n / d = 4 * (n / d) := by ring
    rw [e] at this ⊢; linarith
  have h7 : Real.exp (-((d : ℝ) / 4 * uu p d)) * n ^ p = (n / d) ^ p := by
    have : (d : ℝ) / 4 * uu p d = p * Real.log d := by
      have := mul_uu p hg.1; linarith
    rw [this, ← Real.log_pow, Real.exp_neg, Real.exp_log (by positivity), div_pow]
    field_simp
  rw [h7]
  have h8 : (⌈4 * n / d⌉₊ : ℝ) ^ p ≤ (5 * (n / d)) ^ p :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h6 _
  have h9 : (n / d) ^ p ≤ (5 * (n / d)) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h10 : (2 : ℝ) ≤ 2 ^ p := by simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hp
  calc (2 : ℝ) ^ p * ((⌈4 * n / d⌉₊ : ℝ) ^ p + (n / d) ^ p)
      ≤ 2 ^ p * (2 * (5 * (n / d)) ^ p) := by gcongr; linarith
    _ ≤ 2 ^ p * (2 ^ p * (5 * (n / d)) ^ p) := by gcongr
    _ = _ := by rw [← mul_pow, ← mul_pow]; congr 1; ring

lemma exists_blockData [Nonempty V] (M : MGraph V E) (d : ℕ) : ∃ r, BlockData M d r := by
  obtain ⟨r, h1, h2⟩ := exists_tight M (KK d)
  exact ⟨r, h1, by omega⟩

/-- Upper bound for the mean, with the cost of the quotient as a separate term. -/
lemma EL_le_main [Nonempty V] (hM : M.Simple) {d : ℕ} (hd : ∀ v, d ≤ M.deg v) (hg : Good 1 d)
    {r : Setoid V} (hr : BlockData M d r) :
    M.EL ≤ (Fintype.card V : ℝ) / d * (zeta3 + err1 1 d + 40 / KK d) + M.EQ (M.inner r) := by
  have hS := smallCut_of_deg hM hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hg.1
  have h1 := EL_upper (KK_pos hg.1) hr.tight (uu_nonneg 1 d) hg.2.1.le
  have h2 := small_upper hM hg.1 hd (JJ_pos d) (uu_nonneg 1 d) hg.2.1.le
  have h3 := pieces_moment (p := 1) le_rfl hg hS hr
  simp only [pow_one] at h3
  have h4 : 2 / (KK d : ℝ) * Ex (uu 1 d) (fun S => (M.pieces r S : ℝ))
      ≤ 2 / KK d * (20 * (Fintype.card V / d)) := by gcongr
  have h5 : (Fintype.card V : ℝ) * uu 1 d * (1 / JJ d + JJ d * (Real.exp (2 * uu 1 d * JJ d) - 1))
      = Fintype.card V / d * err1 1 d := by unfold err1; field_simp
  rw [h5] at h2
  have h6 : 2 / (KK d : ℝ) * (20 * (Fintype.card V / d)) = Fintype.card V / d * (40 / KK d) := by ring
  rw [h6] at h4
  linarith

lemma EQ_empty : M.EQ ∅ = M.EL := by simp [EQ, EL]

lemma EL_le_half [Nonempty V] (hM : M.cc Finset.univ = 1) :
    M.EL ≤ ((Fintype.card V : ℝ) - 1) / 2 := by
  have h := EQ_le_half hM ∅
  rw [cc_empty] at h
  simpa [EQ, EL] using h

end MGraph
end SpanningTree
