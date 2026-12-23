module

public import RuskeySavage.Ordering.Multipliers
public import RuskeySavage.Ordering.RemovingCycles
public import RuskeySavage.Selection.Data

@[expose] public section

/-!
# The proposition on the ranks

`stepRanks_of_reserve`: `StepRanks` follows from the reserve theorem `StepReserve` alone.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Ranks

open Finset SimpleGraph RuskeySavage Filter Topology

noncomputable section

variable {n : ℕ} (W : Prog n)

/-- The optimum can be chosen with a forest as the support of `f`. -/
theorem exists_forest_optimum :
    ∃ a x, InBox W.M a ∧ Feas W a x ∧ (∀ e, x.1 e = W.μ * a e) ∧
      (∀ x', Feas W a x' → ∑ e, x'.1 e ≤ ∑ e, x.1 e) ∧ IsAcyc (wsupp x.2.1) := by
  obtain ⟨a, x, ha, hx, hz, hmax⟩ := exists_optimum W
  obtain ⟨f, h0, hoff, hdeg, hA⟩ := exists_forest (M := W.M) x.2.1 hx.f_nonneg hx.f_off
  refine ⟨a, (x.1, f, x.2.2), ha, ?_, hz, hmax, hA⟩
  refine ⟨hx.z_nonneg, hx.z_le, h0, hoff, hx.B_nonneg, hx.B_le, fun v => ?_, hx.low⟩
  change wdeg f v + wdeg x.2.2 v + wdeg x.1 v = _
  rw [hdeg]
  exact hx.deg v

open Classical in
/-- Ends of the saturated pairs. -/
def satSet (a : Sym2 (V n) → ℝ) : Finset (V n) :=
  univ.filter fun v => ∃ w, s(v, w) ∈ W.M ∧ a s(v, w) = pp W.M s(v, w)

lemma mem_satSet {a : Sym2 (V n) → ℝ} {v : V n} :
    v ∈ satSet W a ↔ ∃ w, s(v, w) ∈ W.M ∧ a s(v, w) = pp W.M s(v, w) := by
  classical
  simp [satSet]

theorem exists_rankData (hρ : W.ρ = W.τ ^ 2) :
    ∃ (f G₀ B : Sym2 (V n) → ℝ) (Sat : Finset (V n)) (k : V n → ℝ),
      (∀ c C : ℝ, c = 1 / 60000 → C = 2 * 10 ^ 9 → W.τ = tauP n →
        RankData c C W.M f G₀ B Sat k) := by
  classical
  obtain ⟨a, x, ha, hx, hz, hmax, hA⟩ := exists_forest_optimum W
  obtain ⟨lam, ups, hm⟩ := exists_mult W hx hz hmax
  have μ0 := W.μ_pos
  have μ1 := W.μ_le
  have τ0 := W.τ_pos
  have τ4 := W.τ_le
  have hμ : W.μ = 1 - W.τ := rfl
  have hn3 := W.hn
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  set k : V n → ℝ := fun v => if IsEvenV v then lam v else -lam v with hk
  set G : Sym2 (V n) → ℝ := fun e => W.μ * Gsq W.M a e with hG
  set r : V n → ℝ := fun v => wdeg G v + wdeg x.2.2 v with hr
  have dG : ∀ v, wdeg G v = W.μ * wdeg (Gsq W.M a) v := fun v => wdeg_smul _ _ _
  have dz : ∀ v, wdeg x.1 v = W.μ * wdeg a v := fun v => by
    have : x.1 = fun e => W.μ * a e := funext hz
    rw [this, wdeg_smul]
  have Fz : ∀ v, 0 ≤ wdeg (G0 W.M) v := fun v => sum_nonneg fun _ _ => G0_nonneg hn3 _
  have az : ∀ v, 0 ≤ wdeg a v := fun v => sum_nonneg fun _ _ => (ha _).1
  have Bz : ∀ v, 0 ≤ wdeg x.2.2 v := fun v => sum_nonneg fun _ _ => hx.B_nonneg _
  have fz : ∀ v, 0 ≤ wdeg x.2.1 v := fun v => sum_nonneg fun _ _ => hx.f_nonneg _
  have Xb : ∀ v, wdeg W.X v = bdem W.M v := W.res.deg_eq
  have r_ge : ∀ v, W.μ * (wdeg (G0 W.M) v + wdeg a v) ≤ r v := fun v => by
    have h := mul_le_mul_of_nonneg_left (wdeg_Gsq_ge (M := W.M) hn3 ha v) μ0.le
    simp only [hr, dG]
    linarith [Bz v]
  have r_d : ∀ v, W.τ * wdeg W.P v ≤ r v := fun v => by
    have h1 := hx.low v
    rw [dz] at h1
    have h2 := r_ge v
    have h3 := mul_le_mul_of_nonneg_left (wdeg_Gsq_ge (M := W.M) hn3 ha v) μ0.le
    simp only [hr, dG]
    nlinarith
  have partner : ∀ v, v ∉ holes W.M → ∃ i, s(v, fl i v) ∈ W.M := fun v => exists_dir W.hM
  have bcov : ∀ v w, s(v, w) ∈ W.M → bdem W.M v = 1 := fun v w h => by
    have h1 := W.hM.1.2 v
    have h2 := CubeParity.deg_pos_of h (Sym2.mem_mk_left v w)
    unfold bdem; omega
  -- saturated vertices
  have sat : ∀ v ∈ satSet W a, ∃ i, s(v, fl i v) ∈ W.M ∧
      pp W.M s(v, fl i v) ≤ wdeg a v ∧ wdeg (F W.M 0) v ≤ pp W.M s(v, fl i v) ∧
      bdem W.M v = 1 := by
    intro v hv
    obtain ⟨w, hw, hsat⟩ := (mem_satSet W).1 hv
    obtain ⟨i, rfl⟩ : ∃ i, w = fl i v := adj_dir (W.hM.1.1 _ hw)
    refine ⟨i, hw, ?_, wdeg_F0_covered W.hM hn3 hw, bcov _ _ hw⟩
    rw [← hsat]
    exact single_le_sum (f := fun u => a s(v, u)) (fun _ _ => (ha _).1) (mem_univ _)
  have base := wdeg_base W.hM hn3
  have r_sat : ∀ v, v ∈ holes W.M ∪ satSet W a → W.μ ≤ r v := by
    intro v hv
    refine le_trans ?_ (r_ge v)
    refine le_mul_of_one_le_right μ0.le ?_
    rcases mem_union.1 hv with h | h
    · have h1 := wdeg_F0_hole W.hM hn3 h
      have h2 := base v
      have hb : bdem W.M v = 2 := by
        have : deg W.M v = 0 := by simpa [uncovered] using h
        unfold bdem; omega
      rw [hb] at h2
      push_cast at h2
      linarith [az v]
    · obtain ⟨i, _, h1, h2, hb⟩ := sat v h
      have h4 := base v
      rw [hb] at h4
      push_cast at h4
      linarith
  have ups_sat : ∀ v, v ∈ holes W.M ∪ satSet W a → ups v = 0 := by
    intro v hv
    refine hm.ups_zero v ?_
    have h1 := r_sat v hv
    have hd : wdeg W.P v ≤ 2 := by
      refine (wdeg_le_wdeg W.res.le v).trans (wdeg_X_le W v)
    have h2 : W.τ * wdeg W.P v ≤ W.τ * 2 := mul_le_mul_of_nonneg_left hd τ0.le
    have h3 : W.μ ≤ wdeg x.1 v + W.μ * wdeg (G0 W.M) v := by
      rw [dz, ← mul_add]
      refine le_mul_of_one_le_right μ0.le ?_
      rcases mem_union.1 hv with h | h
      · have h1 := wdeg_F0_hole W.hM hn3 h
        have h2 := base v
        have hb : bdem W.M v = 2 := by
          have : deg W.M v = 0 := by simpa [uncovered] using h
          unfold bdem; omega
        rw [hb] at h2
        push_cast at h2
        linarith [az v]
      · obtain ⟨i, _, h1, h2, hb⟩ := sat v h
        have h4 := base v
        rw [hb] at h4
        push_cast at h4
        linarith
    have : W.τ * 2 < W.μ := by rw [hμ]; linarith
    linarith [Bz v]
  -- non-saturated pairs
  have nonsat : ∀ u v, s(u, v) ∈ W.M → u ∉ satSet W a → 1 + ups u + ups v ≤ lam u + lam v := by
    intro u v h hu
    refine hm.nonsat u v h (lt_of_le_of_ne (ha _).2 fun e => hu ?_)
    exact (mem_satSet W).2 ⟨v, h, e⟩
  have sat_pair : ∀ u v, s(u, v) ∈ W.M → u ∈ satSet W a → v ∈ satSet W a := by
    intro u v h hu
    obtain ⟨w, hw, e⟩ := (mem_satSet W).1 hu
    obtain rfl := partner_unique W.hM hw h
    have h' : s(w, u) ∈ W.M := by rwa [Sym2.eq_swap]
    exact (mem_satSet W).2 ⟨u, h', by rwa [Sym2.eq_swap]⟩
  refine ⟨x.2.1, G, x.2.2, satSet W a, k, fun c C hc hC hτ => ?_⟩
  have hGnn : ∀ e, 0 ≤ Gsq W.M a e := fun e =>
    add_nonneg (G0_nonneg hn3 e)
      (sum_nonneg fun t ht => mul_nonneg (beta_bounds hn3 ha ht).1 (side_nonneg _ _))
  have hfree_of_B : ∀ e, x.2.2 e ≠ 0 → e ∈ freeE W.M := fun e he => by
    by_contra h
    have h1 := hx.B_le e
    rw [W.res.P_weight.off _ h, mul_zero] at h1
    exact he (le_antisymm h1 (hx.B_nonneg _))
  refine
    { f_weight := ⟨hx.f_nonneg, hx.f_off⟩
      G_weight := ⟨fun e => mul_nonneg μ0.le (hGnn e), fun e he => by
        simp only [hG, G_off W.hM he, mul_zero]⟩
      B_weight := ⟨hx.B_nonneg, fun e he => by
        by_contra h; exact he (hfree_of_B e h)⟩
      f_forest := hA
      total := fun v => ?_
      G_low := fun e he => ?_
      G_high := fun e => ?_
      r_low := fun v => ?_
      B_quot := fun u v => ?_
      Sat_covered := fun v hv h => ?_
      Sat_pair := sat_pair
      f_sat := fun v hv => ?_
      f_hole := fun v hv => ?_
      r_sat := fun v hv => ?_
      rank_free := fun u v h hu hv => ?_
      rank_pair := fun u v h hu hv hs => ?_
      rank_B := fun u v u' v' hB hu hv hu' hv' => ?_ }
  · have h1 := hx.deg v
    rw [dz, Xb] at h1
    have h2 := wdeg_F_add_Gsq W.hM hn3 ha v
    rw [base] at h2
    have h3 : wdeg (F W.M a) v = bdem W.M v + wdeg a v - wdeg (Gsq W.M a) v := by linarith
    rw [dG]
    rw [h3, hμ] at h1
    rw [hμ]
    linear_combination h1
  · have h1 : 2 / (n : ℝ) ^ 2 ≤ Gsq W.M a e :=
      (G0_low hn3 he).trans (le_add_of_nonneg_right
        (sum_nonneg fun t ht => mul_nonneg (beta_bounds hn3 ha ht).1 (side_nonneg _ _)))
    have h2 : (1 / 2 : ℝ) * (2 / (n : ℝ) ^ 2) ≤ W.μ * Gsq W.M a e :=
      mul_le_mul (by rw [hμ]; linarith) h1 (div_nonneg (by norm_num) (sq_nonneg _)) μ0.le
    have h4 : c / (n : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (2 / (n : ℝ) ^ 2) := by
      rw [show (1 / 2 : ℝ) * (2 / (n : ℝ) ^ 2) = 1 / (n : ℝ) ^ 2 by ring, hc]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact h4.trans h2
  · refine (mul_le_of_le_one_left (hGnn e) μ1).trans ((Gsq_high W.hM hn3 ha e).trans ?_)
    exact div_le_div_of_nonneg_right (by rw [hC]; norm_num) (Nat.cast_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_left (W.res.low v) τ0.le
    refine le_trans (le_of_eq ?_) (h1.trans (r_d v))
    rw [hρ, ← hτ, hc]; ring
  · have h1 := (hx.B_le s(u, v)).trans (mul_le_mul_of_nonneg_left (W.res.quot u v) τ0.le)
    have h2 := mul_le_mul (r_d u) (r_d v)
      (mul_nonneg τ0.le (W.res.P_weight.wdeg_nonneg v))
      (add_nonneg (sum_nonneg fun _ _ => mul_nonneg μ0.le (hGnn _)) (Bz u))
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * 10 ^ 9 * W.τ by
      have := τ0.le; positivity)
    refine h1.trans (le_trans (le_of_eq ?_) (le_trans h4 (le_of_eq ?_)))
    · rw [hρ]; ring
    · rw [hC, ← hτ]
  · obtain ⟨i, hi, _⟩ := sat v hv
    exact (mem_holes.1 h) _ hi
  · obtain ⟨i, _, h1, h2, hb⟩ := sat v hv
    have h4 := hx.deg v
    rw [dz, Xb, hb] at h4
    have h5 : wdeg (F W.M a) v ≤ wdeg a v :=
      (wdeg_le_wdeg (fun e => F_le_zero hn3 ha e) v).trans (h2.trans h1)
    have h6 := mul_le_mul_of_nonneg_left h5 μ0.le
    rw [← hτ]
    push_cast at h4
    linarith [Bz v]
  · have h4 := hx.deg v
    have hb : bdem W.M v = 2 := by
      have : deg W.M v = 0 := by simpa [uncovered] using hv
      unfold bdem; omega
    rw [dz, Xb, hb] at h4
    have h5 : wdeg (F W.M a) v ≤ 1 :=
      (wdeg_le_wdeg (fun e => F_le_zero hn3 ha e) v).trans (wdeg_F0_hole W.hM hn3 hv)
    have h6 := mul_le_mul_of_nonneg_left h5 μ0.le
    rw [← hτ]
    push_cast at h4
    have h7 := mul_nonneg μ0.le (az v)
    rw [hμ] at h4 h6 h7
    linarith [Bz v]
  · rw [← hτ]
    exact r_sat v hv
  · have h1 := hm.free_nonneg u v h
    simp only [hk, if_pos hu, if_neg hv]
    refine ⟨by linarith, fun hf => ?_⟩
    have h2 := hm.free_f u v hf
    linarith
  · have h1 := nonsat u v h hs
    simp only [hk, if_pos hu, if_neg hv]
    linarith [hm.ups_nonneg u, hm.ups_nonneg v]
  · have h1 := hm.B_pos u v hB
    have hfree := hfree_of_B _ hB
    have side : ∀ z z', IsStar W.M (satSet W a) z z' →
        (z ∈ holes W.M ∪ satSet W a ∧ z' = z ∧ nuAt W.M (satSet W a) z = 0 ∧ ups z = 0) ∨
        (s(z, z') ∈ W.M ∧ nuAt W.M (satSet W a) z = 1 ∧ 1 + ups z + ups z' ≤ lam z + lam z') := by
      intro z z' h
      unfold IsStar at h
      unfold nuAt
      split_ifs at h ⊢ with hs
      · exact Or.inl ⟨hs, h, rfl, ups_sat z hs⟩
      · exact Or.inr ⟨h, rfl, nonsat z z' h fun c => hs (mem_union_right _ c)⟩
    have hu1 : k u' ≤ k u - nuAt W.M (satSet W a) u - ups u ∧
        0 ≤ nuAt W.M (satSet W a) u := by
      rcases side u u' hu' with ⟨_, e, h0, h2⟩ | ⟨hM, h0, h2⟩
      · rw [e, h0, h2]; exact ⟨by linarith, le_rfl⟩
      · have hu'o : ¬ IsEvenV u' := by
          obtain ⟨i, rfl⟩ : ∃ i, u' = fl i u := adj_dir (W.hM.1.1 _ hM)
          have := CubeParity.even_flip i u
          unfold fl
          tauto
        rw [h0]
        simp only [hk, if_pos hu, if_neg hu'o]
        exact ⟨by linarith [hm.ups_nonneg u'], zero_le_one⟩
    have hv1 : k v + nuAt W.M (satSet W a) v + ups v ≤ k v' := by
      rcases side v v' hv' with ⟨_, e, h0, h2⟩ | ⟨hM, h0, h2⟩
      · rw [e, h0, h2]; linarith
      · have hv'e : IsEvenV v' := by
          obtain ⟨i, rfl⟩ : ∃ i, v' = fl i v := adj_dir (W.hM.1.1 _ hM)
          have := CubeParity.even_flip i v
          unfold fl
          tauto
        rw [h0]
        simp only [hk, if_neg hv, if_pos hv'e]
        linarith [hm.ups_nonneg v']
    have h5 : k u - k v ≤ ups u + ups v := by
      simp only [hk, if_pos hu, if_neg hv]
      linarith
    linarith [hu1.1]

end

end Combined.Ranks

namespace Combined.Ranks

open Finset Filter Topology

/-- **The ordering of the vertices**. -/
theorem stepOptimum : Combined.StepOptimum := by
  have ev : ∀ᶠ n : ℕ in atTop, tauP n ≤ 1 / 4 ∧ 3 ≤ n := by
    have h : Tendsto (fun n : ℕ => tauP n) atTop (𝓝 0) := by
      unfold tauP
      exact (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).comp
        tendsto_natCast_atTop_atTop
    exact (h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).and (eventually_ge_atTop 3)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨1 / 60000, 2 * 10 ^ 9, by norm_num, by norm_num, n₀,
    fun n hn M _ P X hM _ hres => ?_⟩
  obtain ⟨h4, h3⟩ := hn₀ n hn
  have hτ : 0 < tauP n := by
    unfold tauP
    exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  let W : Prog n := ⟨M, hM, h3, tauP n ^ 2, tauP n, hτ, h4, P, X, hres⟩
  obtain ⟨f, G₀, B, Sat, k, h⟩ := exists_rankData W rfl
  exact ⟨f, G₀, B, Sat, k, h _ _ rfl rfl rfl⟩

/-- `StepRanks` follows from the reserve theorem. -/
theorem stepRanks_of_reserve (h : Combined.StepReserve) : Combined.StepRanks :=
  Combined.stepRanks_of h stepOptimum

end Combined.Ranks
